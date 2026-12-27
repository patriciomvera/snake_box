import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 9002902903167637831702) (lf 57349)) (node (lf 30239724199943) (lf 1008900885470511148) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 9371765731446508404766) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 1130537657895387172) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3522869) (lf 13153992772) (lf 13356032135)) (node (lf 131403384971431) (lf 900799095143464976) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 117655797940264) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820872) (lf 1130538759688732742) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 8707836088069808390212) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 11543085096) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 100063611830326) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 7969885227341442498568) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 117660629778496) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509781) (lf 1098963530357309448) (lf 123709622509781) (lf 123709622509781)) (node (lf 113039213253971785714155574) (lf 118756785979406) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1204363) (lf 3244303) (lf 108862657576996) (lf 1204363)) (node (lf 22542605918217) (lf 109962102161480) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 783720896249823272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 13154607172) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960827576454) (lf 3522881) (lf 16509747280) (lf 109960827576454)) (node (lf 12282405043) (lf 783705508053106704) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 963864884029276204) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1130534364192292972) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3178861) (lf 1044953867785797712) (lf 1187857)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1144024264971239496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 6789041407241773760524) (lf 16175194349) (lf 16175194349))) (node (node (lf 19059081228) (lf 13423370312) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 123158993305676) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 1130533258238197772) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 9076689875064563744782) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 9076770951952484466724) (lf 4630814725)) (node (lf 15772000427) (lf 1144037461594194016) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 954862082686615592) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 16510050422) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167521805) (lf 3293515) (lf 7969876246530466807864) (lf 5167521805)) (node (lf 101716973740197) (lf 8855337954478412857360) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 918829986730311726) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 8707538817509052563464) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422740499) (lf 3342711) (lf 3422740499) (lf 3422740499)) (node (lf 12886417588) (lf 11677581358) (lf 12886417588) (lf 12886417588)) (node (lf 119311441748119) (lf 1144030862041055310) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 15100797073) (lf 15033720928) (lf 15100797073) (lf 15100797073)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 10403086356) (lf 6510338135) (lf 6510338135)) (node (lf 3113068) (lf 9076536755975767752724) (lf 3113068) (lf 3113068)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9076626837863919976486) (lf 4764803079)) (node (lf 1062952877763674276) (lf 131951059927056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99740291179273090748661770) (lf 109959216431144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 972885282054144068) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 9002983986652628320312) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 1143993478646005776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 7822320306140008218676) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574767) (lf 129751499767816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 12080578612) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 747682759421771784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 9076897039547911536652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 900806791725080606) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 86869471985694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 16175079617) (lf 91269531746326) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1107967979624726550) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 8265042151815214858270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 882796796832153638) (lf 1925351) (lf 1925351))) (node (node (lf 9740061023700435124228) (lf 3178809) (lf 134153572876356) (lf 9740061023700435124228)) (node (lf 131404458745999) (lf 963849490866176016) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 1144037459110920232) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205487591464) (lf 138004279394384) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96216999387275) (lf 3514795) (lf 9003074065242245660740) (lf 96216999387275)) (node (lf 135802102669479) (lf 12885426216) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 1008906380142968886) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144045712696983726) (lf 1044909887320621064) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532423) (lf 12080021539) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 139650862661696) (lf 12953575607) (lf 12953575607)) (node (lf 123159866687700) (lf 698140415009931276) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 7305739393590442262542) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597587) (lf 3522833) (lf 129753378816036) (lf 1597587)) (node (lf 57727112241161) (lf 112155421147203) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 954857684640038952) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1269840) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3227973) (lf 134154915053656) (lf 2885804043)) (node (lf 16308953267) (lf 8855247882485865283600) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 954857687056285740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1130538762775740532) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 3244399) (lf 1062977062656868432) (lf 44531361882121)) (node (lf 35737953558569) (lf 11543363628) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1008916275747618888) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 82472767504396) (lf 1990771) (lf 1990771))) (node (node (lf 19059081228) (lf 13691805772) (lf 19059081228) (lf 19059081228)) (node (lf 12953575609) (lf 14227767374) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 1130538755796418572) (lf 1826971) (lf 1826971)) (node (lf 66528306077785) (lf 1071934784022380558) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 9076897052742051069988) (lf 13221568645)) (node (lf 1417261) (lf 9664004112) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 100060793061416) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 101165472284728) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674757) (lf 3539277) (lf 891813886658396216) (lf 42334217674757)) (node (lf 134702322573461) (lf 7822338300747308433424) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 1008901980485697582) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 172627486720042) (lf 131953073193006) (lf 172627486720042) (lf 172627486720042)) (node (lf 119311441649815) (lf 123153356161102) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 828739302619283468) (lf 8121131093) (lf 8121131093))) (node (node (lf 15033680016) (lf 16107462768) (lf 15033680016) (lf 15033680016)) (node (lf 97926090784102505085681668) (lf 15033368672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 1130533258775068692) (lf 6376054863) (lf 6376054863)) (node (lf 1720444884563640382) (lf 129752305074196) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 8560262118987189125158) (lf 2617434119)) (node (lf 1062952877763625100) (lf 6420178585559972954128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 112158239719464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3178841) (lf 9003056044246666379320) (lf 1171471)) (node (lf 1499191) (lf 98966650126366) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1144013269854961716) (lf 16309199059) (lf 16309199059)) (node (lf 69826438291535) (lf 7231952413996934955016) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 116560313360530) (lf 10939924496) (lf 116560313360530) (lf 116560313360530)) (node (lf 9224227824150015983770) (lf 112162400469046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348809) (lf 882790748243132424) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440377431) (lf 6789077437138304417806) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274414891845003001860) (lf 94568939094056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7379481342685233922078) (lf 1630279) (lf 1630279)) (node (lf 193520556818520) (lf 1107970730551590934) (lf 193520556818520) (lf 193520556818520)) (node (lf 16107962560) (lf 118757322850326) (lf 16107962560) (lf 16107962560))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 9076897045045469675542) (lf 1138821)) (node (lf 127005875364007) (lf 1144013272338382900) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 1080950779504345118) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 972868789379727398) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083120300038) (lf 3473723) (lf 129755660517446) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 1143993478645350416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 7527082324569524437036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992019110461640) (lf 1130533263338471512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911371) (lf 3228003) (lf 1107994367903793222) (lf 96217938911371)) (node (lf 135802505322663) (lf 14227767336) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 918844280381472840) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913489) (lf 8560262102494514708488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 12215148598) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292335) (lf 117661166649416) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 10403020812) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 8781478919489890746382) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 8560118002699601379364) (lf 1409359877)) (node (lf 57728185999369) (lf 117653516173347) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 810743593928343592) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 15570526312) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3162439) (lf 134155988795496) (lf 13624270987)) (node (lf 64324987412501) (lf 819734302253563920) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523155985) (lf 1008900882584829996) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315742797) (lf 630578719991365640) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956877) (lf 3408241) (lf 1099008059235991632) (lf 9731956877)) (node (lf 66524816023605) (lf 131952938975276) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254295) (lf 1080976068271784012) (lf 65426915254295) (lf 65426915254295)) (node (lf 13651122103080490516530) (lf 6789140486433576091660) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1288081174635470870) (lf 14227767331) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581245) (lf 983118) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 747682759824424974) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466033208) (lf 9002983963562884136974) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11140726822) (lf 11074183301)) (node (lf 1351104630041640972) (lf 100065222246416) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972888033719779464) (lf 100063611633704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986864231) (lf 1071957876786708536) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 3211601) (lf 972878680488017976) (lf 112709673787531)) (node (lf 101716973625493) (lf 1008885487811280912) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192721) (lf 8265096203806836424750) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152620) (lf 8560036922513145774088) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 105565196386356) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 1144030862041350228) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852433461) (lf 9076626823570268815372) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 1335416) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 17046683768) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 747682760361295894) (lf 6375989279) (lf 6375989279)) (node (lf 17114783983) (lf 9002839851673342902292) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 12348686392) (lf 10134560903)) (node (lf 61026049777679) (lf 7379409277394614468624) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 131948912164904) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 1130522267014070342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3342681) (lf 891820483728162884) (lf 43432789811215)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 8855446060660679245876) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 9002839845076273135624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650327059) (lf 918813493921603600) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565801316524) (lf 123157516910646) (lf 105565801316524) (lf 105565801316524)) (node (lf 66526963769429) (lf 85221278613512) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440148023) (lf 9076473702282449567758) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 810742502000967812) (lf 13086867496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768226848834) (lf 783713204634501150) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843421) (lf 16845668388) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 8560036937906308562980) (lf 1138823)) (node (lf 1035923583015338118) (lf 1144014371850010678) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 1008893186003435550) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3408193) (lf 15570108496) (lf 79174032212100)) (node (lf 3691421747) (lf 7379481334988652527632) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 8265042159511796252716) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957033582792) (lf 1130538760896692312) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 783705509597364358) (lf 3211625) (lf 9002983994349209714758) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 983080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 954873077803106376) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171728) (lf 9003056017858387312648) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 139651399532616) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 891797947766325260) (lf 1827037) (lf 1827037)) (node (lf 1144050110474928310) (lf 891790796914212878) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 8781532974780047196196) (lf 2483134469)) (node (lf 7181033515) (lf 963886881576763476) (lf 7181033515) (lf 7181033515)) (node (lf 99135754491495030974873608) (lf 1080959575597105192) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241445) (lf 15973179502) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140957195) (lf 3293511) (lf 134156391448686) (lf 1140957195)) (node (lf 64324987297813) (lf 900799095546380304) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192783) (lf 8264961095818015064110) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 639585919246123016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3195253) (lf 9076843038133824847960) (lf 1204243)) (node (lf 106115288719541) (lf 100067235512366) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 8855446073854818779212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966579351) (lf 14362001443) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 131955623329876) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 1130512367651176462) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 9076870019049658892302) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3260709) (lf 130853024677926) (lf 1105927)) (node (lf 130303739125925) (lf 9664315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 954873077803057192) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3293523) (lf 1098979471933440056) (lf 112711552868493)) (node (lf 134702859460757) (lf 954842293893496848) (lf 134702859460757) (lf 134702859460757)) (node (lf 101553901350691461298454544) (lf 9371765743541136310324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080994217999302828) (lf 108860778528776) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3556941829) (lf 3359103) (lf 3556941829) (lf 3556941829)) (node (lf 1564827) (lf 116560312827956) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 1144037459111116896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416615636) (lf 9002983962463372509196) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 900806791724859422) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 891797948437413910) (lf 15101321375) (lf 15101321375)) (node (lf 9408965512754617893054) (lf 9003074038853966594068) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 130854232637496) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 783705503087001616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12248998395249496195084) (lf 1008922871206674472) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642313) (lf 1071965573368102982) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25840603750407) (lf 3473755) (lf 1044942872669454404) (lf 25840603750407)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 9371810780636921724982) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735727) (lf 8560172030501967134728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 10603749406) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 109964048269376) (lf 4362592287) (lf 4362592287)) (node (lf 12691792317210438565960) (lf 1044920334828765192) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975031351) (lf 6789149494732342476814) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 819741998834958366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 1130512369127571492) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 9076626829067826954262) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 972859988790345750) (lf 90117)) (node (lf 56628540203047) (lf 1008913530458210348) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 8265006123018195828766) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 1130538757407031332) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3359031) (lf 118760409858116) (lf 1122313)) (node (lf 105015105872015) (lf 918813493921382416) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 1144031961552699432) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487820840) (lf 118757658394704) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81605370723245044590043146) (lf 3408225) (lf 9002983993249698086980) (lf 81605370723245044590043146)) (node (lf 105015777091751) (lf 11677319208) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623812) (lf 1144014369366589494) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1080995317913796782) (lf 8560181037701221892104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (node (lf 119311441764553) (lf 1130537656016338952) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421719) (lf 127552879132686) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335435) (lf 3408145) (lf 11006509092) (lf 1335435)) (node (lf 57727112241189) (lf 109956397858883) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 864785690750451752) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 16845930564) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576452) (lf 3547567) (lf 127557845188696) (lf 109960827576452)) (node (lf 12148170899) (lf 9371729694952907980816) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 1080958476085739564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3195245) (lf 1062968266563715152) (lf 9346855575561)) (node (lf 35737953558581) (lf 105564659515436) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 8265105225299742343240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194345) (lf 6051198665889813790732) (lf 16175194345) (lf 16175194345))) (node (node (lf 19059081228) (lf 13690830883) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 131955086458956) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827027) (lf 1130534357749841932) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 972855590743834638) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 8707908128071660404772) (lf 9463472261)) (node (lf 11745452171) (lf 1144037463741677664) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 1008905279020367912) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3375437) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 101716973740181) (lf 900799098364952592) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 8855355985369596788782) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 6125057697579801018376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570224147) (lf 3424633) (lf 5570224147) (lf 5570224147)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 122610110881991) (lf 1080981565829988430) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131123) (lf 129751768203276) (lf 8121131123) (lf 8121131123))) (node (node (lf 15101075615) (lf 15033172035) (lf 15101075615) (lf 15101075615)) (node (lf 1728707) (lf 14362280022) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 16845537300) (lf 6510338127) (lf 6510338127)) (node (lf 25502318700) (lf 101165002326036) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 8707745999584586399782) (lf 1543626759)) (node (lf 1062944631225090188) (lf 9664659472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 1144024264971190312) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 3408215) (lf 9076770962947600744504) (lf 918828891648401546)) (node (lf 9002839869819446395028) (lf 10603528222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151123) (lf 8855337974269622157364) (lf 5839151123) (lf 5839151123)) (node (lf 62129856700463) (lf 130851011411976) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 139650057355316) (lf 1400987) (lf 1400987)) (node (lf 1777753) (lf 10402988040) (lf 1777753) (lf 1777753)) (node (lf 134705476960436) (lf 8781316789903305113614) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1351717) (lf 918821190502998046) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144001175226744862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018385) (lf 1130533258909286422) (lf 53332690018385) (lf 53332690018385)) (node (lf 17047617760) (lf 101165136543766) (lf 17047617760) (lf 17047617760))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8560262110191096102934) (lf 155659)) (node (lf 88859811120682653817520134) (lf 954862087988478004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 900806794946347038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 891803996086911014) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 3277113) (lf 13288210502) (lf 9740205138888510980100)) (node (lf 855780147877691534) (lf 1008885487810969616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 131949449314344) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 108807751488355205353373736) (lf 138004682096720) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 87420906365063) (lf 3539297) (lf 972886377069412422) (lf 87420906365063)) (node (lf 135802102669463) (lf 13422362664) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 9371954895824997842998) (lf 134704470319253) (lf 134704470319253)) (node (lf 1974385) (lf 1062924286098538504) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 12080930868) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 112163608428616) (lf 12953575599) (lf 12953575599)) (node (lf 119311374647496) (lf 1130485979237498892) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323383) (lf 828740402130911246) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 112163272900684) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 1008900880973791272) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 2056272) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3260741) (lf 135254426697816) (lf 5033287691)) (node (lf 16308920467) (lf 810727105817378832) (lf 16308920467) (lf 16308920467)) (node (lf 44535523156041) (lf 8855401020266358947884) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 76974940848136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851340) (lf 3285391) (lf 1099005860212703312) (lf 1225023080250851340)) (node (lf 66524816023607) (lf 116559775957036) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426915254355) (lf 9371954905720602493000) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986913395) (lf 7969669056758351577100) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 639011) (lf 1302559) (lf 1302559)) (node (lf 12953575609) (lf 14362001486) (lf 12953575609) (lf 12953575609)) (node (lf 1728715) (lf 1130484879860072462) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 1107963581578215438) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 101166210285606) (lf 10000375941)) (node (lf 24741897609229) (lf 94567664025616) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 954863182198259752) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 138001057972280) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167751181) (lf 3359055) (lf 7969885253729721565240) (lf 5167751181)) (node (lf 103916265447589) (lf 8855355968876922372112) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 1080959575597367342) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 11677925422) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 131949449314382) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 7969822179145682452492) (lf 8121131061) (lf 8121131061))) (node (node (lf 15033958558) (lf 16107044931) (lf 15033958558) (lf 15033958558)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884563509310) (lf 130851816718356) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 8707908129171172032550) (lf 4764917767)) (node (lf 1433647) (lf 6641539514444890226704) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1144026463994478632) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 108862053679174) (lf 16577781959) (lf 16577781959))) (node (node (lf 17043571204107) (lf 3211609) (lf 9076843020541638803512) (lf 17043571204107)) (node (lf 65424767508531) (lf 100066161770526) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 7305739390291907379208) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 9664225296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 12214452278) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769431) (lf 1130511267736879112) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440377399) (lf 7305586271203111387150) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99517413499013) (lf 100066497314856) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 783713201815928862) (lf 47834058006599) (lf 47834058006599)) (node (lf 193520556818512) (lf 1130538756467507222) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 91270471270436) (lf 1204357)) (node (lf 127005338427527) (lf 963870386754863158) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 86869472296990) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152083120300036) (lf 3506491) (lf 130855172161606) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 774698308798349328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 7822230229749414133804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957033582820) (lf 1071975468972752984) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911367) (lf 3309923) (lf 8560262136579375169606) (lf 96217938911367)) (node (lf 135801968320663) (lf 14362001448) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 7822338331533634011208) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 8707836055084459556872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851410) (lf 12214362166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 123158724870216) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 16845471756) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 9002839848374808018958) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 9002839860469435924516) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 117658683621454) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874249) (lf 900815587817930792) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 16846225512) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3211591) (lf 135255500439656) (lf 13624500363)) (node (lf 31339638464533) (lf 7896026197850478526480) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 7084369475098456277038) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742765) (lf 8707493781512778776584) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731956873) (lf 3457393) (lf 1108019656671526992) (lf 9731956873)) (node (lf 66524279119913) (lf 11543707692) (lf 66524279119913) (lf 66524279119913)) (node (lf 47834326425623) (lf 112158239735884) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 7231862344203410636812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470862) (lf 14228414548) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581241) (lf 17046683726) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 10403037198) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 9076770939857856561166) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 118758396592166) (lf 13221666949)) (node (lf 1351139264859291684) (lf 105562780467216) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1044945627757707400) (lf 1144014369366392872) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 1130534360702631992) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3244369) (lf 1044936275599687736) (lf 112711552835723)) (node (lf 134702591025317) (lf 1080943082922950672) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901350691461298487368) (lf 1008901982096457774) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8855504637150434525356) (lf 8707610875103090622472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 109963242962996) (lf 2056381) (lf 2056381)) (node (lf 122609976533143) (lf 1008923972329013334) (lf 122609976533143) (lf 122609976533143)) (node (lf 112434528969722038816768052) (lf 972854491232206860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 303139) (lf 983107) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 774706000279437342) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523603999) (lf 10403102742) (lf 8523603999) (lf 8523603999)) (node (lf 17114783967) (lf 8707745989688981749780) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 118759604551736) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 711647911196475408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 8053702696) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 1044943975603830854) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3359067) (lf 7969885260326791331908) (lf 43433863553039)) (node (lf 65424633258007) (lf 10603839518) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929188018558074372242) (lf 1008905280631341108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836371475) (lf 963859940119330832) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 137997836746760) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975260759) (lf 90169483231246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1026919682631049378) (lf 123158389325864) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 9371729702649489375262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843417) (lf 1130504672546062372) (lf 1843417) (lf 1843417)) (node (lf 3227907) (lf 7305739397988488773654) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 8707610890496253411364) (lf 1204359)) (node (lf 1035927981061849222) (lf 918839888039215168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 9371954882630858309662) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3440961) (lf 15838576720) (lf 900799099506311300)) (node (lf 3691405331) (lf 783705505234534416) (lf 3691405331) (lf 3691405331)) (node (lf 44535523106831) (lf 8855337969871575646252) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957033566408) (lf 1130533264412213352) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 783713206245908618) (lf 3260777) (lf 9076770970644182138950) (lf 783713206245908618)) (node (lf 9076626847213796245654) (lf 17046683688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 963880277192065096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662138960) (lf 8781713103371979554824) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 13690847308) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 972862741059141644) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 7969885230639977381902) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 9076680879959936892964) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 116559172272212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 95665565057064) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020005387) (lf 3342663) (lf 135255903092846) (lf 3020005387)) (node (lf 11363446580124630417428) (lf 7822320286348798918672) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53331750412305) (lf 9371765740242601426990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315693645) (lf 8707502788712033533960) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3162487) (lf 9003074076237361938520) (lf 1543675923)) (node (lf 105565532897460) (lf 105564793733166) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579343) (lf 14362632278) (lf 14966579343) (lf 14966579343)) (node (lf 680003) (lf 14228062292) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045)) (node (lf 25502318700) (lf 9076897040647423164430) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 134151559610406) (lf 1006706695)) (node (lf 130304812884133) (lf 116557896908816) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 963880277192015912) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3342675) (lf 1107986671322398776) (lf 112711552835717)) (node (lf 134702322458773) (lf 8855446040869469945872) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553901350691461164236816) (lf 7822284277342989189172) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 9127460872) (lf 1957999) (lf 1957999))) (node (node (lf 5704425477) (lf 3383707) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 117659824472116) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571222) (lf 1144046255204139120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 9076770938758344933388) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 86866653413406) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 85222218137622) (lf 17114587351) (lf 17114587351)) (node (lf 17114734817) (lf 90170020102166) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 134152767569976) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124497688531386380) (lf 116556286296104) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642281) (lf 1130534361642156102) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789794823) (lf 3490139) (lf 1062957271447371844) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 131951999451166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 900819986267308086) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 8707745983091911983112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777031044682629126) (lf 1335336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523358271) (lf 112163071557696) (lf 8523358271) (lf 8523358271)) (node (lf 12691900403601495457864) (lf 1130531058946473992) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113039213253971786519593014) (lf 9076545759876487626766) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7896026205547059920926) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1130522264732368932) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8707745990788493377558) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 1062931982679932950) (lf 548869)) (node (lf 56628003266567) (lf 1144008874291871788) (lf 56628003266567) (lf 56628003266567)) (node (lf 963880284776317062) (lf 900806792127774750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 11141341222) (lf 1876163) (lf 1876163))) (node (node (lf 22541129293831) (lf 3424567) (lf 127556503011396) (lf 22541129293831)) (node (lf 131404458746023) (lf 79170072018960) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 1080987063388209192) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 138003205521488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723245044590043142) (lf 3473761) (lf 8707908145663846449220) (lf 81605370723245044590043142)) (node (lf 105015777091735) (lf 12080021544) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308436063486623764) (lf 8855392018564662329398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144046262788374702) (lf 8707754990291166740488) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782145171) (lf 11677319203) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 131954281152576) (lf 8523341871) (lf 8523341871)) (node (lf 123709622509769) (lf 698139315498287116) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 130851414065166) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597579) (lf 3457297) (lf 118758262374436) (lf 1597579)) (node (lf 31338833174537) (lf 1144024267454660680) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 900814488306286632) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 13288824902) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3178821) (lf 129756868477016) (lf 1006739467)) (node (lf 16308936883) (lf 810727102998806544) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 94566053691436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 1130537662861443182) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3244397) (lf 1098997064119550032) (lf 44531361898509)) (node (lf 31339772813353) (lf 109962706092076) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 963880279473832008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 81373255860236) (lf 16175177961) (lf 16175177961))) (node (node (lf 2326548) (lf 13691543628) (lf 2326548) (lf 2326548)) (node (lf 21475369022) (lf 13691191372) (lf 21475369022) (lf 21475369022)) (node (lf 1827019) (lf 1130537656284774412) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 1044913185855504398) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 15772016811) (lf 139648916504696) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 98964099989544) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1130511270958104632) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005381) (lf 3457357) (lf 9002893914660080746552) (lf 3020005381)) (node (lf 99517816152213) (lf 9371846788543219826704) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 9371864819434403758126) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 117659421818926) (lf 516139) (lf 516139)) (node (lf 122610110881943) (lf 117655797940302) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852679221) (lf 130851279847436) (lf 7852679221) (lf 7852679221))) (node (node (lf 15101075601) (lf 15033983072) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 1130504671472320532) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 9932767252) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 972868784883367974) (lf 2617368583)) (node (lf 1062952877763674252) (lf 139647641436176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 1008918473160097832) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3424599) (lf 8707908139066776682552) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 900818889574252596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438324303) (lf 134149546344456) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 105565330604086) (lf 2056363) (lf 2056363)) (node (lf 53332287348821) (lf 16845438984) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 86866653634590) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 7379472335485979164702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 1071941933532561430) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17047617728) (lf 108861718052886) (lf 17047617728) (lf 17047617728))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 9002983967960930648086) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 963869287243235380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 9371864810638310735902) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1130512369261789222) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 118760544075846) (lf 79791760605864921497911300)) (node (lf 1071961176664260774) (lf 1080943082922639376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 1144046255204073512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132506789404873) (lf 138005219033168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387271) (lf 3162467) (lf 1044943972181082182) (lf 96216999387271)) (node (lf 100617327796375) (lf 13690830888) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237829) (lf 1144019866924728384) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946281) (lf 1071931485487497224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 12080144436) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575583) (lf 13422411848) (lf 12953575583) (lf 12953575583)) (node (lf 123159866687688) (lf 747682759690207244) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 7969822180245194080270) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3277077) (lf 134151425392676) (lf 1089541)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1080958476085461032) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 14496784472) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3293509) (lf 129757942218856) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 7379517363785671557136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 9371909854331165917228) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 6789032397843495747592) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 3309935) (lf 1108013059601662032) (lf 1225023080250851336)) (node (lf 66524279136297) (lf 117659287601196) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426915254343) (lf 1080973869785677896) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679219) (lf 6125057699778824273932) (lf 7852679219) (lf 7852679219))) (node (node (lf 1288063580368977934) (lf 639043) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581247) (lf 15033172046) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 698140415144149006) (lf 2056403) (lf 2056403)) (node (lf 66528305946681) (lf 8560262105793049591822) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 107763280150566) (lf 11074117765)) (node (lf 59926403964941) (lf 95667175669776) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 1008906378532012072) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 1130522266074546232) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 8781541992974418231352) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 918813496874467344) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 95665565319214) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 91268592222216) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 139649654702126) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 139646433427534) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 8560117989505461846028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 123158188507280) (lf 16107724912) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681115941660810297348) (lf 16107110512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 1720444884026638398) (lf 134150351650836) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 107764488110136) (lf 4765048839)) (node (lf 61026049810471) (lf 6715326490739862650896) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 117653516173352) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 138001997496390) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226315) (lf 3277145) (lf 8781713129760258621496) (lf 25839664226315)) (node (lf 31339772698647) (lf 105563719991326) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 954862085102796852) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 828737103596027912) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313360516) (lf 89619861667856) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882121) (lf 891797947497889800) (lf 66526426882121) (lf 66526426882121)) (node (lf 69827109511255) (lf 7969669057857863204878) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229502117) (lf 109962102112296) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 8264925058224903012382) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556769360) (lf 747687708499165220) (lf 193520556769360) (lf 193520556769360)) (node (lf 3187075) (lf 129752439291926) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 6789149506826970382372) (lf 1335429)) (node (lf 819750800901554310) (lf 1080963977066709046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1144001175227056158) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3350935) (lf 135253218738246) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 6641611572038928285712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097415308) (lf 7896071249239915102252) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080992019110461640) (lf 1130534362850115672) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6420178585566483398790) (lf 3342691) (lf 8707836089169320017990) (lf 6420178585566483398790)) (node (lf 7010591510958326464662) (lf 15033172008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 8855355999663247949896) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 9002983960264349253640) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870385950048390) (lf 12885426211) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 131954818023496) (lf 17114325175) (lf 17114325175)) (node (lf 680011) (lf 1130504670935449612) (lf 680011) (lf 680011)) (node (lf 1144050111280234678) (lf 9076626824669780443150) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 7969876235535350530084) (lf 4630585349)) (node (lf 1400875) (lf 117660831105102) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 95662746484776) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 15838961772) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 130857722298476) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 8264961079325340647440) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434569) (lf 819750794927980590) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194637) (lf 78074452492296) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940489) (lf 3482023) (lf 8781695132953935151192) (lf 9731940489)) (node (lf 66524816023593) (lf 139649520484396) (lf 66524816023593) (lf 66524816023593)) (node (lf 65426781003799) (lf 8855392030659290234956) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 7969732107153134878732) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777367054) (lf 14227767363) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 9224371956932425629850) (lf 16845488142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 8781695092272004923406) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 127554489745446) (lf 13221798021)) (node (lf 1351139264859291660) (lf 109960827043856) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8560262138234951729288) (lf 918844280247222312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 1130537659237564472) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3260753) (lf 1062950674377605176) (lf 95117487743109)) (node (lf 134702591025301) (lf 79172890902544) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553310987325458780586000) (lf 1080959576134516782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1080994218401956012) (lf 101164197019656) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3556941843) (lf 3506557) (lf 3556941843) (lf 3556941843)) (node (lf 1564851) (lf 112162266251316) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 9371954913417183887446) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1044912086343876620) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 319523) (lf 1597560) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 783713199668396062) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321431) (lf 16845553686) (lf 15101321431) (lf 15101321431)) (node (lf 17114783935) (lf 1062930883168305172) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 127555697705016) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 711647914015047696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 139646433083432) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642343) (lf 1130531063107223622) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25840603750411) (lf 3391835) (lf 8560181070686570725444) (lf 25840603750411)) (node (lf 65424633159703) (lf 116558836432926) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9371954894725486215220) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 882780299124572168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650327047) (lf 1144003925214478352) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592311) (lf 12214796342) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769417) (lf 972862740790706184) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975260727) (lf 8781388847497343172622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026915284114751620) (lf 819749701120606252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 8264952079822667284510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1130511269615927332) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 7969822184643240591382) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 101166076067876) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 9372026940224896368670) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 12349300792) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3473729) (lf 15972810832) (lf 900799099506311300)) (node (lf 7717937171) (lf 7895990169053459496976) (lf 7717937171) (lf 7717937171)) (node (lf 61028331806735) (lf 9371846803936382615596) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908614) (lf 3309929) (lf 9076843028238220197958) (lf 783713206245908614)) (node (lf 9076653869361651826838) (lf 95669054717996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1080973869248528456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792527921232) (lf 9003074032256896827400) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269907) (lf 13422362659) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 8560181040999756775438) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 11745468587) (lf 117658683899990) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1144009971319816232) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 16375832692) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167489035) (lf 3375433) (lf 7305793459875714990136) (lf 5167489035)) (node (lf 11363716797751741530148) (lf 7896107262643771342864) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 62127843434513) (lf 9371810776238875213870) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315497005) (lf 8781289765007005958152) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 3252619) (lf 9076897081329353392216) (lf 3422724115)) (node (lf 12416630964) (lf 109962840309806) (lf 12416630964) (lf 12416630964)) (node (lf 103367511432038939215052822) (lf 1008922871206674510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 9395896332) (lf 16309182643) (lf 16309182643))) (node (node (lf 8191210140077751713934) (lf 14362001475) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 139652204838996) (lf 1614019) (lf 1614019)) (node (lf 123160135106764) (lf 1130493676355878932) (lf 123160135106764) (lf 123160135106764)) (node (lf 25502318700) (lf 90169885884436) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 130303739076749) (lf 117657408552976) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1008916274136809512) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 107762542051396) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3424597) (lf 8560262128882793775160) (lf 774698310208405636)) (node (lf 6936804533563976614036) (lf 9371954874934276915216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 864790092555223092) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 118756383326216) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 123157382692916) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 698140414741495816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706416484532) (lf 9003056020057410568204) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 963857187447570462) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 137998776270870) (lf 14967038111) (lf 14967038111)) (node (lf 17114734785) (lf 7231862349700968775702) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 135252279214136) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 819734300642836496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 1008923970718318632) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 1130537660177088582) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 3539291) (lf 1098986069003206724) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 10604183582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 963870381587415094) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 8781532959386884407304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044238822162438) (lf 1597480) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 12885540928) (lf 4228309039) (lf 4228309039)) (node (lf 12691900407449987498056) (lf 1130533257969762312) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113039213253971786519461942) (lf 101164599672846) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 30239724216359) (lf 94568939372588) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 8264961087021922041886) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 891795194960723990) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 1071939182068891670) (lf 90119)) (node (lf 88859811120685952419553314) (lf 900815593925050414) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035937878814244998) (lf 7896107270340352737310) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 16845684774) (lf 1876131) (lf 1876131))) (node (node (lf 40134926016521) (lf 3522871) (lf 130855037943876) (lf 40134926016521)) (node (lf 131403384938639) (lf 954842291477217296) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 123153356161064) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751456828358694338600) (lf 127553751547984) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87420906365067) (lf 3490145) (lf 9003056050843736145988) (lf 87420906365067)) (node (lf 101717107859607) (lf 12214255656) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 8265105215404137693238) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788341934) (lf 972852292208951304) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985488007) (lf 11677491246) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 12885884992) (lf 8523341855) (lf 8523341855)) (node (lf 123709622493385) (lf 1130484879725854732) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805995245751) (lf 134149948997646) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335443) (lf 3490065) (lf 127554355527716) (lf 1335443)) (node (lf 57728185999399) (lf 112161125417036) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 94563234840616) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 16845946950) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3195205) (lf 130856380121176) (lf 2885787659)) (node (lf 12282388627) (lf 7822230214356251344912) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 8265096202707324796972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3211631) (lf 1108004263508508752) (lf 44531361898505)) (node (lf 66524279136309) (lf 112161729380396) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834291348) (lf 8855446071655795523656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990184) (lf 6051207673089068548108) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2326540) (lf 13690830915) (lf 2326540) (lf 2326540)) (node (lf 21475369016) (lf 139651667968076) (lf 21475369016) (lf 21475369016)) (node (lf 2056415) (lf 1107970729880502284) (lf 2056415) (lf 2056415)) (node (lf 66528440164409) (lf 1062927584633421838) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 9076870031144286797860) (lf 11074084997)) (node (lf 15771984011) (lf 86871082516496) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 900819985864507432) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 1130512370469748792) (lf 1892455) (lf 1892455))) (node (node (lf 5167489029) (lf 3490125) (lf 9076680890955053170744) (lf 5167489029)) (node (lf 134702322573477) (lf 918813494055895056) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 963865983540903982) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 6789140484234552836104) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 123156980039726) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 1144031961552699470) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 135249326424076) (lf 8121131109) (lf 8121131109))) (node (node (lf 12886196368) (lf 16107044899) (lf 12886196368) (lf 12886196368)) (node (lf 97926681115943860034904130) (lf 131956428636256) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338079) (lf 1130512368053829652) (lf 6510338079) (lf 6510338079)) (node (lf 1720444884563640414) (lf 118757188632596) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 1062940778772955174) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 711647908646338576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1080976068271767592) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 3490135) (lf 8781695115361749106744) (lf 918828891648401540)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1080962874132250676) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 135249057988616) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 116558232961156) (lf 1335363) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056347) (lf 109963377180726) (lf 2056347) (lf 2056347)) (node (lf 66526426882133) (lf 828747552714588168) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511283) (lf 82472901722126) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274378863047984037892) (lf 1144003926154002462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 6715398556030482104350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1130537656955863062) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17047486656) (lf 10066984982) (lf 17047486656) (lf 17047486656))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 9076843001849941131286) (lf 1106053)) (node (lf 100617059360903) (lf 98966986227764) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 963857187447881758) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 91269867634726) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152082650513412) (lf 3391803) (lf 127556637229126) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 79172890591248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 139646433427496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789388489) (lf 1044953871208480856) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938927759) (lf 3195235) (lf 1062958370958999622) (lf 96217938927759)) (node (lf 135801968418983) (lf 639016) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007239381) (lf 954868682172563520) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946257) (lf 1098953083654373384) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 819742003734659206) (lf 12214255651) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (node (lf 123159866671304) (lf 1130494775330652172) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805189939383) (lf 8560117990604973473806) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 872488965) (lf 3293461) (lf 135250937036836) (lf 872488965)) (node (lf 57727112224777) (lf 1008918479804039244) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 94566053412904) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 16846094424) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3342661) (lf 130857453863016) (lf 13624254603)) (node (lf 1482805) (lf 7527091316375616405520) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 8855446056262632734764) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194667) (lf 7231754255613330292744) (lf 7584194667) (lf 7584194667))) (node (node (lf 79724190736521) (lf 3375473) (lf 1071986461069115472) (lf 79724190736521)) (node (lf 35737953542185) (lf 123156845821996) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 1144024264971583560) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896979) (lf 90169349013516) (lf 7986896979) (lf 7986896979))) (node (node (lf 1288081172555022350) (lf 1597518) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559225) (lf 16107044942) (lf 12953559225) (lf 12953559225)) (node (lf 1728667) (lf 1130485979371716622) (lf 1728667) (lf 1728667)) (node (lf 66527500640313) (lf 8781623034677966864398) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 108862791794726) (lf 13221601413)) (node (lf 59926403915789) (lf 98965710602256) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 1080963973643681832) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274535) (lf 1130533261190987832) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3178833) (lf 9076689898154307928120) (lf 95117487743115)) (node (lf 134702859493557) (lf 9371864802941729341456) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843385361) (lf 1144009971320078382) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218402152652) (lf 6789149491433807593480) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 1548459) (lf 100067638165556) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 1008922872817385556) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 9002839847275296391180) (lf 7852564533) (lf 7852564533))) (node (node (lf 15033958544) (lf 983075) (lf 15033958544) (lf 15033958544)) (node (lf 117111747322053) (lf 139654083887216) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 1130493676490096662) (lf 8523604047) (lf 8523604047)) (node (lf 14093884494345342271550) (lf 8707691946493453205524) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 108863999754296) (lf 9597689991)) (node (lf 61026049810447) (lf 7084261372214724771856) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 123151745400872) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 972886381565771846) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3293529) (lf 9076897063737167347768) (lf 25840603766799)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 9371909858729212428340) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 8560117987306438590472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 900799095143424016) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 117659958689846) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 1130512367248523272) (lf 53332287332425) (lf 53332287332425)) (node (lf 69827109511223) (lf 8781325797102559870990) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229436549) (lf 109955995164712) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834057990151) (lf 8855220868584682405918) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 130851950936086) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 7231871364596804927524) (lf 1597573)) (node (lf 1035927981531652258) (lf 100066497855542) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852103) (lf 9371909846634584522782) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1071947981182058534) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3375425) (lf 14496235600) (lf 110510650499205)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 900814488709169196) (lf 61028331806795) (lf 61028331806795)) (node (lf 128108541542600) (lf 1130537661385048152) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 711647915559436422) (lf 3178857) (lf 8781623065464292442182) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 16107044904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 918844283200045128) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171752) (lf 8707908112678497615880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870386419851398) (lf 12886237248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819226783) (lf 13422755912) (lf 12819226783) (lf 12819226783)) (node (lf 190221820510282) (lf 882790748511567884) (lf 190221820510282) (lf 190221820510282)) (node (lf 1112522164304265398) (lf 8560172033800502018062) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3277079) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 3154485291) (lf 123158389325902) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 1008901980485435432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 16846258284) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3260743) (lf 135255768875116) (lf 1155085)) (node (lf 64325255864341) (lf 7527172381168909221904) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523123217) (lf 7896026214343152943150) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194605) (lf 6789041405042750504968) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724123619464) (lf 3359091) (lf 9003056061838852423768) (lf 79724123619464)) (node (lf 11511308769138242404392) (lf 98967723868206) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 65426780905495) (lf 954875279242330188) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 9076536751577721241612) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 14228676692) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 891797947900542990) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 9003056021156922195982) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 129753513033766) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 112159850332176) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 109956397858856) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798663) (lf 1130538758749208632) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787525) (lf 3293521) (lf 1071957873766563896) (lf 112709673787525)) (node (lf 103915996881045) (lf 1143993478645661712) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901283135817486237712) (lf 1144009971320422446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1067481769849749676) (lf 107761266884616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425491) (lf 3539325) (lf 5704425491) (lf 5704425491)) (node (lf 1564843) (lf 12080234548) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 1080987063925211232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 8560262104693537964044) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 17046683683) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 819741997224230942) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114603743) (lf 1130504671606538262) (lf 17114603743) (lf 17114603743)) (node (lf 17114718399) (lf 8707836061681529323540) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 129754720993336) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 9371657637358869921808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124497688531386436) (lf 963886874261880872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642341) (lf 1130533262130511942) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43432789794827) (lf 3440987) (lf 972885277557784644) (lf 43432789794827)) (node (lf 93694038668630720082395158) (lf 117658348077086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 1144013269855305780) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 7969876220142187741192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371463) (lf 10940039198) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362592303) (lf 139650191573046) (lf 4362592303) (lf 4362592303)) (node (lf 103972048137830297584173128) (lf 1130522262853320712) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69826975162455) (lf 91268994875406) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1026919682161262724) (lf 864785697394393132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 7527091324072197799966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 9002839852772854530070) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 107763145932836) (lf 1597575)) (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 1144001175227400222) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 16845832248) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3506497) (lf 16375513168) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 8855220860888101011472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 8265060173910305767468) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960523) (lf 1108013062084804712) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206178758790) (lf 3342697) (lf 9076897071433748742214) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 109959216480328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 78074720927756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 117661435084876) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 66528440393817) (lf 8781541969884674048014) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 8781623046772594769956) (lf 4630683653)) (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 900818886352863272) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 16846323828) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020038157) (lf 3457353) (lf 882806687403638840) (lf 3020038157)) (node (lf 11363716797751741530132) (lf 8265042144118633463824) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750395977) (lf 900815588220796974) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 82472499068936) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3277175) (lf 9076897090125446414440) (lf 5570207763)) (node (lf 12886417590) (lf 112161863598126) (lf 12886417590) (lf 12886417590)) (node (lf 119311441748167) (lf 1080980466318344270) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313425) (lf 15033172003) (lf 12953313425) (lf 12953313425)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 747682760227078164) (lf 1826911) (lf 1826911)) (node (lf 3113076) (lf 8707601874500905631764) (lf 3113076) (lf 3113076)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 9002839861568947552294) (lf 2617319431)) (node (lf 846771849111306380) (lf 123154966773776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181295691) (lf 1080973869248479272) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 138001863278660) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 3539285) (lf 8781623057767711047736) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 1080943083460100112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 9371810779537410097204) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 127552476479496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 131953475846196) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 738675560167014408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 9076842996352382992396) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 900809546275553310) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1080950779504033822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 972862741730230294) (lf 17114587295) (lf 17114587295)) (node (lf 17114603713) (lf 7305649325995941199894) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 108864805060676) (lf 13355901063)) (node (lf 96218744414351) (lf 864770297587630096) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1080981565829988392) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 1107994370387132486) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 8560262135479863541828) (lf 81605370651179753903570950)) (node (lf 93696104730989123407757334) (lf 139648580960286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 1008906378532208694) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374758) (lf 891787498379329544) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10256777044239291965446) (lf 11543085091) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309023) (lf 116561118134336) (lf 4228309023) (lf 4228309023)) (node (lf 12691900407449987481672) (lf 1130534357481406472) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113038991888536552793096246) (lf 9530114062) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 56628003282983) (lf 963864889196724268) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007083520135) (lf 819742001653530654) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 1130534359360454692) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p41193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e543058798a567426c84e870d21310876336821ca5630e2c8ff4885928a2212957c6650fa21e4a956c7930f220c4c2ac52ab815a037a954c19f01bd4a9e274873ea54b22cc49cc9491271491e0568116a48b491492352a383be08fc015528780c24a1a950c2ef04154a7e1358702a53b007430d529b8cb60fd61db83f4a1df43bc3d587a921c543be87787af22794a661db806d07ed4a5e1508368a52b1e843cf90dca527014c0b3529183ba19a430d528f8e0e2032553c74b0e922a9a946c949101d4a2e383891691af23fc46b5289a4e2233a943c3b707ea4a1604688b19162251c406523b803648ea941ce3f0f3a390a940c433083235ba93fc23d051549f624d8ab89b9739541598dcaa4f7140c4a888dd928a237293cc3bd089249de02483e4a4eb186c3db87390b6949ce32e8692929b0ddc1d047bb8f7620064a688011287240c2f447b192a21ec4401c80312850f2e1da83ca87e30edc1f85271928e22c2937c5a10b661232936c2ef188d49ae0e981e6a4d301c404d52678cba1a42931c7b724c549961da8623084a0f2a931c7350b6949861598625007a07a292fc62308521a1a073c14502cd038e071801101cd494e92985e8a4bb16ec1e7848ca4b70e0c07e81b2a4b30ddc1d247c78eda1f1a92bc6bd0f8149562f59253874a49464838909113d05b62f484ff034905a60b4801302d9028e0ed80470c860b4c0fb40a18146003c05047f1901e1fbe00687f10fdd493e3538468881701fc205524d8bd6492e3e69249a2ca2402205c3bf0aaa19ac20547f78aaa1fda923d0a320ea1e9c8595245a48a41cc3d290aaa48b1ebc3d1907ca4870e643ec491b8c6e0f7a445c1dd060e086a417c62503cd0216042812900ba3f9a3fdc5150b11145e3fd882e8a13142428b85b49113198c10d47f78626488a3f6c88911161fb43fb893b123649063bf85f70d0d0216094805f010a414291fc6350d2548f60db81912477008408b523985520da291bc5bb092148d61508316a46706dc4768114a463014c0b5512da25a434486987a321b544b691891210f4e44b2918c7af0f4a449a915c549081523b6010819085071fdc476857a810b04a402d8f7f02424894094805b1efe06dc7148e2b010a048413f828324560c1c189830d20e242841b49231076217cc0e65231a12e1e9c58c522b8252016c02c922a8fb31ed43ec522f877a076c02a802aa45b139c2da522b824221747bf522990aa2462913c64500aa0f8a456c8ff115900263d2800890ab252442a5225836e046a911c7330f2d4886157833aa43f0c8c58251858cc2486a0a3c14706d121760db91848fff1ffc42e48318ffe20c205ac19f0169487649588eca3c302c408b4847a3c2211a202c3bf0809486e1df8406a433199c337828ca42b077490a5209877e482290bd1d51b65485610d86630cde1152900d201108d484e36d8290a4232014426480b9016211a8c2c1170042063a466d1851199483e35086fea41b0ecc7f1520b8f6a0874334866d0fb148263378406a40f19b410d52058296063a901c145031d48064ad8900a3ff08f414851fd8b76147a465c5c3094a202c46551fb8cd647e61df840aa3ef47942f551f5877e19bc20551f383ba19bc10e51f189ce149240dc93d103547be4ad88ca905b24ac4164925927a24928f6c7330eb122062dc848c9013202444051eb9292229a8f4c66f043523864ad88e0a3cf20f44814805900a2332438c94f10e1202e40589010bd547968bc8902a3c723848f0c95b1295239e48488e691cb200c47251df915a23fc42d51dd86da46da8edc8a7129223aa8ecc87f128a20fa004c0090002188c1e5868723af229c4a48918a3ab066c0cf8116a3a71a8436851d190fe25144a851cf8cca1bfa8e6c23d05191a6e31a875b0c161a42285c50b0b691a6634c85ff0d35472e30586110dfd47262ff86010dfd471e4218954a38b02dc35691b692b319943c9492f8e3625644ad892ea387058c1ed85269267201449951c1a2ca252a8dfd179235d46f62e786df0f8d46ee18f835d052946e60ef81e106d146de11e8264a2b71b7c8ad51b588ca16d28d9c67b0e3546c603b8116a35f1d2c3df51ad913220f64a7883c904f46541d04807900e209a436c7ed10da08ea8d5c36f04bd46a61e083c30b69469e2b384df0a09469606d81eb04cd468e1609198a343054c3a08520a33f1adc12a519d8d6e1f028cdc2a1233308f41b78368a32f0cc43a583a10f7a46568bc8898a3271adc8bd519186622d4a8c7c36f04c9463614c82faa2d719041f24707928e217a382c7050c121c1a08ec0f122d5046e08d80190239462e4b291898742228640488a0921b1fb448685fca30f460c3e65185926a25828c1c96110f324d443c518187320e2c3f2487792b621da8bfc145005545f62738520a2f71c643e0893122f3253c4a6517780de045a8bac37922e70e948b8c1b322df225c8b6c95b108d45ae2e886df070e1f348b4c1b322cf258c427c909109d45964ad8958a2c702dc132516192b2202c8afc94b0f8145761b78260a2b70dec2e787cd22b30e948abc95912b6225a8aac5c30b8e304a8a9c3a5017e454644f914f834e210e4038842a29b02fc8a5c1a70256208e41e894f1045452625c91478b8617aa8a2c5c706f206c28a1c463091534ce25c84c51a65450635583630b69) (q (ReplayFast.packedGroup 6 0x47ce04091f2a44f0ef491353ed86ba0d5c18b53eb850e1c129f4c4e70aad146628c80e6903b207445253e78266489291ec30b2445082e32781d5247a082a134c2c906d1098e131834f04d14f9621f921aa7c719ac90d53e1809210fc04f53df80ea486a9eec0a502014bfe01f92fea7b705949ecc02101b94f5e333921aa7ab192c91e92e2863b110c1df854706394f4e98a83f4a7a30264024844ea6ab18f49aa519b8722466a9e5c14527954f3e157816aa79b01cc99d4869912a21a29b5c22726d54f2e1898194a7931194248430186020da29e3c099002204629dcc66527714a2e9458684a78b012422492eea7871a8430d523da5161a1a903c1dd0626481a3f6c071026648f219bc64d05e21e9429b87ed066d4c369868684907320e40be533b83ba4cea0cbc66b032d4bfe1da862325fd4f0601a808e873f46b41cf53b5876e4ed29dfc66d0612488a9ded2630b6a0534279491f8c96247a1e6c3b507994eee0ea820aa6d70754327936aa7731f443c852418246023210ec07d03ba0c4c10e49418c7647b248fc91f128249029d6c1dd27594ede018808ea76b14bc1fb53b38a26162a8f4c1dd061247a29d8c2d5275f0ecc1a053ad860e47a29d5c0af0b694ea603d91f8a67f1ccc320933ea67719b499d53a78d421f4437f522b877e19bc91553a5879e16229d1c08123e94d3e8eb92cca5774aec40b45518aa24d3a9d0c3bf00fe1554204539f8b761482926c5c524994e762b78bbaa7370e740e349498e461a42491c94912454e66024809e903b251c40e4929927a24a2970c06102760bd429b92e126514e5e022809ea64718dc9915395836e06429c9c13301354c8e2899322911b256c4468348906f20dc4958812a67b198499e539187660cfa9c7c7330f214e36350871f0da54e2e32984a107e94e26308870282ff03bc0bf5387808a026a203c3bf0cc21114203538583ba47a29a3c77f268e21a2444c1dd1111149e02280988a47148c2cd8526812701b404948399072225447843e5877a0f929c1c3f5270304049bfc82111694df6349937b8c021c0a9bcc65f0d254dde2d585a50aad4dd61ae828aa6e7010c09a8098a6e30d3c145536f808604d404d536d88964d02419c94710654dae176820aa6ab0ef40279354a6d3128437742cd86160cfa161c2cd05860da2049d31f2622075404948a7914e13f44a488eb0afd4d9e34e86bea6cb18dc3495363827605f29b0c60d0c1e00aa9afc3b705ea4bd49949311a62222e29aec061011d4d6e0db9246a6b3229c4a4880f011d4d5e1df8633009e10f49aac48707c54d4e02e808ea6a3121423f85b4a67b18dc99e534f8a9a16d29a6c04b01bd4d2e030931ea6930c3c1888368a66f1c7c99b5347912a2502487c949121e17f29a2c6332661086e0ee821a9277251c49d53438cc210f49a0c6370d2d1e063c0808aa67f146c16a875ea543075402f80938cb24a82048c0910002024a99ec43d0d214cee184821aa6730ed401a83cca66f1a8438153358e3e197438153338e4a1a42991c3bd26454cc63928692a65f20f4424528d848a0da23c0d28d114d1df63c085f90ef94cb601a9308a657075432c82f504154c8e0299322a653075432d820aa64f198c4455323888e0f9242fc1d505da082c991885ea64b0edc0ea865b04160fdc17485290f2d4c8e4a3880d01214c8602580e6a63f0edc32b852d07ed4c76007801f0c8214441f2531b801e006c98cc51302cd4c5e2f9858ca62b47ac45953138fbe1e52988c8ff10cd4c3e2d2848a8a8b184438445418a8a15042da530da4e2245a985c6d10c221d62984c3b50c5a13ec1e65307836e064a93bc7d10f292b7e56a8adf0dbe2b822afc3bf087e49da2aec55d0b46157a982c08124114c0e273855aa6031ccc320861aa5ff13f41e652fd8c82144493c516b877a45aa97dc04b25554b8e17a92e2a5f30edc1fb817b25be22da97bc52f17214bd632b853707ed4bce0dc8f56a5e34b34030891d011e205647f8814a5df01c404f431d8cd601d4204431b86360d5418e52ed808604bc07052eb8c6a1a5a930c1d324c14b8e0ea92e2a5d30754177822704164a2c344486390c6208649e8820a5cf004c007818ea5cb003c0c852e38c9e01a41054403877e100a970c17d10ca4b7e495883685cf01ec20342e385ce0d3417152dd8b8a0e1c3e592dba2ce06c28f4c08123d1065e2a384028327065c00d8192865f0cbc96a477b8c9618843958681122e251c49d877aa5b3076c02681f0a5af0de42e39252a5ab2d8419a8b508ec705140b2475d9e823cf43888f448db31d8c301875c8dab1b6430086d4a5a716e424a52d18186495c35e8255259f254c439c93510e54b363268686a59719140fc52c98dbe4b1e25e9192a58b02b406e52c38e661d6a960c7330c821d6a95fc39106293ede30c802a9f1f3edc7c750d9a1b24b0495f91209eaf05140c84f4b9eae3d2c7a687a91e9d4af625e92bc9f1f3e347c787a91f254b0686c90d29f6f3edc3d787ab1f613ede7d687ad1f6d4afe3d6912a8e1b434c86b870d21a94af607986e31f51461e8c38278a577225448f4f598c7a474a7abd2bb1eb21eac7ab52bb8f5e1eb47ae41e783a600e412781e6a1b3436489287ab21a143663d787a921b14ae639992aea56f02b408a40e1815a038295ac7b50fcd1e66399875e8f2b) (ReplayFast.packedGroup 6 0x3dca0bfcbcd0ad62f02075d0130b164dac225844d081a411481193f1117621a445b92df116647ac32d8067252a409480f8fdb0a5e4f6c09093bd01d605fc02193731f7a407400c801b01be05940b3846b05aa13d4816862d078d4f6e82290230b16103494a8fdb26d61134812852f0896407c9f888b323d6126ca0f943127b63cbaa18c03b08e250f42b883c8a83f4114811858b081a4a547ed936b089a40942978bc2a7b704d452e536b8b161034822902327e222ec434902700ce4a547ed936b203a126c9ed902508924bd409a85f328454f6e2c5840d208a408c94a8fdb093650c294ad3f111660754033849b076e01c49a593bd27b63cbc0d580a51eae06447de813925294116809858b204640842068443088a01d421f9373204a4ef403a9027203e3cbc32792e908e222a446994470f461ea4822941f09ad511e81392e923d6246431186810e2250ac81554458356510e2f081caa8831974319871f0d2524fe319869281d7196c1db806503aa04ec01f87ef01d624fa822c075208950fe2379264a08f1a2c26b5045893a41148fc87a30cd6199c823543da5364a2426a53f7807e13f42bf88eb11d247ac93893f7079950ee31a9378a8730e541b454378bc20722a1ad21d116d50b698f852d285950ce0388098a86314bc5d5417f85da29740bf820ca85f187c3898680a85b22dc90e857ca857199c8fc542985aa1472a13c8931075229e45388a2a84b16dc28f54238766073aa10c56b14b9507e388902b205e4fd481653fb86ba4afa9fac73327714f4e2dc848aa08b12748fc86672089162e2c58f72903b040440e83c89fbf3f7c7ee8f270936019c0528471264b4fec08052f5a04e407c9e98f2e8b174bd42c580730812408c9929020a5e305840a852e980764bc22c5cf7325ea408c992858aa07b18b41e6458b8b164ff4810458b9ee64bd4974902327fe028409a93f51fb60284090902120262e44297899d076e018c81e93f127b622cc45d817902e621a410680f51e5e40943f780370076162c7de8513203d50768128531205d506e1a5831e8fe71fcc08054198092505e31b83e2a5eb4c5c97a503d8c9e196c81e52f5a0464ffc97a54158cbe1a5aa09ccc702f232d2a08c0730139503e32f938ea417482c80e47f390421fcaa06c03b0c9a4bc498a83f6a81716eca04c51f280f16ac24653d380764bc432693d290a3126c2978d1a8d17234c454468990a2165a2fac68b0bea1a22a02cf270a5e3cd2a01c0a50fdd500628d916aa7ff01d4202493d8f4a24f29fec07512b54da654284b3151546ee2ef81bca02f119405a4df79bee37e42da481f872246ea07fc49b00ce4f6c07f92070cc608641358105103e20848f588b507ea17d432b903b1e6e3cb623883ca81ff019c24d8f2d202e4da405280ff27f7207c41091eb116a4fe61e593f78bea0fd29fac49b20414f6e03393f1116a208407f93cb814a3cba9dec1251e5d4da67968471202d4d7e8eb92fea64b126c5c653118ad62e42980c64d07e94bfe3118684a5f34a2426c52e9a62e4ba297bd31126514ba68118071080a4ba481192f5a042105c81252f188e24992974c405171a408424d8f72a55b18f41f15295806e1fba919d1cb27713dd624d84991ee9218e08088630411482e81382272025470e3348218a28320b400644098cde10224adc6610811253e0369324928f46a49de49458cda4ab249fc06b25f124f632792e8926f1084978485f844a217a49ac04b27b524ae3299368922b111c9cc4913883e4bda3bdc79d0ef5244603b923290bb01dc42e490983ba482a483c7b9228123fe03e93ca91fb0ef498048fb80da4d7a47cc3b725e90cbe1ce832e905f1e7494a41d383a620ba3e3c5cb0f8d23de2dd91c283d3074c0f443c7876a0f1a1e4c3b5079108360ea820c87ef0edc1fb420983aa0822103c1d5040d0fce1db83f287f30edc1fc48a388524bfa443c8a3110d21464518850908b228c4224829914620a2448c9091121231e4848906912b242446347fd912a1ff240bc895102d21f647f887c88c323fc23047f991fe1fe2477c8ff11dd22e647f88b8918b24d446248bf926a22fa435c93510d5209649a882490ff251443f488f929e223a3fac94f0fe91cc64ad87309127256c449488392b6220a47ac92b127d08ee49e823a91a724f446947eb928e1faa398c9370e6117f648a85fc91e7244c2fe48db922217f22cbc8fd0b2d236647b8596918323e42cb489391e6165a448c8fb0b2d223e47a859689cb236c272487d91b21392230c8c108c10d26449834890df22441a447f5911e0d2214fc87d053d08ee437823a801b1fd400647f38fe600323f5c7eb00191fe63fc800c8ffb1ff4006530b8c764c2a9f9c6110da14fc632d806d09360fd29f7c66708054e2e033938aa69701c49b9532980da4ca2965c41f26950b9e1df82e6a54f076c965462b8f6e4a9a0f3c62b03cd4a6e036929aa49f0f04927525b8ba2496a930c22d24c1246e1de891a82a306740a8473f8f6e1cfa10cc1dd0431085e0ee821688d30f0423441f983b607e20fbc1db03ed07ce0ed81f283eb076c0fa421583ba08521f0c3bd07c10f9e1de83e68d571ee43554409877e1022156c1e1055913ce1e184f283e3076c0f841bd833606f21f1c3bd07c50f7e1de83dea40f01f490353a18cd64e82993c07d264d))) (q (ReplayFast.packedGroup 6 0xf8aa78c669042d53be1109054a9db083c086828aa9d7211446f54e98dbe1f32a73c76d0f9553962e880fd0369538e12f94e18c7e07daa6fc6ad0f8153762738558a9b71d0417054d988ba129aa6bc15305c5535603c802a99c31d243a58ce0a9a7255446385e4a9a31b2c06c8264a99f01fc90154cd8ad617b2a65c38722d21f2aa64c6650f21531e3358402a98b233425154c38b9e1174a5d54c18dda1f32a5fd1d1057d52f68df895ca9771f3446684a6a9730d7413041a9816e06a2a5bc5cf295552d63a487bea96747043df54b191ba140aa57c38b0521141e28385b4a95b1de43e554ab870252a63b787caa94f0a64446549fa93e11e2a52d1c10f95528e0878290a943198c10b549f918a2102473c8e712c5527633593de912b22544aa549b8c8607caa4cc95110061ecaa4bc953118a11eaa4ac2410d9d524e31d875b0c221b3a0f8c05103e152460b787650631523e03f84049163017c20f865b011e22c41fb548d94b2293407e8a46a91718e4a44c04703e94ff622293fca90f18d431b9108a90b0104a2791df261145fe03b917ea907196c104539580ee4e52a40c85b102a518ea31808e90df193c02f877f27760a641be827910f221baa3fc6350bc719742f15315897a132498a547d80f64f5a9acd359261140f6280903c820b01e4082547b8c9e1ebc92f53898c164e22a3cc04d03e951de31c9272a8eb225c1d25221a44207a298ac3cb25374c5494d545f8c8a517aa2bc05128ad2076318881ca8e7191402a8f36a8e308648cd821a911701f4445546f80a2190c16d81f6a8db2ebc2568bc6a8d7013c1f054698aa647e2a33c64500aa0f9a927c0af249d5196019808ea48300bc02d9240a8c7021404854618a9210ec204545f80aa0f922a1c5430a7e16d2410c82103d14d6e098935aa07f012c990876309ea0abc81f83cca8bb09c43bf48c18c462302986c6490e22126498640e18c620f2c935846b04920382a2dc0551f815006029940091830f341e584df08f62314460545982624b12a2bc63928ab0b440fb544f856a513aa29c07f2309514631883caa83f19540178123283d513e31781e89e5b18c4796544d8ca600bc0948499250d512e23186aaa8930a8418c48219042057aa23c077248d50c632a805f024e507e1389405811a4a3c10453f98cc2110434b53f78cde08629f8c65300c200bc24c812907ea4f3e458808aa76b04d405053838fd62064066538182660282986d30d07e94dfe32181f6a453010420981e924524b329b5c2a107220c629afc5ff24354d3e023809ea64b0dbc8db52f581b2123a979c073013d48ce02380731f81410631c81f4a0770104318903b056640fe45787ff03d140ee27e83cca07312b452c50358086026a7efc52f082e0fda4a4c65d12913f7602382629f83198c31c8f37843608640fb919b03e93cd632281f69e670d5c1324f318c8a07d2203c075080d0a0e005852f050622da793c04703e13c8e03a918490b3011c04c482d80de026a410c82d10b1207602083cd03d213d49e7477f8c9e08a4104449580be08a49db448f891e167424a477d8fa248ca2fbc6cb0e4d162e311934f25d1041614391c282074d7c974410187260c6207fc64d1232245c8f5927124ca12c41fa40eb855e05a2005c06b2769000e7b980eb00e6408c9b993bd01d61dfc03993730cc60864135858b08961114226840d204640d424d8067000603fc0058f35014a11c401d9324801701cc331821904d64dcc24d80ff00ce086c1748103280a3c9c1f988b5116e208496f8101001605f2081c0670936029401d81011fbe208429788b507e503fe0338fdd0efa4dfc1f94003a06a019c811849b01d61dfc03993730cc6086c174821904d6162c225844d081a4c9c903810500063cd482080a50cae4e0a001c06709363ccc0018f570356040c07f8821007622d498f8f368007019c24d881d1e623c8c79b85f700064fda40ec0670936029401d8101103a208427e88b5263e3f02799c0671e6640ec0529381263d0416075877f00e6198c10d830d264e40d4033902309364dcc10c839104d6162c225844d081a40e4082936b207e4bd479a410580e60774022814525e63d5c0cd82910ec60d3c1b2824305be00ac1e08104a6d7019c24d8f2f1f7a00ec27e881ca073019c81c8f3325eb4e2c0529380a06b1dfc2c5844520413f7681a852f1fb92076052847110391dfe811858b081a03ac039877f26d6112497a53cb807611c49e553dd8bd2223c48153cb89ae234446791eb24e24fe297ac06709364dcc97a536b8efe0fa407580730b16113c024936b024202629b5d0270efe0fa42c5844f00ce408c24d80eb00e6103432683f5116a2084812936b0cd24f7409a821904d64f2c08053dd81d601249edc07301314dae811849b00ce162c206864d07ea22d4469904909b22ec48fac56b17554126388902a92570a8416e49298cda086247ac2a90c551dfe8fa90208efb3f74799806327b9142e122861a820b146428589468207041400381028bf714c43bf45f78f5a1e9c82486350bc71c8c349451b8a360f9a001c5e300ce126c32b931f0a5a22cc45a88b723d6208449488f5020a04043bf877d000602ac2fd85f70e5e0e1c1e5888f098a257449587cca3eb03ac03991f4859f0b3c1d78340a52b296c2b38a62a08b475c34040eb81d6) (q (ReplayFast.packedGroup 6 0x37bc303835106be1034219841907ca358c71285130a220c746e082e51c7a390415c879d141d4fe6003819f033a184c01586070c2a0d441b181db04be1c2c36853618be60ecc0e546d39c5236442d985a11c42123421281030e161b4a309ce2907f238c46c880070b6616841de83bf0c0a184c710848d1c4a10942388a1f08a64d8438586cea6c34ba445488d308e2109404c81210266135c24d8db287f3001c2d9819d0b42067c1fc936100560ef424686130c661c94367538d80c208ac0475361800e076c1a8836304be1854915c63319831c943684ac983ba3814036865b03b637bc0ce819b0e0e49c4005931f07ee374c720852903320c2c1748e1d043e4ca255bc19d033e4d821fcc007268a2adc56483f90cc24e34712845124552ade5648d6307f238846c8800706c60d64714926f025211c42138ab70882389403093330cba198c9c68e391c0a0a346d9849904e23302999c6332666510471c533389324f2c3858692956f2b246b183f91c42001c71484271b2211c4094926f0c662adc09b9333271b0d8c1ac819f03361974331828d023d2b2600383f9159238b42268e210c663644714926f08e24fe4712840f17154d8e30486d69593388402380451b820d441b1825f1b2216842d7856309fa147c714926f08e2108c5938d13017e025c56449f99ba654d4702495b881a1104712944d1c510fe600386331b220d8c1a880550092014c12f8def1ac637044ad89f9088e0fe4999527d8e3e1a42915ce291ac6106c6c881291b6604dc93e43f99b82358c1b18359033e066c323865d0cc6198432f8e391c0a0a347128e4100be4b846e98c910a524b9c174932910ce22e41fc84a12b1132460ce819b032127e60248d63005a38b464889f90cc6198432f8e051c4a390429688b0992301246b18633081a0f4c21e8e291c4a4fc49c68e3893f318cc999495b8b5216bc11582211c3a381499d93270cc6086c7208dd305d2017442b8e2d0ab614c49b192df116e4b2c712843d12b5215e2238696800f0d8c1a8826513f238d46c8922b1c4201540248def1ac65204003822f044238c47028637088e079e3318696800f0d441b1826513f238d46c8922b1c42520402a8def049e01246b1802d03ce215c42d881b102a32447188e2908e604a421980cd000e0232648c05500a6111c6c88e351bde093c6e0835106c609942d985a106be1244714891b08e6144471e82e505723242a40c0491ac638b4a40840d083e10d4acd54818092358c71680551bde093c01685a90b5e5204117822b044238c470e8e0526764c9c720855b2b2a374aa40d48103cd48ae6c88e3513f216cc2d085af078a18a423a84932b1a093c6f780511b8248ac716851f09fa2e72915c0471ac600b4915840d085a1054acdd59b1c6148ae1e588af102e02fc045806100be01747128e052456374aac6c5a10b660f142498d911c6a0d441b182652b19566e8c28e24811301740444091881a0242accc40d086651f47395597ab2e39ac2188e6eab2f106c20f8e82ab2b14c45965593860e4b9aac8c5c72aa94aee95d808cab1f01749b1558d88ea2c9aac5c6630431562608f8db293f30d441b182650b66168471a8d912b1212446f7824f13f211cc714558986a20d8c1329585833a067cac25587a51e0232ac2c1f503b6181401549fb86f20e8a4fcc19d033e27e44fd802aab0719bc0409472ab03032c0d3456f8ade15c4561489b8d821b1c30d48858c7a18ec28e42f786ea0bdc1d18885113555fe3dc86a70b6955f60ef81dd051555ee0c18189005555e62e2888eaaef15742b084e70b1d55d627385830a3d55ce1218290aae30ef41e0848aaadf1714a5492490bd1559e11b80f32acd55b630585ff0ebd55ae22c84512ad319848fc5567870a1bb48c354a9870252a2ab2d5512ac7479c2f455618976170caafd5512abb479c2f5555b81e212ec0d992010bd920a6414890aaab31a341fd844eaaaf16ac2d2855aaaab06ccaa9d2010bd1554605f81a6aa6343e4784841522193bae20784271dd5410e1c39530a0373b2c821822920350a4e03d8560851f0a4c1ab828eaa9f137c449554daa0a1f02aa5d3ed051955263b6853a84a71d2c35b87bd12a2254c43f887304a50e861d09547a2ae1f2aaa2c87704e5550e3368216aa8308dc9685539870e54e2a99c5d3070e1de4a99553f80f2085213cc23701fa09e2a9ec6e12a770e1c2e987ccaa734584a7454db82a6536aa9bc73909e554d6183807d24051ec63d887beaa6705e43e79531a2ce06d2909c0e9242554be43d827883e718fc0f9487b909e21ea8e8d1d1057954b68b294aa84a70794129952b868e0af2a94c5710bc952a62e294a8aa4f08dc12a447b88ba11ea29dc4df0ace14eaa92c5d70fb1548e10792beaa431fe4479551f8d921b0c30d551d86f6539e2e594e6aa370dec3e554e98b9e53a2a8cc9572969545e3a887bea94b17341c3876d294a52d2a86c0d52a19545611e83990521544e2e8838729d154463318690aa1f1b843e6550d819e00aaa85c5a50921140e46e845b0a060f1424655098cf641d2a83c63d07c95416448895491bf209c3df48099012237aa81c5d3295554061d094ffa32a1f02a7ec52129f716ac24854f9912a11daa7bc45d08ed53d614c94bfa97e1efa425c37f0b9a05e43b881b505f6221442554f38c82) (ReplayFast.packedGroup 6 0x28c0fb81f505a2097470895a30336365aad1c0070b4216bc04a950726c21482ac6c6650e05384612e8e098b661684246800700de01d465b8e291b6636447108e25093656326dfc5af0b42147c2d4816f0ab238447058e091b7e14bc27e8bb4ab4301140b348218c5e0ae4410559f86c60d440cf80df01c60134130559d882a0fd2acdc121250d56660ce819f03ba02040155595861249da9b0c19b26c1564e2d985a1033e038c06e804f09155636238840f158e0254688486384e2195424e8862ab13103404555858ba606caa9ac41b2b3152068209284a8f71a2c1e5546380a25612749c61f04521a1270bc68123ae4ba2458ce791bca385c4588e92a8c338a424c8e24a89f05e43bc8de8a853496c9fbd16f07454f5671884211c494f3e62b8c3301fa2f629e1c49d093639e299ac08127ed4c660ce9318a613066c0e352859c0a08a47185267908a255c3e05261996e2922904c41b289945068a0815e9e5b128466348b18a5e22c265bc0071b223cb46d981251c512fee7028dd306b20d7c0cd8e1d062a0bb45fd80ef196d3cb603795351ac539967328f2d082610a47374e659cb2399420e8e609e5b39cc2088e8e9b2f0ecc0e34ac98832109472c4a1f8d424cd24f6c19d033e0ef4024802a93d3103c732491f8e3e4e9a489c6330e3e499a3ccc25f0da91e0601780351b2d1b4e0cd81c887f3194c943424b80c24a14965420b8e4219949d34199805e518a075c06107ed00263509290800f001c6c883f91c6200240758e1d0f5e082c6b1802f046210d4a31880f102a47ac42a891d03320ef41df8e211c4a193492f41998f5e06647108623261251ec92f86131c7a381432386491c8218ec39981dd278638e20ccc19d033e48bc0cc8def005618940ee86870c9e3812105c3f91c6200240758e1d0f5e36441b183510f02082c0ed81dd04be37bc70280390c4a08b432789ed0d0e27a448c8917019647ac56483cb1c4a10fc710420b87f238c400480eb1c3a1e041058563033a067c01583bd077e113c1de8e2107f238c400487811b2216cc2d08e29091a11c450f420b8092011c0228e211bde3704116903a840f088c6f740eb80120fe4718819d0336092c0c8818f05d20c1c1858e051c82081c3cc86d30ebe1e8c105861300be24646b191eb01d5081e2d785630b52155c1df8e410f46193c294819d033e066c3c0802b03b637bc31282230416247c02f806510d2358c6d9820704d604cc08a424b801206740cf824b1e5a0ef4489802b03ba3812796c563033a16842d7819f1c423cb46e0851f09fa26dc4d9802a9e5b06742d085af02ce50a40b2491387f238c4125819d033e0ef4917802b1bde088c4bd4781885e38a2125cdd300120fe47188d91000e092c70287810f3310d42148d63009238823c0c6d30c9e1d7c2b18d9106c60d442d085af0f0239043cc86850d0e1c2c3d48e3d0c761ccc4a0875b02c60b4c28f825f07b61b523ccc02d123224748f5881501d6518c6b147818f464f52369c223045237bc0238d628497092c712866f0ac616a42d7933b0ab647e2309c64b0f461a1a125c02d1ba6158c71885a90b5e0fa4326841d0a5e002c0358559116622ec8f5881701d6358c489808b08aa0f4c0608b9e81d701240228e2111463702004c3f91c6236440cd824b001203ac712864d0c26358c02480471c4237bc209822d044638747028e29279a4ba4ac98e41114a374c938806b0a6e0fda309c231084208a470e8e0526763904030802d033654d4ac98dd3279e23e2075c009049600b41fc8e311b22184c0758d628c2700241258e2d07f238c402384431bde088c9048e0481d706740cf822f046237bc70e922f27f238842168e2925d204a43c0400987f238c4125800901d6358c2198e2881d7012471084251c5100261258d910b66168400480491c4238a42468471161900261fc8e3104961d7c309802d1c5a36440038d6300121e6436980eb1c391e66a9a808c8ebf188c3128e2100aa37ba075c80f10aa47ac0168f2d1c8249843cc8e2101d601446e0903d1c7a1ccc169875e81d700b46f780eb00ad1e66016805500a637bc6e081e9055e0ae43cc8e3ca4c321548f5802d09ea0f3471080551bde52040f44f2d902a247440791eb005a192c34286870e161e7471e8f2d09ea14441e68e209e5b0d8c1a8930b0db227e60f5825e8da7203c42a91eb033238849748e28833301540298def24c23702004c19d0336018402f805d1c4a38146e994610a9206641898e211c520c1c72084711c3a192c0044613849600b41fc8e311b22001c0cd861d0c7a18fc31d8e211bde38f430986d31ac6015c2168f2d09ea0f3445788170ffe513c70e9535011a017c02e89f8aa6b04a471453f980c2017c02e8e251c0a4eb46e94f2d9c62358c2168def1e5a216c075c0eb03d13cb64568f2d1c513ede09081c68da738f46f78e2106a216841af85af008a370429282e50a020ae462046139bde388471e83510b420d7c2d7822f1ac601146e0852505ca140415c8b588497092c716431d833a067c30b8fb684970fe47188d91000e0d8c0ce8351033e38a4309802b03b60774303861504be37bc70280390c4a193c11186d327f20c743428919122e247442a8707102a49ac0f4824b2902541c93c843b1ac63894a26924110dd520628985111b820ae471e431d83b6)))) (q (q (ReplayFast.packedGroup 6 0x22c403d807f1ba60efc42d95991c0a017c07f808b1c6a244c71c8e1d10ce20544608cb71b2200bc04448c1a6ae23047104d85916201ec6d98359077e216cacc83630516381402f80ff0cc2022c71a8d891b22507c6c24d8991620d641df885b2b320d8c03d828b1c0a017c07f86611c6a022c3c0808f101a1c1c70e8d85a66e38e2458c3bf10b65664702805f01fe022c71a819d033e001c015878126ae076c7108def0c622304047880f23d62154a28926b08d622c242dc00f000e013c710885b1183109c714485b81fe38d46c2800f000e00b407f808b1c6a381471488c11c7250c442d8db29183003c003863311813616331934492db04c492343f989320fe2460c6a10e3e22b636780db0da1081e0ae8a4e81ff38d410380ff081a4d5479640ff81fe38c23afc1db009a00aa07fce29040e230407f800f009e1ffc026804b011637bc710875f1b82216c6d9805b011a203c8f58855079a05740f4485b8262066c92347ff8336048409392471b65074e0908127242d03fe10388c103a61ffc07f83bf2b32022c4b6808d00b6216a3ffce35033e048406e87ff23be22b242dc85b011925b671a880f23d622b242dc19d033e016402f802b1b6204c44b641d381fe0efcacc88c1040e022c0cf80e5255209240908d8503a6216c40a808d00be016c0988db09b0b38d40cf80e504ba37ba460c2070f0238d207fc207011638d40cf8e2500c2193407f8781011a203c40a91eb10aa24743ff88ad01ca013c025875f1c42370434283cd207a1c2c27a930b1c7922b623584871c52499471047ff811638d4124825d03a637ba3c0c19f0f0103fe0308e35033e048407f802d006a037c2438e2081ff04840458e35033e03fc06f80dd08d6121c714824904ba38849328def115e1ffc0e940ff8242193405b808b009e01343af8e211bde03fc071824903a6214c42d9271115a0fd41fb83cb08ba172425888c081ff013c710875f0c9a022c23583cb1c52229407f927125fe12f41fa48b1849203923c0c02d0f01217e71281dd00f222c40ce819f005a00d401583bd1c411e0601a80331c4237bc243825d01c9081e003820700f2381410387811c224f5471892410c9e32dc045885f1c4a22c6a30928690bf001c02c808b0c9e32dc03c80771bca22c442f93611ca11e066d38e350d42001c103807700f2384404592611b3a1e047398e131bc223ecac68e9e8f0338441039261000e01dc02c800f196e022c6c68867102a22e40468781005e00c46cc8d891b0a4c64326800b1b3536360458e11040e369c9308d9d1c6a1a84003807700f256346c68e0b1bb24b8c73f4d8d800e081c03b807900b232dc0458d8d005e0234406927111f3374c47c8e409b3b001c03c805904d636747398e0b250a1dfa6cec00700b232dc9898d9d1c2600bc32d9404a627001c02c92850efe3812942c00700b232dc433881524820232930d5351d0e10847354da78e4238d26c6cd9d1b1236346d3842111f549060178d90a3ef188c1e542078106022c1034f2d9c6210b47104e1d8caa08241388db29c230d64003807b06c60204145807f003a022c71a8e051b6638c46c88dd31c52193c01784332862490471c880f101a2054350866723d61c1c48e92e925c6388472088fd1c7a1884342870b0fa21c02707d1f70f8137a68f287c0840f04dc930408b9c6a37a410392851c1e28e400380811bd2081c9428e0f1472001c03c8e251b66022c24d8e289c1f38c41178dee840f081c6b1408b9bd237f49ea8e251c624fe4117864d1bde0fd451c88bb196e364440b802f011537f671882311c3937a66f4865f268937a69a283590cc616a432e87d9040e358c6f487251bdb0ecc3f24de99c0a089470e4a39809a28e26d6ce051bde08846b14d6180a64c626afcd611abe35e26b0cd611c2608846fe4d61845208bc6f64d5f9ac2088c6af49e993d23a1a51cc63f04ba07d2103c20700e24d2c00342079c2228e46f48045040e113498c80a1026a3822103c2071b5a02847078e1c9b5b081c22294411b5a36fe04a95a29b5b16a41b18359051a16bc2ac835f062a066c0e381c902364c4c559d3c31b5928e670885a90b5e365c51c844d013e028403a81351c122acc2b08bfb8cbe4db2559c44d262d28e66cb82070b5216bc70e8ab3089611142ac8bfb1c4a374c2d785a10a3e38b40cf819d00e60774015852f1472370427e8e2097f716a42d78559040e0d641af83151ba636fc1768e2d1c4a14bc5b74ab3840e365c70e8e0f2822027403780751c0a374c2d485af0ab2081c1af8359062a0d8c176828b1c5a38946d9852f17f62aca707c5a906b20d7c2d78135000e01cc03a83150ab238947168dd30a5e2dbc5c882ed082e383a708ce31040e37a470282271c3937a60398e109bbf04bc0034dd184e21284a098bea9b5b16a41b18359052a16bc2ac8ddf1b5a37446ec8de51bd214b41388f2c840f081c70880711ba538469b9800693d327a47394207840e365e0078043000d081e6cb8e112b4a01cc10394410c6601d4039806f033e38249e194150cbe025434992a90d960372ad2c0992b4704d40034e119b2e568c04f89ed03ba3842ad1c63d00de01cc03a8e11040e5104a0a93c38b5205bc2d7856106b20d8c1458e291b6638947028e391c824f0c1388537198d384622582079c62081c7024d978c7e) (q (ReplayFast.packedGroup 6 0x122a95bc0f10ba206ca953c58329b94a7e0f58262a53b0984945c2c106d14a1e2ef839b0fb14a1637e861aa4fb1e1430d526b818611ee258847a9e5b1af479652618482512a924c375104d49062e681b2a4530de40d952178df6512a8efd25725a2255c1a291bb91420e928a0c39306d143be0bc903d8b9a06c27efc5ab09153db635a87c09e6346748e395509e5b030c12a41018542040274fc36f03da08f41304e938de61bdc30d4e7f899e4c5273cc40f279503ae20980ea90bf106442f4e738c9e3a4a737c5c32ab5399620f938c8497107c1254e6188324c32318c6312451162e20c858a8207109408149e988325032453c429114d219e1c2950e90c71884433462f8c5e218a47cc8f913d13976030959c9cb3173cab342538666094a42bc63710ad39462e994ca892b10d424a4e3d88364fc271cc06b1fbd38c602f945c9c5b15d4988487d877621f2272c3bb09c90a7e0ec829e90db075c436423b83ae08ea230c3b908c136c62e98db09b3b0e046ce4e2580825142710c06d2905387631994869c2710ac9964e118cce51a2705c63903ed065e1df81969c1343bc3ce87a50f4643820fcc63f03f1146e320851a9c0b0efcacc4de580aa3cc26f0c44b2831102604084089bbf01549534dc1870e45b48b28dc09bb3544c92491489b83174c6d881b10eca05bc2ad4dbf898a17aa6dbd52b04a136ce4ab88a124b136c61c387ca9b4f20f48bc81a529b61efa6cec5cb2959366e2e9916d22ca06c417887ca9b3317142f44d978b8217a26c8c0a5006e45026c6c5c70bd6493448086db22da4ac407481b29b1317a46c2d2490f9532461468291015a5352564c36f29720b7a55ec6cb04c92ace2968f6c839b17840e649f18182069a4adc39b237507e6026825d03f124de23e84830b69247e31d800881d700d4311864d011e24dc407880d23d649c41e6856701d50bfe09892fa85fb0bfc1a182fc8eff017c3bf481da3d6215440e451b80a6146a48ac44b1e45244e039891491f73dcc7bb82211d691d7e0ce819f0ebd23062a387949163199c37f48678c961e743434863857207a242fc06d26191a568f591f683a7003c90d4115a5160822070c077023d02260448d6301c204540378dde822b074c71680e1022a568c03980750242074c2068e35063a4d547148059081a022c71a8417085e36dc6cc8e0b1ce6029448988631cf10c7618e8e6f1cd6108c72c431d863a398420b8e5c863b10442078e82822b038404595a3012a2c2a070c115081a365c0458e35149232dc954848701c104560e985a90b5e04540038cb700ea01c42ac831d1c6238946e98e2d0d2a14bc55e46959c5210642178e6e863b04540038e3512260d64039836300de0a2c03a831d1c0904566cb81d31c6a4d5408a8ab700ea01cc037807101c2399432e865f1565038671a88b101c1045671a8d9726aa045434a809a8fff18c43ff46959b2e38d445881d300ea399407041159b2e4aa471a819f01ba1b3408a869483a7217c0e98075088623020e9c85f10ce074c46048f9959239ac2098e5c83a7074c433808b06b201cc1b1806f0516066c7128e291b6610649e741d383a638c2460d36f000d219e42f84491b2e219c6df88c09163067c45848c19c6a067c70488b184ba0372433ce09081a04d407047ff80821ffa070cdef1c420104070485f8112358a0e9c08903a611346b147818cb601b4383929f0411074e71a863303a6544471a891303a638d431980890f01216e020863124d51e061b18359051a358c702831d000e010c55b8690863b389471c806f1b6612841388b4083a71c9471a4115833e037436580de81ff007c94e40899c6a03fc31980891c72197408a927c81c3022c71a819f01be0374235824904ba37bc31887fe811338d40e981151c52216c0448e2510ce0184045819f0ca65184a26928707ea3644090812711664d5406e8db323d62154710825d01c237ba0e9c02f0f02364208ace2910b60224712886701fe022c45884471c4200d408a865f11f22ada08ac0ff1162111c710803501123894433808b06c60d640cd81d3022a0c746d980791c0a196c42f8e39051a5184acd811a90bf247c71a47ff8796477c935431d806a38a471a80891c4a219c07f808b024e126c9438653123e38e208ac0ff1162074c46084471c4200d4714885b011238944338061011606740cf831d0ffe0234406870724e2253c70281dd005604546d9849b13e1045604580891c4a219c3ff81151c72194c42f4115833e066c143813102291ffe3ff8e2883a703fc45884471c4200d471480891c4a219c0458e410cae23e447d8e3928c2074c94348fb8116022471280611c6a219c4588e2901fe111c710803511f223ec720865711821a8438f895b250e126c38182871b65256e0cd8121024e36cc14392b691f7390432b819d0336381447d8dd3192214a41fb818f11760ba4434932891f3390447c81271b6601e403b8e0511f6374a47cce410cae01840469287101a126c9388db300ee23e2460c0ff1162111c7108e291c6a0224712886700c2022c65b8d9112b638e432e9332916338a471a80891c4a219c07f8083011638b422888b1196e3644017944d049638e4720871f0cba4e9a458ce3510b60224712886701fe18cc0458781090e4aa4090824b1c82197c9984867883638a2044cd85081a) (ReplayFast.packedGroup 6 0x569412855ad83fa0cb4ad64ed1845a4152767c8452c553ad675a8f7d04563dca761cecf1d8608b476846f18de2577ab12c5ad0b3e147a75bc1291d6d583e32e9624a9df12c4095c0f302554c6698c902729de3b7a98cd60f045208bc80941b98372061c0c09318ac5f1a3439354bb8b9e52eab16c06f00e60a2ab0fc35d058e09823e4c7c9170558461b782c12c21583e76282231d9958261b781eb2c11582e29380450036059ab02d60f16e157963318692ab77006410a52db8db654ea7bcc76d1ca13d967bc82f11ec91bceaf28b83075a1bca684c3870ba64b6ca9d46f3ac161bcc78f4d079a121db468348759bfa358a379c87503360dbc37981dd2c0a1f8c74f95bb054208448cd95b70f6e271430d55bb90ea1bccb028bcb16e22f245d683810ede173cadd895d0f9558160cd823d0f6a574c8cd9471274e01f44ad55f388263bfa379c6f31e3d4cce1c395f2948701bcb0f46f3876621d411e828b036e1bcc520c2a106291bce43a823d03364734b1686f32bda29045b8960f138a2f245e396052a1129063da823d06de27ccaec933303da1b3413046f38fc6290c52086f2ac5b08f41b787c50fc61c8413081db138a1bca43ad5e510ea2e0a986c0712619453e05b914e90eb0ecc43a562b92ae1f0ab08c25906d1579e0218098a54f1e5c3e992a69e3f04840e44875824221d40e44eab9d6a3c7c0948f7e9383359470f82311c6521d65a389c103f621d4331821900f201f4af34c6f9d6a3aac0928eda90eb270463782a103f621d418c866d043201e4af3c95b17962eb41c295e690eb04844e0961106de31bc150819b00fa0c4c0db81810432182c30685ff2c5621d41b492a303d6058c3ac82deac57359470f8e431b6a38cc07982310f4a31cab08c0732c3d31be0fd821725f654fca6d8663168e31bcb088eb52b5a08c47c1562180e2063a4e0cb47024258844e081c8ac53387c70382251ac927061508315033606040c5818706de0a84adb8317179227144e08bbf1b4e2574ae18bcb0f6a49f41b4887503da4a8c16f804b0c76098ab13d2730d26589632f87d8ac471eb43df5621968e2dc458a81fd2c1e412ab0fc36f0a4e4dcc04c81eb05ba0d7412f561d8cda01e410c4c6f986e31346448c6f06fa579ab0dc15305b9586632f8792aa3306944229518ac2f13cc2da56158b9a0e1c6ce817925b557d61c195f4ab870e14a735333a666471cae15613858a0da2b08c0f31759583e1968bc8abcf579c8c194c0a78f01bc9e3560d80e20652b05d5e517055826021825eabe708f414591cd01d21b6caf99584ac0f198c14656058f6a5764a3f94412c0707b4564560180e201bc0de55ff80e250cc0098194abfb0a4414586692bf701cc10d46f39d3e1bcc37b8e930f6e50c2afccf3f1dba048c7c055f7881a1a1a81fc041207d57d637093612be7459ca9d55e5873a5792aecc3992bb157c627f87bea37746ec4ab55ef872e466274fc6c91d3d57b61cb86f92ba64fe2af3c6ed2bcd57ae23987c0abd3003c10a55e781e609eaaf2c121039d578e0d287bf280b054ca0255e183121572a7ec5bb29f954ae3c687d88f9354ac5e4426d84da1f22aefc6c128955776332879aabb71bf492155d98dfa1beca1855d78d96098a438d52710e245caaead55b13e14cbe99789f085f70a5c17d55d387321bf414695d18cda4a1aa6dc39b0bbe53c4a6d9286ab9f4d0c24754c18b9e5302ae6cc87189a52dc63755cb86f24adaae4c3fd0ab952466d894910361571e2cd85ab092557160f0944cab8732147b68c64ab6b0decada5213aa76484cac255c188ea42faadfc7c12b7b471c0d355bba2f220f40d387c1016e56e63569324aa171664a8555b78f7209041b453618ba64d82adac94b12ae56ce6cd9188a2e722641d2487586de0da416e81eb2545201e2e69172868f04ac403887485f302dc91b426d868e09b417c55b1870606caad7c19d05464662a2ed5a7034949ae089945c912b495c44a926aab5b3df4a9f904aab574d2c0de55a981de0e0c9204887910e255aad3d1c70f7d56964398840ab4707ac955559d8e821efa996c6c92659566e6d38848ab3301f410c554586ee496411b9545112d56363ac82e0aacf2f241958b70aab746b41d252d18b764b42a9ad16f074954be1e7848eaa570cd458a526b8d7a49aa5f6c37706f22fb2a88c6a104c1543e1b7835d058a097aa6dc21d121201e44ad537b8bfe4deaa6ac1fd2095532e0258166a95b08d41b4548787a24bfaa41c35d069e0d8c2855469977e05e457c546186ba0d3c16f545d822200aaa28c2a50e7d280e16f82e100a207d2500ca011406186a64fc6b7193d5136151802aa8630dbc8cc91b9054a186aa0fc5bb079e3f7c28e541983fa3ddaa09d25b070654baa08d2672aa150368b681b2a80b1d04172527d8f1649f29fcc28d274e0a429f8c453274a115a9eac24305294f3e02784588a1746e42858368a7970de41ba8bfca083013482053c3809a4b129d3c07904354e368d683a6a7170a941b4536181de06ca9abc6030bfe1e5a99bc3692372090430d529d86de4a72999c9f118c94cc60568264a65b07b41315319a3524a8a98ac91724e24e2a989c04f07cd4c4601081948e731ce430d530d80de256a97fc459089e01d48fc52fb80e608528d1c23d06de02248d1825e85f705bc17d52d1879e))) (q (ReplayFast.packedGroup 6 0x49d604392748e7346a439c85b4ae270784013801d03220c7ab88c73b055912c62e780f30961460e8c18276ae1f19f40438232ae1b0ba410656dbadb659b29b0c38526c1526e2ee9302868b0e441a24caf990a079465741f1a93607cc96c8ddf03e25a32675c74919d55c2e2938045003605aa3dec6b70f79465e35b9196ae1306dc2ad5707adc61cccb5854ef89da16d293acedd1dbe107476c4d398cd649d2685c37f070e342a3dec74b0f7912c637684b08a8b182c2a24c9f9a721ad464f4d399a7232ba997d32f256d208e41194eeae0b18fc36751d9a3b25afa33ac6dd0cea1c6ab81c02100360462b80c4e90f2d5bfe2dd85b508fe1492b7ec6ad04c5529e1be94a68e6f1cdc3ad56fb8e7a13bc156427b87160db413d56f985520c5ab34c37b2cd15bde278873e85ef0a6417b56f5adda1f3217bc32305ed5bce3db82ab06d15bc68b6916524255bbeb5f91c72a2d5bb64ae896523135a9c8c444b188ba12c425351d982ba4762b75c94b1076069415887beada35b4444b56e986f60cc41d156e7912e4594a7356e5a2da4594ac2953b01d25b92126c24d11195b9636d8294adc71ccc3c9552b872a54aab70c95d1b610afe0ae874d057d5b7e330861aadbb1b8c253563b801e0462ad2c3932c75549ea9395a52b011bce1ae86f2adb713ac27482acadb305540ac87fcad9b18fcb6656d7841e0a2a186c30d05155b5611e91b704c25b4e0268e0aada345b4ac256cf845e41d2b66c04703ed0d168b6916529220d74909427b847a47144ae8849242509de13d834504ed5b2e8d791c129cd5b2631a86930c161d6ab63c63904c55b164228957235d5b0e8df8848aa5b54b48d756c18cc64e9ab5fc15d03495af644c96bb86ea0e8a8e2c83d22f24712909c38724255ae60228164ad6f27c48e38f6ca1df0dfc87756b58e96569ab59c7492b4d5ac62ff875aad5f252c8d751c5834e47143e056ada97a540ab55c38129d15aa641e81a4907f015479a42bb907e21fc15d56a7907a45e40d296a5856e1efab51c6350eb547668ec82be9d9f004c00d80989ab33b3c0d34d55809a4dfa6a9c04d00960b72683cd531a0e342a6a9cd531ab21dc46aa4d538ede1de46a955dfabbe225a7a4cf491dda048c7c556a186f653a2942c6fb25095a7e8b2951aad3b19a437f569ba48e01ec0378452ad33003c0b340e781ce5732b4bc2e100a20b7ab4ac70f20f15a4e02594789b370e046cd883aad23174c1c381b0ab0b0e1cac2568f87b6058c8fe568d8b76124c2d58524ad1701242475689ab9a011c16e5687881a3892b42cbc9176e15cc5c95683a2ca540ab40c60b0d25559eab38b82acff4a1c185895aa7ab183433293d5005559f6b35963eacf7252c3df4d398d7a34e2b3cc3fb08ad535e3a094d6acef18e431a82e2834304840d081ceaceb0dec2e796738746455ca5541a187660682b38c6db01d20a3ab37c58309ce59b61e791fcaa47061ca91566b8c761b420f7c1ef05c559a68c587cc8de71f44379566783be07741465665841e548c03b828eacc7176c3ec5661a0ee40741278f38a2d354ec1c385d322d158f6148828d00f2491ab1cc22f1da9573616e964d03e94a368e481f493e718fc36841a1824206840e742038f724a320d0cf1f03365734150820307160dac4f981a10fc61ed43e883690de70a0418b41a19e3e066cae682a12c7a080c1c5836b0de658e417082df00a2048405f81a106ca364c962829093e73c7c0cd95cd054258f4101838b06d61bcc4f996610e4658e409080bf034227047558d92acc357341b582a10de659843a082df140658fc31c8726acc3569cb1e565784fe4afaae6d5cd2c7a3cc45e355cdac7a1f74101838b0de60484b1c96572b99597e27385830b760f3c28e55cd817e3ce4b0295ccacbb18cc349965b8c121b4296dd16525b60dfc8b691652b0a0bcc074888d046a0a42b2bd6592cad3d7e0c3818100553226b2a807d051527ce1b5820307161f741508121039258e417082df00a2076cad38f5f0db60a8464489f3190e596c6d3816112ba49ac3e3963b18f93d7e4f9965b02c249ac1479573041e00aa179c3810ba636c417981b09e9b3d347a887ab1ebd3d363d0879d1e99573664495cd2c565542b2dcc790e92321aa96c94b0b9e54b29c5c7b727155966025804d05c55956b2a8290acaf4b1406e8019048655ccb2ac28b2ca719a410d522d8b7648b2755d5e70086006406e4c6f98de3aac09181271e795946986809a84070484a118202ac9f13bc2da4a2f945a28bc0155479ac9a51e416e54918ba60e1c8b691652921593616e864305c1592e1c98316a2830a848a05633846e58ca42fc61f10bd58fe16f863f140552b64b187ce834352b40d055dfa2ca36c2a90c18b148109461bd83a48407048412881ce8403080c1009520908301dc0c741a185be0b840f18153034109465a3836b2c7e58f405f82372aa22104439825103c60b7c150964a84db0df48b2888304da22320d0d5df0341592eb1e80bf046e554441d884110e609440f182df052e22341be8b70ac9301bc04c5647809e4b12b22c5dd0379590e2378e24ac8316ec245563fac7258f63798b2e8e3b19e438e563b8bba062c0de56398e82569ab1bc66b0f2558d60b7878d289158ce3719412ac6319b43c9562b9086258a3f8c7f1011d569ead39550abbf) (q (ReplayFast.packedGroup 6 0x361ac0bc475079560562888758a78310b49e058138a8e1e6a70dc7b50be61f8a6f5c7791cae386c1768deaac331edc3da9618b023604473184251d09145628a8758b02310a42178e5eb01f1524a47580d8f461ebc72b539380de4e4a726c7a50f463932c05ce3b30131c4471558078e22389cc02c6671c75600e3328708b0031ee43db81db077a191430d57ff8c4e13ec23783c6a8f711bc314947b09b545c60399170affb21144f857fb8c8245f2bfcc4c50d6a383abfbc64f0d0d501e2dd94070a4904563278114a95b174c1c2925b0dda213ca56430d86ba0c32be7c37b2f9d5fd6370924cafe70de42e39254ac6703f4b1957f18d6e383aaecc7b52bb15cae2e3972aafdf171c70757ed86da4712bf5c899113e355641e9179118e24e60b687be8bf30cacb5d457b85a63552141c2830a5e17e42bd8753127223aabf4c46309215f9e06c80a0afcb0ba43839328a533196c94c4e2184d63882bf1d07b09f641b2bf0d55b0349551e1bd85cb2a8e0942b9cc329162d33c62e297392a3532be6578cf0afbf16dc28e459d8b56167428e57dd8baa5372bedc22b20515f6609a848e9b0b17146c257d78b761472b4cc01b2d315f5606c8262afa7479c2f3517d8b6e16048be57d1aeca1792b68d6d1074d5f3e6cc8d891206242c8bc88a12f9b1efc3d083a2af971adcbe4d4ff07491c6638c97c792662412be2c39d2e795f0e3308402af830e1ca7357bf8b8215ac2f457bd80f2562a0dac38703695eee1c28d88af2f5e5c216842120fd5ee645083a681d701840754e658066399290bc245242d53061c294c08c5f00f431756f785565bda708c07f1c215ede1b180890d5a0d4413257b58066408a437c22910dd36361c38d8c9923599c64843d787ae2b140154cb3870232cab79c19d2de5580e31a9602a497171492585e899770dec1bb837519755dc61df81dd2ee13bde77b84251e214e762ba939caf670b7ca0082dcae6b3e04b9a9052af6300840b357af86960c621cfc39f034d5eb676d822120a15dfe31b977e982f17142e385c1182d5eae8408edb082a422abd4c5132c815e9e2e285c714ed471e8e39256af4b20f40d380b706de09941ae8da6a2c7369c0d3835d22c55e8e15287550e7d2a7654e8a68ab6303bcad857a1920617aabcfc019001e037282ed05d0bd55e76337861aaf372f442ba8b98a627121c9895799a40e155a123c2470d555e5e8428415211d5e568518edd046241cabbdd0f31dee5dec78857939dbe3b5c2098ed8af2316ac2ce8520ae735ce44b14d859b0a17aabc7c5c52a355e361aa834b05bd5e2e02f893caf1317141bd9254af0f05240b3427d83fa09f2bbec1db2ef9568e1b782612b460992bc2c453077a0f4430d4eefa6323bbcbc1ce331aca5e061148e06aebb0dec926572980f25ca2a5cc35d05424fe2978c01305460584ae64acf81be07aca5c8d52959b5d7452a4ac589d64bc2315c2a50c552abe5568acd155e2b3a556cac3158a55bc55650f7885a43da8a0c19b22815dfe02783e4a1e743cc87f841522255df60ef8260aef7104c78050f3884210b48795779a0e63b741159024aeef18fc36b5775a8be123a567cacf097e2b12bb9c16f0ab920de356808882f720dc0bd57718cde226ab94d53f1252512268bc4cd098e344c2b88d1695072a0cb948a80aedf3b6c1129050955f12fcab78aaeaedb131c2668b8aaed718d431c82de959b2b3456157698c6e0f92bb3c37b23755d968f287beac3f0dbcb0f576387661f9a6c4c5c51b115d8617787a518a15d7e812905304423b72566c4bf15995d762ba8a62aeb7035c01552f185464bc2bacc63f29114d8e2ff9362aeaf0de41d25755a40e0a3a54eca9721de2a72ba9c75705bd18ae3aa862aaea3058c04c54219bca147c16d851c8a1f508453145078a1e141aba7c36f05c15d3617182e106de07d299bc36f266d570627687830ab54356ae090d4ae9720f40d35745a21644842108f06aaa70e543ec53138c7a4c4aa1cc35506960b92945c3950f0a5be2900c07522e3011c04e505da40206c2818c5c72aa606c280cc37922e14056ba2856b0ae22ed2777c2cb25153b263da82a128713b1e5838b1906562c22761cec91dde3b1c111822f1d853bbe7648231044e3b0a763cec704524052764cec91dde087c1158ec29ddf41741108eee9d9340c480c82251d912a0e26684bf15055d26585857516315d1e3208758ae8b2f0c2b28bbaae871924342574186ba0d3c172573fae7e412c82a82311d995cfeb9f8edf044e3b52b9fc229044a41d2b9ec5e1039d5cee03b8079148151368dc944d06d15ce646385eaae6f46541d3456f8ade2b642ba8abaae6b09c485357338c1617fc3ac573195fa15c457a51bba3761efa413c827296942968528f3f049e4092b97c57116215cb62e383792e5717ac90081b2ae53131c62a5727966615ac59655558b8e0de4aaa57259c5a2f0c2b48b96ae470b84399958dac9a5632b90c8c70bd95c7e531832b14a14c4600c9310a42745948b6823d0722484a38ec4c10e395c76aad9580a3170dec8c594e698370dec1bc8c1a8d73032c35c9526a5b337940f992d9091d5bf641e9179034e1f0405b96fca3b31d348ec571b90ce47047b654bf8e9652faa34d46916e15c6631991d2ae2f190c3ad4ceb8e9633aab1dc0112c755c56008800f022d) (ReplayFast.packedGroup 6 0x2af422c8e7503f21ed43119265114a22bc8f58707102e246426b8c6b197e515469a870b2e8532fe31184d7052a0f1c0fc8cbf1c2a193c02f97f727760ba43b79813216d32fe26b8295078e07e40ed979d0c863a8c43190b7300e378a55ece7503f2315426bc29530460f1c0ed8e331c6e08a431f9828878f0f1c26b98231c4d135e14a8cbf1c66359403a84d71a6a368426b8abd198634d474881db0f6e1ee41df8ea10cce186c3218ea309f634547158e7508e2076c3db87b9077e199c30d86431a6e3a8a69ac3bf0f721edc0ed863f300a186a55ec3bf0f721edc0ed8e671cd218fc333861a89af388c0fc86491c561c443118cc309ae1a0448c91eb25d201d46d08a391b25135e1df8e750f6e076c55e8d350f521e8c7518ea928aa135c335951e9a6b0efc3dc85b106ce169c2cf81db1d223a5c31f879d1a723a6268ac59f0b5a5894a37851c998701d40238cc2997f32fc6b28e331c46011c68a81db1a6a5e743218e3f03b634d4bce86430b5a167c28e8e2b08de39d469b84fb1c5d34de71787a91a6d34d67158047077e07e43dc87b703b638ec333861b0c86381c03a864f1c7e34d46618e2e9a6b5ffc3d491eb123250ba68ac0751987110c04f4cbf9aca38ac73a81f91986190c38786db0d5a167c2d68e230e4e38fc2378d15088632fc7174cc3808e38ac38786db0d5a39d41ad87b503b65e740fa8e230e4e47342378d3b19861bb46984cbf8a3a13ec69a4be99c8e0d6c1b0865f0cc63a0472d8e0c953339cc7034295878e389a04ec0470db607e41b285a706b645c4416809d1c1a36e414a807104e232fc54c81bd01e22fa26f1d81f1bc5135e3dc9776878f38ac3dc87b509ae4d3c1e34dd1825e579a1e3c4d71c460f1c23784711ba21c8471183c708de38da6e8ce7528aa3a6c93688b8878f38cc73a83c728aa135c1f481f906ca0d4c3da88b924da02dc1328dd1008e4a326e8ce3708a61c4c68a48b98f720d941ad87b50dfe1c14334828a878f38cc26b8e170e16388c0fc864d0c4649b46da9323116622e48f5891d23ee0f1c340803f0e923742936c1051b26381c93682292e0a359270bc4d71c4649b4bb18e16a50719a43844e178e1639e40fc87b71c6e38cc6da86292542385c08288a51c0e49c411482272532359470f852901464ee494157638e42135a70bc64d0c46385a73cc0670936049473c570580de5d8a26bce3b1cea388c24c84d7302e39d471b94558f725c1226bce751c46515438598251c4628e426b8d1188e2364a26bce23093239d4719862307d207e4688845330560f2c8f584d6b05728e401d8d9289af126432981f9116623441fa84d700b2048442c58259cea388c39394558c7212643dc94550d9e38dcc0bc46f0e1e34c2a2ac63903f21ee43db81db0e16515423787251c6d5d8e0978858a8ab34c46888a2b0d1a186a9a7c65d0e461bfa991c06709364c02936d26d1c4536967518a391b4949b69368e2aa54300ecc0b526da4da11bc23892819b2628e471b4da1a6e63682936ce7516193a2670382271c3d2af63218abc9cdb1edc3da866d06121e4a72fc79d1c7d396e18b822524d9014602894549ba3370ca378e3e9ae708949504abd8f6e51bcb12875883f310346e88abd244e07e46b5cd6b0836105472f4d6b9ae6103c6b541f99ba2103455e922703f235bc72d84271cd92af62068abd28be39d62d8859f1ce92af62d8859f157a39d62468a3909152af655e8e751ba207e49918d76957b39d420683530b3e1ed41b085ad0d322af4b698e892502148417085f32ec54a066e881f90a2235de71392811ae6105c6bb52818836107c7424e899cea103434c8abd147216c42cf848a957b16c42cf8abd1bca123255ec36506a62af273ad2811ba207e46bd8e7508363a22940c1f91ba239c69408d73084239b26e8c1f91c4e3744715840f1c45374673881f9081a3794c00922701420d94037807300e20d4ca688e27269e37542d3835b06ca0a2c3da8705037a0d842d68e331b6a381c71d865f063e15846e8534f883238aa738c40d269d398e73198251ce2103c7425825884610447364e639cb6397c20b8e6283f310340fc98251ac907e60fc9826b0535e747035827b04638cac12c075269d608e0ed86392dbd604e3db87b50cd6604ac0fc05d2781606e5c586bd164950fe01a943eaf3b1ee43db83bf2f39601e2a5879aac6f602c2fa53b78e2238ea3cdc7b70f6a19b4189879aa6731edc3da866d0f21248e3db87b5124538c63db87b52c6d377e6b9842f1aed248e33585470f21146e311842d26710b46c0082d10c4238fa168ce2b0866601c34241f9886638aa002c0053002017c3db8e2703f2607c71f41f98c42218c72186651c7639847154005b002193c02f93bb05d2245c93880051c76199c3328e271c864c049718dd5303636d424d8e2a800b1dfc1358e311b6a38ac388891d102a24644918645077a017c32781d50f7216c41b385a70b3e076c1688ddf04924edc0468005005e00c46c98dc303f238dc30f869d1cc21afc4878e2708d634e428d8e430e5638fa9dbc1210252364c0fc80ad1c6e187c7308e2700f60462168c2d1276e370ac10c80d24e24a642948794b03f0b4cb8b581d87664ad2c0dd271253214a4983523ba4764e52821cdb10ba6410a97bd2f725315b7e3dc87b7077e5b7ac0cc02f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x38ba049c29528ce191400292790abe027433998011bca0d941ad8093276e0a3433885f7022e389c7038e3b1c5e089c24c8e1f1a7e028c0288e3f09fe370a08bc7b5191a31c461c86ed1d2a47b464587a91d49024e14a8645000a49e471782950c8a00142af98010cca02740fc811706ce370c0288092822f0a5432280050abe6004332809d107e0abc0fc82d1022d0d9e14a8645000a157c04e81f909fe38fc168c0a30127389c70f8e070126390a08bce3f0c421ea47138e071c8601b4395931f254a1d4a04ec005052a02742258e32813b0a5491380051bca0d941a980a129a21a647194005800a24f40028e2703b60a54322979d1c0e0a54c008667276e20fc6b281db0c8a5e7433983c7197e169c1de859f0f7216c41b38d3907f20b4c002809d0c8e07e402f8117011a205448e82d087f33594002829530020fe43378e2687f300141fc893db04e389a1fcc0051c4e0a54c008645077a07e43dc85b106ce169c2cf81db1a72199c9db8e1f1c0e017c49e8e42800b0fa414a9801107e19141de87b90f6e167c2d680050cc64a4466183f908ae517c67d89c105a6135a67dc2951bca489c2fb81f919fa4edc62f43f9998632fc03082953002001433687b9077a1edc32292910cc602740fc8c6b138233f41fc8ea11d4e394c51c87a51b4658dc01792ba87f333f49db8cbf052a07e424c8cfb07f231c4a37851130324c4c3934cfd813a3a6c74e8a392412367a67dc061013a482473086211b49330e1f487b9052a0ef43db8645000a4a44c008663013a20fc6f281f906a61ed41b08d7d1af635fc9db849919861b2c913946708ae161c28885130fce0ecc1704cc398e234744e0845718d717ccc0e40059aca32fc03080050e16027414a9801107e07e43da8e371c0e28e4a2a8d9308d600bc6358e33276e0f1c046880d0e0e38843824c6b9c0e1c2c3da865d1c761264a1e84018bc21f8a002c09d052a60040028d651c6e38cc51c865d1b2638f471d4005800a359433983e9052a6004338809d107e07e43da8061078e10046358cbf011a00bc9404cbf813a04a49404c6b901a5f94c104401813a385470c8a392412363a002cd651c0e0a5441f8673078e0184c00866507d202740fc81171c6e390c51c893d1b26387c09495870009045e33982950c8a07e40188117147242dc6e4893d00a2393a08bc2950c8a07e4017981900a231aa04ec1171aca0a546f286ad06ca0d4c1328cfb1c4e0a546f286ad06ca0d4c1329705013a126c6da409d852a600404e86650cd23794356836506a6099467d805503f25c1409a943306b6169c3da83610b5a06f42b0831f10c611241ad8361063e38bc7038e431baa14b417a8cfc813b0a546f286ad06ca0d4c1328cc30b4e0d6c2008727013a5c141488cbf199604d45698db501de56ac608409d852a3794356836506a6099467d809d1cf533ee14a8de5087e480406c9226813b1ab414a8de506ca0d4c132809d087e389a04ec2951bca489c06c92010139330e14a8de50d5a0d941a98265022e359422597e71bc132fe24d84991b75218e68d8d2119f65854602457b8ab21e52049c2270125045e356811710c615ea635cd9f1b1e36a4bc58d9490c70a54c00886330462af6333872690c70a54c0081f90b4e1ed42d688630cba197c3468557157a347c68d8d210eda390a55ece3b153312647134863852a37941b2835304ca02dc0419801107e07e43da84570e4e19a437b83c718ae30cc63181a72c5653022bdc11701061ab414a980110c6609c54c8abd08ae15ea55ec5a70b5a197432f85571c7638bc7138e43093214b46a14a998e1e38cc32e8e3a90c7045c04186ad052a600441f864503b619cc389857b08ae5e74333867306ca0d6c3da83c7051a32346388c390dda38ea2bdc2950c8a07e42d8859f0b5a489ca2f8c5f092227042bd885f80a24e7a26bc0510a410f1e041836506ce0d6c77789c0822f17cc14a83c7022e4e9414a883f06a60d84a3385110a26607417044018e261c3c74e43c78be6163408bc6ad052a60046f28055077a16c42d3859f03b60f1c24880d901a6045ca2f97a90a2245f4200885f0cca135a42fc295078e37942d8859f0d5a1244069811728be10041a98511107e0d84bd482e122fa0364041980106ca0d9c1ad88630cbe39b442f4863852a01541de85a703b6135e54c957688030a54c00883f08021524562922e822f0a546f283c70b62167c356849101a60364c00883f0c8a01541de87b70b4e16b40ed844708760f3c3ac84d710c62af433680790ac255ec08b4abd81060d941b3835306b60d8414681190036059c170885f9c66389c7038e3b1dde217a431c6650ac255eca2344d7852a0f1c2c2843b088e37942d8859f0d5a124406980d9300201541de85a70b5a076c26b88630cca158454cd57b0391218e2d3835b0ce2152c0de81c889af0a54c008645077a1ee41b287b70b4e0d6c2d692910cda0a442b0807d245e061410a43c7a44e160ca334295852a608c71981db052a2a64bce86430c3a4e1426b9823078e020c7158e7503f21c4c711846f287e47ac48c8e3f10c627041848e430c961e74340486398aa218c22c89231c852a667118e2b09ae07e41e38295304638cc389943f23d6246454c44d79c6e135c7158a391a22388a26bce23052a608c71983c7006a020c14a98231c56) (q (ReplayFast.packedGroup 6 0x4bac28e848b1c5e38ac71b8e231c7e11bc21184fb1a254116635904486cf381c7158e371c760d9c7115091800a381c6f882211ac941168228e2720bb1a643918d1b8b5a169c2ab8e2f022e38ac71d84170932346a822c5a70b5a5864806830b18d61562806c7b70f6a197c3c84515800a1edc1a983610c6a1454b514fe98976451a7d4c4e70b0214727cbc017072208f4150919b2b5e067cbdb8d5300565cecb6b4f5b871e598a79bc35d069e0b7279ac0551bca4c9479a4f2b802e0344bad4efd96122c641988b049ddf005c31f80089dc3005c3af80069da3004c9724eaf8e665be2754c01725164a12753d4c122ce496a752c32106893a8e19a83a69d431db4a8d4e9d9b3249444cd4e9b821e0e5c8ff4e97893a492a74ac39729450c0e31183029cd30e247344e91867248d273dc5c510cd39d62688e73870a5fd2736c38b239928be2e28a2e9cd30ce4a244e67a0ee5f6c7704e618766409c76f822b20e938869058e21043e3b4272dd1af0ad6534a729c24f2135393e2e29564860309fc1804dfb870a1bb407994ba9beb00146fd8df509f63802400c8010f813936bd690229c43412c11190749c33043cad245158a2a0b7270bc381249938560fb82609c1b4584a9d4de38262001a6e4c5c30bcd36ee0df87e89b7317843f447198e3217b26d4d74b120536961c3924a9b4700141b2835304c1368608781ce9b3f108477a4d578732355a6cad2510745363e25685ea9aff16ec2924d7b800a3cda6b5c74d234d1416b5f94eb0a0935a611b80fd2825355e37c82909a7f46544fd4d3b86f634ea67dc36b19f534eeb7396e89a735f8c8394d358a6e4032688d1ad034933ee150833905c1330e150833907120c52646c385249528de48191792a2d28be26385ea945712f47d449c58baa155a4d7d1c1296926a6646908c8c1b17542ac4605a12240841278f3a897f0e2c93f43c19eb614dc79543bfae4225521ded0f3083e10d421590f4863b176c2da40258822107477c401f8b8e0dfc82e40178782005c2f983bf077a007c18e8d56803f0efc1de8e62802f0ef41df8017003e0f04012842320fd00961df908a803f0f041de84170822420200bc3c1077e007c0128427081e3b64212840f002d12ae1748792802f0efc00b908e804b007c01289c4805310b4af94025877a17b4481883d22f2330c69f401f877a42041df83bd20fe0f0420c841b081a0ef400f8ef9135204cc7cb849b135d007e1e08cfb083610343068605077a1a444a48725002e35ac6b48efd0932007c05b81a7107a240c51b840d097e17a42df91a9145616ec2c7401f877a3bec2478eaf08e628aa00bc605081a18343488725003e0ef49b7848f002e28ac25f8a36802f00a400f8017004a12ac2598a2e99f70ef48414a358846104477f49d5a4ce06924dbd1c72b0126a600f8017013526860eb81d90fe91c56a7c87c0878724cc38a43c1935227142f983c10be20f0c7428e8313410f0e1e189d519f626da4e6c0f12b0926862f791a8878726844e68587078527364e289a98782273451a89a9077a240c41e9179034e1f0405b86ad091d28d64ea8a351206330e41e9179034e11d43e04a35878227324eec0c1293d27561e083bd2101273669c85ea92fb1f740e746178e925f421e0c9a1078234dc30b89cd13aa240c30b85f312f927562c289c4939b34d41e0c3c122f21f041de883d1a76069a1e0c9030782185c2b189c51a7217a24bec6170ac6271451a85e887830f044d4461799860f0430b8d111351185e1df83bd089e273466186170c0a0f0c3ac83c10e4a1f6c3f089d512fa26da4cdc37b074525f61de8749221226a44be89dd133611cc1bd8335073d330e66189c4939b330c4e289cd078316e41e049cd939a26a425789ae9aaf17bc2f891a899870ef469c8cc3120620f48bc8d371a7f069c3e08d3b816e1ab424789a89a73170c4d74a358b86170451a4d37907a45e4694d5eb034d330e69489b7198626a469ac4ad135d34a62f4857113a93446238846f2b7d0f0e1de83c30b6e344428f8d278e8234560a9945c9a230ef41e197de87830f041de9571091a1ab467ec0b72b7d33ee27d84fd28b9330e1e083bd078616ec28e9641091a1d0435680b71ab10d9e24c8366997f010c9e74c8da15614dc7f44303a5d21094822430186060c02645c6a10d4a0a4261cc05b024e10cc0464a998c4a1a12545d2150722562a49ec031044a35cc947935c8ea75e5cbc9467f8e4e098c64d455f8a3e53cc29043cda44e03646f243c7a13208b48384367881e4a6cb2142d185a2321c6ab867d1a510b461688c850cf23172168c67b0cfe349a14ac041079907e602a80051c0a560a002c0051c5502760d08a8a812734a469785c52fa1001614a883f06a60d840028093013a4bf42898c6b05c1027604e829530020d9c0fc866d1d120d9c04e8b191c3e1ebc71741f986ce027414a980103f2169c2d682d1078e0fe46408c6109af0fec2ab43f99c9a603474c43c785a20a5404e83673002169c2d68e2f301a3a24337855717850d9e0498005052a19142cf85ad0146135a168c529022e001414a843f27fd024e14a864501261ee41de87b7252238ec14a8645000a157c54c809d052a1914002855f24f2519cc0080930cda1ee41de87b72522169c2d68557276e379433985f71a86045e7138e430a5a) (ReplayFast.packedGroup 6 0x97c0508133037e0a4436d87210d0e326464e8da517c90a5698290f4822f01241f0400b801614540328e1f000a08b46f840eb92520c6410a400b8af64c14005404180664d4a005c57b1c5e002c2d685b1000a169c2cf8df70082019428a80eb022e0a543b285571a490a562bd800b0b5a00142d387b70f6a25147014041800a14a4296852f1c061e6c6e7400b80ca010408b800506a60d84005940105ba30fc00b80650af6045c3db87b903ba010400586410c3650042d685a70cda155c7178295056614b462d43f9a2ca5302159ce470566371a14ac62f1cad002e002836106a6019416f85150c4a15ec0758e2f0082045c14a8683056e19349668053122e49c400583f90ec6375a1fcc2b50ec6379a14ac00506c20d4c03282df0a2a15ec075811719c9010671781170af614540328775022a388c0208e1e81d71edc2d387b50b5a25141fc40418f5e08b4a428041052a03ac71342958c4a35bc6c18631259a0abc48c91eb052a13d436c4041845a18943db85a70f6a16b440e80411232184c4a28e808083521473e80410f6e47ac42a82951c4a216c0f484f508d6092415787610c76606c73b481d845a40ec3d786250c9a4b3448c891724e2002c4288dc3103a3772428c625259a246442a885b049247ac712846b122e49c42c5932310a2362c6c3881d828a011440e4851a5da36bc81f8daa8eeb4c142bd41178a2a15ec717841d022d15ee28a857b1a361dd23bfd40105ba4b023bac0650a2a1dae7448b0a8af7019428a8e890af601c404f804930222c2a2bdc0650a2a0d6c1b083151d12169c3da85ad0af60fe42ad876b191e314464087791d3210bc746457b8b4e1ed42d68e310af51dae3da8c6306b60d8418a8c470b4e16b42ad8deb18b51a0e73e82b51c8d145671980650f6e1a0c28a96a3000a387c6f8876b1aca38ac1158c3f084e106c71193431c4d145600b80050f721edc1a9836105be5dac28a87752dbe186c32f8d7720ba2fa46b747758c1e1a5a3b5c0051c3e37c415a8e3e856f00143b58df31c020adc6de476b9b960ad415c8dc48d0f00146f88d93049e38da341ce3306ca0d6c34186870cc65664050813305221c8c45c46878d0e1c0639186988d0f1a0c03286870e020d841ad8317201a06140c593a10cbe01c41b28353000a4ed412f87b90b62167c3da828d27ce1dac3038cc10922378473189df144a281c7538a208ed7005c1b285b1016a1ee43db802b0c36012431a86331bea0d9e1b38e268e0301c42d385ad2c321c0495a94530aae064c0ca81bf0026026a380d2ef25ce07040504687a76a00142d883530b3e0d842d685f31c3614542c7872505be12446f08525008a1d8a341c065276a16c42d3835b0b3e0d842d68683262e17cc70d85150b1e1c942488de10a4a1a1c18a96191e461582343c073272d1a0e03285a706b60d842d686832c32403418a93050ab11a0e032835b06c20c6434186858cc657ea341d3810b5a169c2ad8065000a1a0c0018e1f043e381a341c35b0b4e06f42d6855b06ca0d6c1458353000a4ed412f93fd0f7216c42cf87b52136398c31b8de119821242317c0051c060acc6e644ab80c2107ca164117a60a389a08ac0051be10196002862f00ca18946f8406580ca21448228117095618bcbc081151c0e017c17480050d061a1448c8917123a2154938881507661a1ca328e028d0f00143da8e310f2a14a494c8df900664882342c64f30161a12341c62f10a212ac0329781022a381c3da868312325fdc3b78c628d071c04343862f10a2381c32781d510aa1a0c487470190a212ac31780652f0227ba343c851095618bc0329781022a1ed43b587751a5d1a0e4289045022e12ac31780652f02045470387b518c6193c002876f0d0e245c48e8707102a1dfc37382391d1637fc01981e9187221ba08ad04510a2045c71d80650c5e12ac002811510a2381a08ac05f1be219249dd8707122e602454c40659aca18bc255904510a2045c34180051c0e38ac6f88e3b1b6a4edc312822304e2019408a4683826601bc0028e071c5637c432793b704462a6404d89190092010c8f58e2325d2364a317d0451c6512ae8228e33208a12ac3178e2b085e38ba317ce2b221210944918e231c8618bc72f44ab90a24114255462f8f6e1904c0a44ab822e00147038e2b1be244243278223276e10cc21784250c4a1a0c6b28e2f1c46246448b892325fa21543838e431c7e18bc9718dc31baa15249d941179c6638ac08b842f0e01045e71980051be2381c11187b71bbe12ac7138e8525ee14a49dc8c6b022d3a167198ddf0f6e1ed417489591c861e8c380cc6b1c5d12ae0028df11c0e088c32787b906ca1edc1ad87b528fa199c1458db50e0201943858c6b153238bc48b87a30e0e390c25593ba9bbf38cc0028df11c0e088c6304d1b9bbe10cc21a8e8490a3411468d8e3318d619a48798e2b1c5e10bc2d385ad1b6a42ac4458e271baa15644284d1ba08a451c0028e331c5637c471d90ab1c4e126462b822f1aca4f346358d1aa157020420485a70b5a4eb499d90aaa28f4c14884ce3321eb38ac20c8e26a1e71ee43da8669050e1c22855cc6b0ab51e6600283650b620d4c2cf848d0f3137d673185ad0b3e147400285b10b4e37dc8118df51eea346284dcbd918c630cc7538c56a08b411433085b10b3e16b46359343268a))) (q (ReplayFast.packedGroup 6 0x2b6c55f84b515a10ef61c5836b047a097c1de81eb1b864664491919b2caa04248dc93250e3215bcad7886f14691c660f5863f07163f0473686a10cba21422b7c38b06d608f412f81eb1b8646641de89232336595408488591b860e2c1b591b9047a097c0f595af23360ef4b2a886f2332248c08482c7264a18fc1418719274e4e143368bd908ae2b3cbca88630fc21b2c1f180250a462afc2b78d1721b234bc6058d1f2de224047f44abf83422afa431c45701d221742ae8863248a2b0e56f8ac324ea2b8256fd27514e92b0eac2884f12c654ec93a8ade90c7218c9228ac31a5e302c08e8d2c97b31f7c0e44acfa48a323c13d8be091f3436458c47199b860e2c1b591b9047a097c0f595af23360ef4b2a886f264a18fc736973f10b6372a1dec36b047a097c0f5838b1b864c9431f938b237256bcb1682db11f232643508eef10b621bc08688510cba5cfc51a83bd08ae371c38c802517b128d62f981c891f34ac403c8e6c8e330e2c11e82db2c5a4c941b5825f0c7e489c22b87250bc757949398e6c877b0e2c11e962d06d6097c0f58dc3264a18fc8dc95af0d8a214410984bf1cda21bc42d865d05ff5cfc6e54283847a370c1b5838b0506543cbdb83688507370c1c595af047a012c3cd83bd22ba07b42f1838b047a0ef48ae836b1b860b141b4875f05060b6e03d808105150a0e11e83bd22ba0dac1c58dc3058a0da43af85a105fe16cc245931b01b258b416d81ed00960abc22b83e50da61f7c14195971ae235d42178d78850713d41c5823d2c5a02240cd8c632e7e5e546fe807d1b0235746b38d6d0f5a0a0a17fc38b047a0ef48ae836b1b860b141b4875f2c5a0b6c2d485a10b5e067c0cd977d1f2e07b402595af0f362b3c17f81c50516059c334938500fa28d428e87190b06158434b87d111f221d4631cc6317b11c669c2858d0e32114a51ad3851ac2489c22b87198e465792141c62705050ef60258dc3071656bc11e879b06d61ab4350808927160ef4243863d05fe36aa1decdc30d5a02248cd825d071608f46e685ff0d9a18cc17f828b0e3257ec9c284551b9e2c2c012c3bd2ef628d40128ef28e3308f41c58dcd0d9a0bfc14586330bfe370c35680892336012cad7879b0e42097436d85f30ac657ec9c284531b9e1d4c62f8c5518ba131438c4dcf9cc2373c11696389b9f3b14118901c98c709ec6314dcd8716370c3568089047a0dac9c591b9009656bc3cd825d0d42214442d85a70cba12fc710886f1b970e2c5718dc7a6662c6a6e2c515144219742274dc386c20dac0028dbd85be349c16e4db58e8251726d7c2912cce21ba6d5c5a70515369600c800f01bd364e0bc83270ee20dfc8c64d91a7ee06c26c5c5b7079e22042c385ab0a3d361e060839e9b070fac2b6911a9aef0ddcb8e4d6f8b9212dc254c3eb0951359631a91ec905320a40964d2589de060c2ad4d1b8f121e0c28a4d11a4a217a2672c5c72b61326611e828b236e3bbc12f4c919a22266a635c1532d51316eb4f883a988f20f48bc81a523421efa282c15d0a09124ea2f8492987f0c1c97d425b84b2096c1b44c3d8cbe1cec28a4c3b8bae1c1261cc41909a64a249804017815a012c00b4c319bca5d642474be985c63794b464a99a71a5542512c07b0809288635086670a29281e4ae8963107a213c4f7c1b313bf06946c881a6929f17549f447818cca229438392710f0218444a740af8d4602bc2344017802e45fa1ebc01707ad251600b93369247005cae2491f802e513248cc0171ebd226e00b928490df005c935485b802e5762428c0172861142e00b850a903b005ca414801802e49f23cdc01719211d7e00b875e8013005c004477f802e247a3bac0172a3d1dae00b8e928d07005cabd462f802e226a30dc0172a19184e00b92a28b4f005c9484515802e186a015c017005505ee90d860908d1010602e813b02f60102289c41925f24c8a1adc35b1f5e126c88b435b893212747cd40eb80ea4f92032c5132461002e1b087b506b6019400580eb0c5e1a0c30985a70a2a4e047384683a7420c54460462f81d6381c03280eb0a2a0d841ad83171c86387c74497608c27169c075800b0a2a01941b2835b0516184c3178e070ce61edc6da82711c764ee42a391088c5f019428a80eb1d12002c2b1800506a61ed41b08c3d187618bc3bf82df18621d2c341462f80ca14540758e890f6a30f42d3800b0ac618bc3d586838cfe17cc61b467f8b8a18c6bb285e88c5f39142128e4a8c270d6c7448361062e381c70f97611c85169e032851501d61daa159c5c510010a56025945881d7169c28a867300ca184c15980eb052a1ed44e081b72135169e28a867300ca184c15980eb2b3219a40059807052a2704982862e81d7145433980650c26270414a82b30b4e0d6c3da836101d601e40de909a8c2701cc14a82b300ca1454005835b06c203ac2bd86128c5f001470f8df11c76390c7138db50c4a1e9498a92cc8c2701cc10c92ef278a010c1b28353000a097c33985b10b3e12349b186870cfe4edc9594295852a14522bdc7b90f6a4a0a159c515260a0acc738801700ca14540058673000a0acc4e081dd0ac61ee43db83530f6a0d846308c630be631742e2956f0bd2311c481821122f2186c8d78c3f2ea6163a159c51500160a540398e1b0ac600141b2835306b61ed42f9936f256a) (q (ReplayFast.packedGroup 6 0xc564e8832106560c544c84a05940a255c21087be940b22844fd897693ff5cdc8ce48ad941622b4a2e49e78e82226463582e292e70dec4b9497586f607840ed88df280a32424b9c8df29ae3242428c97513a21864307879103ba25cc1908851063525ce4ec837b0c32183c3c881dd03c2076c8c588df19221d043a58153141a0b941a5836f2e2627fc54c81c112e525d60f081db142628fc50c8a45147a0dd42fc88df112e22643a0874b22da20f450890ef034a279c0a982e506de2814aa881c112e9284e1bd89eb1336225c8b28a1729ce284ca5b8a3293d72744195833513d528f650c832b1489285e51e8d9d142d320e44b916d22ca302a640c32318ff49243df4c77913217e2631c7490ace1ec2627c3311a7e46ba625d1e52f7d307e2b5903097af066c5eb4c0bab0a59c4a9d4c098b8617a25ffc5710bd12f8e0d28be182a645f25eec7711fe12f661389050951307740ef839715112f5e3da839b237122b645689b295c33ef4792824f1f912b7e25d8dc895bb152c2c64adb8e464a1a568d5df13352b3e391828e95871adc2658e0e86a70eb41a94a0f8dda03f4a99435386a610841a986070c32283c3ad8e3e86a7283c1a983b315810d9e30786070d2e1a4c30a81dd03b637c4848936d088a1c8c6608366958307840ed8dbc957f07740ed8e331be2088c7034a3b8f9a1c3c2f54a0f941e0ec40ef801d03c20da40038015004604d406e4a0f83be07841d8836903b607746d6897a941728ec5058749141d2ad6816905b04423b92544c10f05152a0e80e8ed50442412a539c33313a128ee3a5875114750ad67e78fd9056a3efa48fc1df03c20db4bbe883706d122b60ae898a90a3077400e802703c20644b2581948f370c8c1d3475fadfa5af230bc899133516fe1bc837b13cd16a60e08968862b183c0ee861903c20c5418d83950f2110864e8874b13150ef625794d8866f1be43ec42ff8cc24ea216dc283158212e455c4283899a132c2598ad2815f134425d8ca2813b06740cf802b1bc655f2049cdc307160dac1ce823d2b5e0a0c049819b0b5e0d7c2d497b71aa60b74170879b03b61d7c7cb947f2c5a0b6c95c88751c8202740e280d902620a2c03e8561015e0bfca348dd285ff2c342568b0e815f3a1c7248e6b1ae2376c2108336813b024cbdb8dc3071656bc11e836b06be354c3cd828305c20b74a3f875f2c5a0b6c0ed8f972572390443a964d03360bfc05787dd0fbe226c04e8755077a2a245ee8c7f190231dc2e384d10ae2185a1dec5c1077a29f46278c51189613442b58616877b1dc45478be118e631ec1bf85651cdd02be1af819b06d602bc5f18c531906566c87742ff8b5216bc2ab85f30da502be95c819b015e2f5c3b78be0815f1b6c2d485af1a1254ec0b789630ac2213c057944f14fa273462440af9512273463640939b860e2cad7823d06d646e49c583bd016e0bfc049915d03da01343cd885b0ed602bc06c80d3123e178c2df88510b8a36a42f5485190c617ac2e397a71fd230522dfc38b047a21bc145807d037a16fc38cc8630bd5178e2f184d1097229622f1ca6109762eba057cdc307160dac8dc823d012645740f6938b077a56bc026879b0ed60bfc057825d8bc20974a368ba284bb12e42628b9a815f08f46e1919b077a0e2c049915d009a02bc1b591b903da4e2cad7879b0ed6216c36d82ff04ba2bec13d8bce84bb097457f8ba7079b171cbfc425da49a36341c08aea815f0e2c0df83cc81270bfc2f083bd0716370c11e836b271646e414195af04ba0b8c3a0863b0ade04c42f18e6d0f36036cb04804f0eb21c643ee87250eea58f40578dcf0cde19b40dd84530a0e2a0cba48025225a024a38cc38b06d60a0c1de825d05c608f49c5863b1b86466417f85e10ade178cad7879b01b61b3c30494b88bc704c412e82e30c7646e4ad786a10e4222b443781c88adf0a44004828a85ff29cc11e885122ba07b42f1823d10a245740f683bd1b860e2cad7804d0f36216c53982ff0fc60ef411e915d009a0e2c6e1919b06d607142f983cd01a6247cb1682db08ad0f369558da52ca90bfe11e885122ba07b41de8dc3071656bc026879b10b60dac539919b05fe489c1e680d3123e58b416d856f1b86466c1c5823d06d64e2c1de95af22ba01343cd92af038617cc0f6885b016e1c649228ae1191e353460f8d2f01e22b0a38cc1c304f65fb40d3895d108a255c3df8afb0e3246f4b55882f17fd15be0d08adb156a2b7456896ab2fda257217fc23d10a245740f683bd1b860e2cad7804d0f36216c1b58a7323364e2c17f8acf0516595455f8073010206fc2b74acf826251f4416856e957f0e2c1b5823d2716370c8cd83bd10a245740f695af009a1e6c42d82ff0516595403980810ea634ac13d8c088adf068456d809d0ade2afc33e953085ff08f41c581c5038617c417f828b2caa169c8a18da485ff028414382fe90a30ef41c5823d06d64e2c6e191b9050656bc12e82e30c762b3c06c80d301b6121c362891f0f362144b1682db0012216c32e8453097e3884437809d18c617cc0124acf85060ef412e82e30c7629cc1c58dc323321b3c30486a1297129ce1de80b7071608f41b5938b1b8646e4ad78e9f0ed64ac43cd813101b65964ad187410d5a356251ac4b91c1d218ebf689028e3329cc6028bdb010e19f476f456f8342) (ReplayFast.packedGroup 6 0x276c3ef899906f25f32675c5630b0a161c4de89d3136a173446cc3b507760ee43a494b111b1332e424925a99071774a6e4ae186d64a5a55fcabf01e603bc6084abf999603c45f740eb8cd603aa544c75501c929ce28a81bc865f0cbc77e4a3b860e0c24aab4a2f945e289e8f389f094430df40fe827294370ee41dd888e93fb16eca2e87bf02a625548a7940893df0cac1938b5093db2d841918b8693a333ac67987511a9d26ce10f9050934b52f4a54499786f65f3c1d187a70f5a52ccbc7498b870a12ec376924c93031b2c8ee497b8766024a1a3c0c3046e0d1c79649678a6214b47f9491f85425d3a48cc89f118e225c8b2837b0b8a28ecbe448fd821e0a3a1e1c3c312a5226e35a97c890df3fcc7fc852d1fe920065a9815d171d17ee395879f0bf518ee31d86a301c9005600a8c82802f005400b477b802a28823bac0151a351dae00a8dc48e7300547cb4683802a3caa317c0151d510f5e00a83d68c370054bc24619802a1ce230ac0151231183e00a89ee8c0f005444d4515802a21ba1d5c01510010d9e00a877486a700543b542d3802a27b2161c0150d05077e00a862e83bb005430d41db802a23f2072c0150a2900ae00a802a804f096c0fa402380d24caa00ec05505a5005601380e50756073c07283ab0c1e077c0ed801512ce4d14391834122ba009c0e58d81026604c4011861510ae123c00e89fd136e289a011c1dd12f6076c07280150c1e4d140ef83ab068245741b3898b004e072c8a082cf12ce1c8c6c08133156a04c40cd83930586181c34b8981136e2b844d284ff2a5e26ca00ec0e5002a259c39183ab004e072c1a0860f268a076c0ef915d1316360409881330fce177ca958a890c0e1a5c190801d2ad6123c2b180230c320e9c2e18d10802b0054013c0e50756009a00ac0e5002a0eac3f44015802a03944bd83ab0682076c0ee9319003a4dcc4c081df03b646aa00ac97b03b6077498c80e5075604cc0e5897b03b6077498c801d01ca2afc1d5834126e61c2c00a809f081a262c17481df228256941678003123e1f9c6c087c50fa21c841a9824f1e821dec7a3498b81ca0eac19f435392f607740ed90ad2052088c82b40e583ba25ec0ed8e210c1e181c349872503be2744072833514e6262c1a9899681cb005400e897b1aba026409081dd03b6388430786070d2e1114225840d0d261c8c392901d20ee41c483c906d01ca12646974353a2ba0d4a1d5c97b0c1e0d4c1b683ab2efa4d1455f491f92f607740ed902d20b6088c85843ab8756247a500d2d10b5659b24fbc6ed1ad11b5e84c90230446414230ac97b03ba076cbaf40e592f607740ed9021209e087c83740238c2a181c00a80230dae039450089f714363d0a6e3c5d523f1370e2ba85c30966534c8d74dbd870a461a6d5d01b1b5641ac1108f169b5708bc1118ed294371af450d4da98d6e28b26d2c4b92fdd365625c80fd2e5936364639148945b12e48bd4a1d8196549a504c6b52a0128064fb80cb1435186630a860f0c0e186450e8a01145a35dc5044d818fce59fc19f4027804e265a6bdc74b237535b626897f09ad70dbc7644d67a9665f026b0c4e70b02156a6aec1dd03b62a0a6acd3852f31190e03980470c8635ea69fc13b00c61faa3f9c063014a1fca697c46f2c861c3c8234d2d8c8a0142692c7db0d250b4e169937e9a2f00d421593589983004c007819490bf04ec178817c8147028c42f4ca386f25f2a641c19d0c365eda636c37b0b8a5bd2635c5c30b8231b261ec26317c720fc24743c7878e408a2d3c3910f6e1ed48ff87b9047a0a2c2d38da30d9247225f0c7bf0f3e5e3a5ebce531e791bce1ca86f28a2712ec289425b800a096a560c5c51d412a660ae8d6a948b066caf74029884a00a2186c355061928fe002945a83c3078461e4a3d8e3e5c62519c0452865253e2c0894e94331774692433787320cda50bc3891d2128562db8fa89427012c3b14a1188324c8a40ec635258506d62e981b486af0d5c40e4a0d800a48ca505c1dd2f392816362926093eb4a9c3c9420183aa08024f7c66d27a906e61b181b890e30ddc43849eb86aa52e24f3c0052c212766c009472939318ccb01481d86ca2072154c2a90e7d26ee25d84d118e12646275851e92ef36542f4497581b2575a4b9c39906d125a664189fa84db1dbc13649678c1e181c349491f923e0d4a2dfc5c324a916a62e2955c825712ec095451381e64532210c2d5067507461c8831e804f07442d48421004e07740f081db0a2625cc56085bf06960c5c3c689d88b7f076c4b985bf13ea28644ff87db142916fe1ba96bb13ce237a289c9eb03ba07840ed8ac10696290418b878d0b7e144a428c3932a41009e0e88607002a009c30c8850884307443038015004e186442884210b5307443038015004e186442881d10642259c4bb89d106f227ec41388df113226cc3a085a892cf0c840e08969153226041b7897517ae27622dfc37506f616fc0c58a18915b1d045f048518eb605948be88ac8b5320f45f14513874a279c8dd442186de2b020e8c85103a22f5c4e884210662262c1b789810fb6272479885a8884321440e88bd70a2610841b7898103822a644b44513ae6e1efa18ac49b0a250746013801d032207444e88967137625dc1bc85cd062a28144fd88271b220abc44b889902e605dc8b6883d13dd)))) (q (q (ReplayFast.packedGroup 6 0x238c0d24df39be62d143ee8bc314ba2f04b5b8b9f09a22eac2e1914901e61b8c7078ddf1202240c3568bb523de20f425381a71c0f116c17c4e038e821ab4700d68d246e37fe1e7858d2f2137f667e97249be729745a28df3178937366e687be9bf3471448149b5867226d26fbc17f2b2137d65a295f5178137ce4c58baa9be31bb425694c29baf174437180fd24b648441de486786f64564433414b8296375a6f5c3410635379e1bd91592981377ea5a91e517fd37761bb92549bb7052c25f830d1baf01f40ca4dcb895a1bb4bae4dc589725fc26cdc06301ea26f641e91791379288e1c184b9143703f4b9549db912e24044a583a32c4617a24e9d25723ca363a4e5c3792a6a496a4dec3b5034a069c7b6813b006e4e0a179c38722da4594179888c936b0dac15089ad9b4e1d324d3d4ab22ae17e24cfc23d0722466c999938b1b4608441b34919923209424ccc1ab039122461c3839f1b36069a41ac3b50e96018c8d7945d12aa04ec0ac884302fa069ca0188348e9b21244ae8db12d221a263b2816f1cd1165e1e9956a877316ec34183db28110ed64ed89d3137a276c2b1899f112226d43a683b513a6165c4d685c3077217ac48588a10d1226621dcc3b5135a170c25689b50772269a4dac3b5136a276a456c66b1b890eee3ba89e087730ed41dd83b927ba158c4564979907624044a581a72bd617aa456c3bb0772224c456883b1296054c0d387bf0f8202dc4b8c7410d5a53f2448c9cb12f1165e4e58979076a26b42e18a1b1206363c1da83b9077626b42e1889112aa1f0435689db1446165c42281a7016e22b40a985630f7e1d04bc88a1b120648dc7f4897093b70ed41dd83b927ba0ed42e189ac93970ed44ed89ca9b931e3473449db94460ee41dd83b50b8e22444aa8dc92b3a276a6e4c3b50b8e054c45649db87720eec1da85c711222554a6f83b50b8e0ee41dd8597108a069c05b85632f2222444aa92370f820ed42e383b90776165c42281a71436240c2f58473134d267e4cf89da944726d41da49bd94460ed24cfc3b507760ee42e293dd0ac637244229579120626d44e997bf0aea26f44cf84e7034a054cb3689ad1b1e269a6e4c3b507760ee42e2859692e306fc4b84dc5a3f2102c6c0c07b12b5358619c8092915b0eec1dc88ac9a9f0e543c287d89a5313b4a2849dda50e139c2ef895b13ba156a68dc78d066d34461bb95d484f31b8c1c1827899d70de44134c4b8b9659a2514c5dd058606f22cec3cf0b3a1232511c56b137927964ad8c8300f602c428a8118936b26d42b889d293c708dc6de49e18bb6139c1cd82c3250e06f4a4d89dd8ac2160ca3e49c386ea25da1dac3b51385272e1dd83b90b8e4f724c9c10b020e00aa4b5cc4b235d238e0a98cfa8e2b54ec24e9584876b1c541da899891b3118c07248ada84e069238acd81038634444bc46898bf2264a261d60f0d210ede8bc883d034a22b43df43b58d12267c4e983bb077226b447184c313ba0ed44e587db13b6173c6e987ad112659ea1dac9d30e2a238c26189dd09ce16dc1da89a70ac617640cd89ad0d120edc4ed800b0b6a119423188d907b60f6416187752935236646c851c91c71c540e089ad0be6425c25b896a8e2b25e438a89ac918717546b048bd86f251d2261c57313690ede25a83b68983013c8b544798a6236c223bc00b0b690ede2e783b7077233aa21cc403080a17fc00783e2876b13044e587db0982272c26189db0d12267c471894b107634a44f088e3118622f41ce83b5077211dc23c86ad016e10e40e349e18ba6371221cc3bb077222444478963109225e4ac280e9076a0edca9d86db0e4e04dc33980830871238e1dd83b911c60eec1dc89e50b9e224a4eec9bd0ada274a4c6c66b05cd261e1f083df001e4d7a471c5d31125130e0e0896b13ba1a24261899e8993012403a809a898313240d5846b098113264bc84c9038225aa260c68911c61a2426086b514521c561bc83bb07721744448889f074913061dd83b92a9a17445118a29076a0ee4260871491c70ed41dc89e113c6130447146899b9207043444983a35e0cc4b9b474d83161e34a4d45058e9a1412344c6890b0e158c4da8d4f13a51a264b58dd71b9625ac68d868912f2274c4ed819b0f6a26d4a5a87492dde255cad3898d1306228492c85f9130d375e68d8cfd13b6269c3ed84c9139533f61e789fd0e82507c2ce86ad19fa497268dcd1b0b9e26b26eac32b104d346e68d8dca9ba70dec64888ad11bd37363a087c10d5a507a6e5c9990386372634489789b8b173c4f244c9876a0ee426488e293bb0ed41dc89dd13e135768a180e4930f261c8cd899299d75a8436f94c491b31d044fe468999d623643448d5d13a51a2634489991b031f7c4ed4689870e174c4cc83bb077207144b589ad0d124ada688c7e1038a34426aec3bb0772224c44b894b2c4627ea675c5d11359238e35a871491b3238c4de89d311b2353c67589b49a9f0ed41dd874924f652d2675c5d519d6139c6a789db0fb6272c1dd83b9135a1744448954d12aa1ad43df89a70e82597a6a7c9991b8234be44b825091b317544e98ceb0fbe1f844ed89cb0ba623644da84e71b8220ec0e2896b2bea55444c3827b1305346e1dd83b90b2e22841284d11935a272c08e896a91c7274c2e683bb076e0ee444788911132238c4aa85390eda) (q (ReplayFast.packedGroup 6 0x139c8e091b90135474633596e2a38f08fc05a51c18092011428f51b980e201d4a6e51ad93162bca8d5c35d04820c648d4c78701c90aa627682a8843b08742ac51a795ce03c45a051a58bc6425a8d0d5a50391467e2ed87e285531e1c1544d419a8233a206fc5bd01be4aa49d5404da3ba01341305053a04a414c11190a2a157467c07790aaa33f30540798bf2a32b18040fb518d8042004cb818a28a1535dbc8384e539ca642a28c3c7b71e8e368a8c1cbb92dde2d7a8bfd4530aad45c67a3906aa2cf08f41b694e323b9458e5818b1b13162c3a49cc84922da20f48bc8901127145860db81c8a2bb1c148accb03162e4af45875157871608f41b691dd21ea322c367514f83920eb4b224147833a051a8a3c0db01a6446e0e483ad1451445e0e481b72935442607780f315e511ee581847b15c543d6132863f04bd43ce7218f46a1e3171457f45ad8b5a5bec1b450ab81e2333a609c0f301de304a3e1d1d10f853bd621a84291de935564ae8d5512c5426e227804908ad41ae1b791a49fbf166c7ef5065831a0614754505d9aa23aa282dc2410de1415e19a8976a08f19ac32f8456a08b0584b36503b8fa240ea791c7571e453006273855700fe4c0a5ffc37b06ea30022c8c59117fd40fe3a491baa07728143ba4ff38b86117425684a4955312e45544fd9a96a15c41df4d27acbe349cb374d41adde350268dc5db1a3535461ed80db091d33de67b96bf1aa13f1e3c68ff29ca73f1c28090829a3b151c7ec428389760a0c2688d1c809b01349554aab954e2aaa61ec903121622847294ad981b630f2555caab15b140e60ce964e9d533aa4565c0d30055081e1038a5a958f2b1c25c84ad15952b1e56984c5158d406e83282ed21a10f9e22b84510c6e0f9a4b9c7b5047a25ca806d71f14a53fce2ae8fd9a50e51f44ad4fcf969615c45a149ed9f9e27b45b24fcf93da3f027e4c18d030a00aa7e0cb7506622d3a7dfc5c31761343e2e18dde99bb04147af429384ca098c11f81ed03d603941618613145213b41494cdb99b633743a88d0e99b71d2c3a48cda8d871b0c36487751f531c849434f97855a182c10d423b86f62404ad9890a815309bc054823a9e8740e452b4aab8ea22aaa4f7cf4314b527b64f789ec9ebf0a8418f4f478d9a1b140724ea99d5200aa7a1c57114c503fe3c7878701fd3d06705883f08a93cf6ac6972309da1582624d56f189134c626884bb098e34c26cfc0052c2500a6a9880291b3e43c2659c37b070a32ca796cb7706462d8a690c4cd09763482795c377104d29ce1cb8a7282f705ec2da4f25aafe2812791c3d92fad3bce0c481b705863aa630990169d43139c2ee8c830ac2158c3b28d889d3f4c14a3e91cc9d3317843f3473f89da1cfa749c4bb1d153a465e8857117793a365d8857117513a2e2638b9a9d1353c4aa18f5a9d0b170c37185e52f8e46ca4d2ca6b14da269453a4e818c260da273ec5c3095a54a273bc3fd0ab139c612f82630c665252737c74b0ea22eea192c327064a2c62735c6ed23065302731d015177d074610881d09cc30f3c2c384509beb2f0c1988b5a8bfb37d42fe414b82960a2a411c82313e1397e41e89f0801b05f496f800c877b170c07986e30779395e4f88d87108a1e844ab87be9ca75a9c4fd49258c4e2492725c6e90dca24926f9c9f1107a37ca723c60327e5390635695c69ad74704a894925924a4d9a607d19d259e467a405c5c710151fe63fc88f296df17ac8f2925691b720f48b148c9a35e211c92d480b8b86303a11dc23b11b511ee2e3880b19c908a60508ec2825b297443188c9025a2f141bd822922a62cb2114c47b04920dec4dc82512f9246ec44b862722ca391c5d5412d94ba04b41148af706f20e9444b916d256e2eaa114c7db178239040cd87b504520dd45b7919b1786260c5ad422988f62e7c11e87db1782066c1d297c92376226444e86ad107a21ac0d380b7178635ec3a48b5b176a0dbc6b58e3704ce2dbc5898b9103c60cacb87412d94ba2d145d5812d0fb62f02096c0f324b222744998825112e21dc37184bd04ee1c6c0968229162511ee23d8bc506f627c46c3883b108a45944ab87bf1756173ca8d87a1178511ee3ed847a9c93161ca0f4e478b9e53a43e6951b0dca1ba49b3872b124939162e796689c871edc91c4e3f897a46ca69fc6bf124b249446d43b5876a34fa3f9c3b50fe5281e1da8a0693bf0ed44ef47f1876a1fc26fac3b52db108061da8200801b0ed400647fd876a1ff23f5c3b50fd5236e1da88da91e70ed4479490f876a243a2fec3b50bf924361da890c8ff30ed43fc47ef876a1fba464c86314ba2e046fa88c91c7e1f6c0e18bc515ee2eac4e68849107a069caa880b713022cb271fcbc11c7e39067988b2c9c7f070c57b827b1c7d23265c0886314ba2e7c46487db178a070c57b83871c8123265cf8a5d08f72f0435a80c1175611ecbfe88c89beb2e0443187e11be939069978baa9beb29744318b8103862bdc6fa8e3f8fbe2f1271dd3d9032136be1cb819b0d960dbc11e8e9f264a4e2c6d180db06a656bc6d74e378b0e33f2719c44f1c5f19ac97f4e278c66130a712c6cb2a5d388e153851490c7218c0e74e1f9206242cb5397b8919b0eac943486390c62efa258c4b1119a530270dc5c3175537ce4818fe890c737cc52e8bab2ac23fa44318b2c91c7) (ReplayFast.packedGroup 6 0x160c8dc4f778bc25cf47bb86d38da61f8a7c0d5a52b764882369c36d0bb63a24a95878d0cd2566410c86d30e0639a400791949eef17843f18f81278e3ddc2f0973d075a0ecc2ed82150032003c88d421590b24dcc10a8e209f033ddc2f087e32e7a0eb41d9804d0bb65cfcb0786930c72272431a8a63154e2ad27bbc04d14913cf61c28a969d03066c641949b00f638c4b888e808da71b4c3814ef39bae2962749cda32539388e7c081271db9356e3718d5a99ef0b0cabb4cd587a6114a609cd4b19aa1bb46ad46918f321a423c9c7930ab92fc66098ccd01e22fc263ac2c70d2531ce2e194d898932dac5d894a9176526ee7b98f8304463dda369c2412a2116b61c48e4281ff176c3e88560809b5cf407f85e11376013462b91dd1b4616b4364c0db071608f41b686d3228e072471183688b5b0134b9e80ff0bc226ec62b91dd01b608f41b682610766451c04987e30b5a0a1c70585f68b5b0134b9e80ff047a17844dd8c5707160db413091dd01b60ecc36991470126072408985dd0b5a368c28a81472de61f8cb8b96ff1cda1b6c39189591432158c42c973f0d9212ec3ffcc73189231d2364c5ed0ffe240c8bc88f8809b5cf407f8c55047a0db41c586c91c8626ec2f083b3012601348d0971519ee0a1cb1e916699ef1784b9e80ff0d92315411e836d0716390c8d08cf7137601341d98e6d0e421c8c1a991dd04c21914923969b2c5a01ecbb6973f1a8300a4585404d876656940c5804d1a620d9c3f14d318422480267bc9bb08011b262f086c90391333e08e8b8c8d935cf41b680ff18aa08f41c583b3012616b44dd85e10bba333c9588e6d022606dc3648d3119ee4aaa698c11322ce33de0098f96809b08f41b6804c8d930e2c11e836d06d21f8c3db8da30d9258c45058560999f5cf41b680ff047a26ec2f08ccf0fc61c840264ccfae7a177467b80fe93775cf407f85e10bb6333c2f081c92e7a0db42f086d301fe08f41c583b3012616b43ee85db2ba633dc0db93f90bb61f4414385610ab63a7c22184410ac65cfc4dd8df90bd933de1c5823d037a0624b2a4ccfaa561e341d981c92b4a062c65ac2870635319e03b920498af1b2c3f14c55811232dc619c6ad2b3d2f6e10784be8fff17b4481883d19ee385c5ba43bd81e62f6a18ec6df1681096e3da831c842b583c3ff41e1ae5e2c6207fc2152e7a046c9e3838d0bba58ecb8183bd06da0ecc912825b18665cfc85496290976178c3ee87230d1e1a343928c55015a4aac08c8a0500f6039427685590ac2158c2c1876501fe0784a658f3d1a825eec65a8ccc98ab17740cd826504c60d7412091ab0c2607dc4a282932dc601ec27682e10ab2160c0b34c3387664cd4bde97291865096e12d84bb161d096e10a973d077a484408d973d244a0ecc9e3838d033658ecb81836d18aa096c056811900f6115c22882c726c931562b18583160b17b4519c90322f226ce58c88f9a96a2c4212dc25b058e1ffe34987998c665b1a163c3fb0cbe157212dc45700f6184c132825f04b6538416388f888f716649874217ae7e4cd422b4215ae7a085c3ee83bd06da178410a847b1d261b2c8a38c55091e112421f844b199e157223dc215098e12ecb9e85e118de451c5cd42158bc211ecb9e83ad076608540e445bd98aa50cc3928047078d08562ee95a5037a16f40c48215215111eeb9e9211042f178c2f0847b042e5cf41d683b30b7a0722113c22720a116f62ee95a5037a4beca198047204626cc838447b9376085cb9e83ad07660ef42f085bd228e467c23d846b1d9e10341b682492b4a06f47798a33008e012412f90231e6e1ffc58290bf16320c9c58345bd842e5cf42f085bd2696453a2dec9bb0b7a11ea367c52710b20b8a2dec5e10da6085cb9e83ad07660ef41b685dd037a50cc5198c550022011c024825f0f32090479b84690b7a0ecc4dd8c570d9e524c31990d8842f5cf41d985e118de319c8a385e11a6241c485492092132198caf282170c021c0c3f18df38bb654aa633d73d137631bc1de85e10da6451c23d915d075a17740de89bb18de17843da8c5718ce45649278c690b7b160c2de854098d3115c228863724e5319e1d990710a92155484b912d1eb61e9c3d6947f2265315e6398df318d131569a58fdd286530ce1d98453107e373a286c4ed126d0ef61de84bb099a2e321ded73d0a1a046c05085e10bba489491383b32152458c2f0850d02361774b9e9225244e0eccb1d80a10fba1a64141973f2e920ef47e3953f20350ef6ba485ed120620f448091ef0d3217842c78d1d13ba1e0c3c487d1077a40ec7a383d9256600a462f43bd98ce4acc956802918ae30cc1de8c54a44f4cd4b0e957698cf27c4633501b9f8e400c80d8b06999f0994393824130051436050850c996b333cab78cb4a4435694af48a28a42b12ec2668c568a1b31bcb9e83b30bc2451cbb690710a1a42a490490990cc61a5c31c902304563b6a286d73d0a1a48463ee91628a1b17843f1973d24220a0c1d990710d3242649048c6f00161784369914708f65d244ad90970bda152c2c789011eb647bc92785410a1a00a462b8c5518be0ef46195211ae7a48443828283076641c434c909924124562908c2832e7a0ecc83886992132482423d974912b6152484b520b963628bc586520984623b6a900c78f06351e4e2768792a3ef))) (q (ReplayFast.packedGroup 6 0x2b4c062829b15e20de42e18b3f174a496c8b689da85372b4c06286c3095a2bcc2e38b4106ee2ec44ed8ddf22da45945d4914502de0a6c5d98db317c25f3a14dc58309ce2ec45a085db0ab615643c691f316d62c3c19f832b29a9031661980c5198a1b0a062cc3315a603145cd85c3196a2cfc5d28ba707f2276a062cc33173630cc56986c30b862cfc12e89a3174a0ddc4ed8ddf11062e741b38b69065617e463f950112ee22643a1879f0e8e1d2c41e8b5515ae2c9c1cf81a5046e1acc44680c501760a6c0af8201105655141da82fc998b2e6c25d8a56996b0ddc1bd8cc498671b0c56984ad16820ddc69b917284eb09d424e827295af033c1204ad38d862dec2568b7c9593069c3e080c7017a1ac435d87f894873a9c5cd46c394865fcc3618af10d862bf42948aaf90622bca550c5c318212a361b7833f0cfd290e59d86c316fa2bb450dc3831435164e5b792570d7a164ca4b485196f62dbc59146c38d862cfc361885106ee16fe2df8b9a8dd32c740a38b408d8721445468529148626145a08b4d0b861174bae8cf11b1e1b9437489011206224c41e91790e5e06943e087bf027e1aec27c86c294ef0dbc33f4a4394ee290a546ca8d15422a9e4db8b1c95430ddc2df89a4951b2a345a0973d06ee2ec40678fd917520d9c5b5832b2a0231fc35a874b175e09045ab4a9b9eda2d2254ac3210cfd2a362948a7714f320c45a54a778b863772535ca650a262cd2534d5811639290ebc48bb2934b35dc59446c390fa23ca067c39b01aa033c0988a2884830dbc36186c904ca07ac0f6823f04820eea428cb7d16f614a45c3883188ba170c7ec8d8f1202240c449883d22f2069c0d291af0f7e031c09f815f0e8620c427246c98d86098a233d4b523ca39f2123cad315361b8456b42159736477c59441478b862dba06fc467048d0136b9e821501be178442889810d96368c364973d01be25ec2f0973d009a037c10a885114860db411e86cb04c2368c4c080db0fba0e2c5328aa7028e58f414393331349051e273819b0bba14541b482ab028e5c5cb7f4a43a28e2602428d73d009a037c10a87dd06da29942e28f430b7b37e42f542c58bb654ac3c68cb4842b0b142f082150b7a0722309c583260516f63f1836783161e344ee42c5a86e0854b9e80df0bc21f8c1c5823d2ba60b144ee818910ba5952162c23d0fa24fe2149c08918665eda10ac04d2e7a037c4f7836d14b2170c6fc85e882332a8c53b80fd15ad037eb9e8215009a1f7406f8a4d1592299206fc1192e7a0e341d9861301be16f42c1973d06da013410a87dd023217741b383b314d20e342738cf70526492c6c48a790eca290c2ab87250d1a10f42228a8d2ebe587c16285228b7b5cf408c83b30bba17842de88510316489cad245bdae7a0db4026821501be1f7408c8367076629a467b924b0b7a06dcb1d8ea123e601ec8c2809b2e7e29e22dec04d2e7a177406f836706da08543ee8119076629a467b924b071a46340de8189052629e42de8a43155e1c9482e4a6995ae170c2f488db920619fe8bc88da86cf5cf41c6811907660d9c309c85103165ca4ad24367809a0854b9e87dd14ca33dc06f8563159a0e342f083b305263cf40db91171d421d941fd8d852dc6597c7a141198232046c06f804d042a5cf43ee8a650c26160c1b38a47070e5234728972b0eca3d0c36592d115b24194aab4613809a0854b9e8acd0fba046453283672f4e17a4480890322ca45e45348613070e564433f826f070e0e241d99491052e223233fcaa1235e2a52309ca75235e29aa1b3c1192e7a08543ee804d149a29944e489a48233037cb9e821506da0e3467d818b2b4a19fc2c18c8329364634b1d83fb07fa1e1c08c861306ce4cc233fc5e12e7a08542ee8cfb076656940c5804d0fba2994566922706361d94bdd867f15421d2c54a4cfb809a5cf410a80df0fba29941c6836d19ee0cf41498cfb0b063cf48c681b72c763a0279ec2152e7a037c02685e10b7a3d0c36591472a5d16f62ee973d071a06f40268215249a29e42de90a894f329e43768a8499f75cf41c68293042a0cf402680df0fba17745328cf703361784566800b014233ec55786cb245a3544232918d22360b0c015807b1d4133ee8548a4899ef0e0479e4ac9948e27267538a58852754fc7c040dfa86e5cf41c685dd03363e5c10a804d06da0ecc5248a430e4a27246d180df2e663594b0f87590d2e56dc1b484ed047e2a3422085610586060c6a98292951b368c0cd8369047e56dc2ee8a190ab60a4c6a982c281bf5cf410a8f97009a292452187251b460ecc4e48723071a17744f78a8d06da17847ee8ac903d646340b382e119f60d74152826501be0394346866319ee42a206fca050d5616ac06f4cf78bba01342f08697155e198432f80d319ed290eb9e83b3071a406c52185dd037a3e04a1980471c41406eb9f8f81244a5ca27eed6010d9d3e5e0268aa794c62a9c36c820702d23f32534d24b2a760e145344f839c1244da7bbcaa101fa2b52546c2150fba5cf2369caa124b62b521ead1b907a90856b9e85e10da608521ead1c1013108562f087e31eee5cf41d683b3009a0db42ed8a8d042a176c34c960f0b061a4c31c87990c660f5431a82610a46597c11f934c951b0db45468a8f150a45244819179235e29ec46dd4df11b50856b9f80a1042a) (q (ReplayFast.packedGroup 6 0x1f47ab95cc912b08447364851812a04da2dfc5c10b86351a10ac33914ed031644b916d2b962e6a061c0c30b7e013459380c510a22e8a062c0c3042a2dec2df8a57140e031468d8ba516d217e444f88c71fd22e6a2dfc89504ba030c10a8b7b018a5fcc578810f2b4a2da41ba85be912b031450380c3042a2dec4d18d1b229e2e945b48af1112a0cac2e38c4f05fa209c4fd89db02e205d444c916d107a277c0d94a6ba2b62e6a503c0c3174e030c10a8b7b174a265e1bd85c52f9e265c4ed889922ca45e45f049ad86f60de4606489586ea0de45fb42eb83ca1adc8144215842a030c5d182eb009a2c9c428cae117350bae10a825d01860bac59381bf15e2171c10a97f117450bae06180c5037e2bc42e3821506da09742de4215842a030c1758af1037e3312175c0c3174a030c5cd80c30fba2e9c10a82eb0ae20e1c2e280c3134614a44288b692d5a540c3b78e5125ba03ec0b88a0690a3268c1748831136a2d5241ac2a1067226b2418d1af129645b4b4888352b0916a68df890285d70e1c74b9590842b1f740618ba70b8a085402680c3164e557c52b4215837e1f740618ba7174a030c57883870b8e17ac6c289030ede45e45b491af16aa051e73e890281870bac5578215028e085417580c314b10856175821514f113165be889514a50856175804d0b5213143ee88510b86296410a8b7c8b53031468d84c585d601342d485c316de170c6c78903107a27c452542eb85d612b426280c5072e043cb2281892b4a456453542eb898a0bac2f08dba85d713140628397021e59140c481bf2b4a453c418915905d6051c2d4cbb30b523642175cb21166a2ca41ba8e170b8a33c46c786db1206242c14888a1046a266c17587f4a2b308f4b2a483197122d945be88311c2e363c36d890323fe20f4ac08b22a2ab0dd444d514f8bba0cdc37c9147821e0a3c903895a9b9f13744494d0d833656940c5897f95ae09fc66148318b86171468644c592fe131457d8af30b865fe2262d14712fe131457f8aed1b9e5e22262c97f229e1f745798afb098a2bf42948830a29f03144bf8dcf15fe17142f58b6f12065fb45724dcf895a2bca4bfc97f1b7209742e3914f0bd6240c8bc8dcea29f031412e85c70e3125fe8a3897e90a317ac428890b11422dbc59985f91641451e3ee9442a26756045994f81ab022cc26e7cf6d1b9d25fea2180c50b8e25fc7c0890322f2495cbf68b3492ff26dc13d8529166625fc1c585c712f24b6c8b68b212d2256141a2883506722c7a88dc391252d445e2939688a0370424086802a9f2f1dd419b4f819b1e2eca6e8d6f12d5d36a63718da89a6f52648d74ce9a07200aa65ad71b175d2f662ba85e4868f12b4be940c5868e031459f43bf89a20efc8ce4349831639a2062c0c5009a0d1c5cd8a570a262c9a062c347167e0d241a380c517b206fc5784bd9870609745ec4c73817608021a4c347167e0d2406283470fba2e9a5ecd72b01fa2e6a1a4c0c5037e0d1c1a44a438dda12cc926434994862bc21a3c349068e2abe2638f4286930d241a386e9895a2d021a4c34904ba0d1a1a4c0c5068e0d242568ce88b2712b45d84349837e12b41a48af3070a17143e284ad0a5234dc4ae88490f9652a4b489585189226ac3b2816f106a39a46e843499a6e212465a40c38186164a1a3c9b7068e0d240268b1c868f0d241a386e92a8229e6374804d14f12a4e5998571165529e6b5b8b308dd326dc0268a4a868f0d241a3804d0dd10d1e1a4804d018a14a41a38a6b01e620c44db8a9294d726dc59443478fba0d1c6398a6a868f2ca41a38a58869329e41a480c5037e14a457d8aaf0d6a45547074a79869244cc2e385eb120245b492d80c514f20dac2e385eb120645e492b8b29076619fa53cc5c7203617aa1a4c0c514f20d2488d4a79818a0d2488b81bf0fba2bfa1a4c3490a5229e45a043498b8e17ac480916d24b60d245ec8ce98fba2eca5ecc5c70bd624048b68383036205bcb9580e90ac645946d8953b0eca2f6499a855c86931f741a48f810b8e17ac480916d24b6240c73e917919d10d262e385eb12020e0cb9591651f2e54ec1c4826f07660d22899c5c7153617aa88dc1bf15cd445e1c2924d0dda06fc57950aba60a5dca82ed25715c9406e480916d24b606ac4819179196a3f1e8d78b569f2f1f147c0c5ed120245b492d8f3da2ca3122750cafd0aea2bba674cd4d235e33a2740d16529822bca1a4c8c71202524414b83489cfb0dac6f8c3390542369a5eccbd91efd1aa635484689bbb19a4acc41ef8eae058c0f74dd196ae496c5744dcfa4ae2cc26e2c58f212d2a6e48191791535367e59e85751695087610e85569b2356045944d1d870a2b9a67dcbb3169a496c57f46a98d520da25f9c5c31b1d2fae5f586df17e533de9ce8b970ae22e3a65acbb115fa496c5a546c9819e1b2208cd0ab023131ce1c28df08b3b16ec2ce40278c7e009a62ac3b31b9d0b6e2568c7285070a0c16d4c338a9234725ffc18b1f8d0b5e16b8d9e971715946cb4ae18b863712197c39d065d2b5e1c48ae095a70de45ff4821809a04b2264c43f09911e060378dd08ed701dc9ad473982423152361c4130f010fe613595ac86b31a843b542fd86f236420dcc365037102761ac809c807b00f4410429b86de1ce2062cc33173630cc36180c509662e2a062c29b1736) (ReplayFast.packedGroup 6 0x3e407a80c9001911b60f28b0884db03145d08a9508da09b433f8a5f15a62f2233fc1bf15f21f7413d8bca84db2a545d0826d179206fc8a7426d968e2a54062846d04da2f2457c8b5d0cfe2dc44df87dd1796540c3b7895d12c6394441e9179109e03e4b48817122ab52d44ef467f86da0ce43ee8bcb0cfe1d32136cb4715f22f248aa8b7105320c9c3ee8bcb04da5aba8aacbc90e9626fc17487dd1796359c418446d88da2e82137c26f05e52a565d080c517922a548a7ca5f15a706845698b5c952b2e0c54a846d03963a6c5f086db17962eb42e787c92cd12a565e48b83168e0ddc0e5914f165e45548ab8bcb1af62d741b78bad0dda53042e79669152a25728aacbc917062dc4ab3915518fe1d2c5ae515797922e0c6bd8b5d1a8e0dbc15081ed03d622645db83a32a320c84b0d515597922e0c5b885f9151a22628a7cb831aee2d1a8a0c3ab0fb10c76370831ca1f35a44ac28db1027603e43b7800c9dfb070457e4ef396763a9c5be4d119a22296274bc0f1175d385e5c395d514c5375e5c48d1114c9364687c912108563c226c2ca25134512be257831d169928265bf815d16a1268e3339305051d226e5e88335163521ae22c866108a11fe659d8b4b066a2c0a38ecefd065e4b541998b868a672dac5be832b176112be37186e1176504fe007811e818b04fc5d080c508db26dc59740c5827e03145e38ba12d6e297c0df8af908da04fc0628ba1178e5adc52f81bf15f20ecc7b68955108606944a591ef22da1ad4adf80c7017a02dc4df915701262eb40748b5d08ba12bc2e881af094a055444981b300d614cc1bf800c88db2d1c6eb8bac827f031409f846d17462c9c35b81c52822295a236c0c5027e1c7409f81c51135032e06080cb149504fe0e2813f08da070c578446d94ae2e8c3ef8ba72bea09ec59f413f838a04fc53089f1107645b423684dd83862bea236ca610fbe2f3c13d9361169108ce0e18afe827f0714119813f038a5adc7798a4c827f071409f823383865adc523413f84f607143ef96b714c903163f484dd0ff21ed4062813f174611b45d28d9106f228241bc89a3189e2d54150836f1b0a2cfc92c88971132227481f916d107a369c4a2886b173a069419081e3076e2c345cf867b0b9a08cc0d881b300b636ee09d89de9b0b0dbc8e2829b113232d619089fa88db36445b4837508da2826be58b2688db2da45d285f9189e282444c413f8ff21374062813f08d929ae44c8a6a88db070457d8afd1eda255c4508ea315c504fe1bc84f7138e2f346278a6b112e22648b6883d22f206940d387c1296a11b45dc83b71782173444981b1036604fc0bb89de94d73a8c58b4739929645b492d8bae8e3b26dc59841ad83822b9a062c71d1746295c5358ba5018a2cfc92c8377112e22648b69179296a2e740d68af10e722e946a38cb4835b03bcad481ad173e05bc3c688c2818b1c745358ba314ae1ce45d287b5018a2bc40cd919b196b260c5aa40c586f20312535c71d1746295c39c8b6906ea0e9444c8ba5130628265468b548e733cc459340c5818a0e9238ec7b50e3a29848ef8b3114122dcc1ca8bcd0e722bec535819b23362d7c569d6c513e11ce68ef8b31189e2d7c1508739233229ae6888b4894132f341ba88c58656361a44dcf6d12aa210cb5b958114951c767b6895711425adc5318ea3149113de1bc889a89bb2e0c5bd8b852d6e294c6f48b7b1eda255442181a512a624cc462894b0d6a054c5be85d108ba12bca7b8893078a137427b8b7f0b6e147c2c38b870e3a2de23fcc7f917962e245d38bcf1eda5adc4ab8a6511420704bab8afe8ff31fe465a8d8514d628245bd4a6b95a629aa6c2cd8517062dec7b689b712962c8c6dd8de983822bb26ddd165242654f459d4d8586f62b4c5d097cb164e36146c8c1c115e136162e98867167e484c45e4cb58ff22e8c5c28bc706f632d4aea8a60996b32d40e08afa9ad71db4aa34cb58ba626dc5988b851ad62d247538cb49ad7484c44b8b1713f60cd45e6484782de230a3fcc7f917462dec5358ba68ff31fe45c48b7722aa2f3a3fcc7f9108e2b4c5044847970a29845b9837b2e72361a3fcc8470ff235ac7b689571142266c0e095669ad707045c148478ff207045e347f9908e1fe2504d6b714a5211e6c88a091b2235ac6c28bc5179e43bc4238f6c9b0b58545c08d851781364657d8aed15fe2b4e35a837b2f9128265048ad31ad72dcc5bb8b650d6a0e1cbe44ad386fe2b4c5c4889b179d2b4e6b58b85175e26dc4488ea72b6a2cc405b8b492b721f02504ca09070e2b4c5b98b6b16ca2d3cb76951295a72b4c5e38d8517052b4e5698d6b9b0a2df46b58f6c9b0b56d47b64ad3970a2d7c8c183231ba528265c48bcf15a63cb450447f996f62e9c5b48af10ba6269c5d243efad52240a1f6c3ed07de1fe26a3c2a103d60dbc4a24cf1848600aa662c1b7026d30362ef83370df2043c47e831312b5138627084a297ef0dbc8a04be18df23a6a564c0c302592abe1f783ed159107b60f581ec943712b450d4945a2f220f4af141ed8f6a0dbc8a0823f072a0a840cd95b703da0b943aa8757128a0eac37a928683db058c0b086151326256a0f5c7b506de450411f83950542066cadb81ed03d60eac30a928719ba256a53cc243223513861f783ed09c22b22503c6ad1bd1227e7348a171da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9046a28ef9198a40541ce85e91ab72a344814cc5803654bc562809f198909061b794d1047e1b2c5d092f501b24cb482d89750bbe0e6c12087751452517c77b899308762862626cc4d1ab5386e2e08e1a989b0ddc6268d451f8240549294fc1994a3bfa6a2c5c10b8635127dfc181158932962b18dfc989b31347df8ca499bb0e6cad28df30f1a062c66e4ca5a4b25fac5dd4c4d8bbe0e6c3da8377033616ec91684e708ca0ee42b18eff0b86329411b947523765f84446874102a60a5c29283db0586313277fc37724a50ee62ef87b5033648b4232846309ce3c8c3ba89e1180228640b183b89ab72ccc6bb8ba49a9b356c6a64efd847e405a77cc993026e58340de4ef794520b0c2b084ef13253bd61ce8e989cf739ec5d74ef38ad6365c480916515822d32673c4bb19cd3a965ab898b16c5318e3b88c629cbf17145324e578eda362270bc589202a425a6f4c043258937765d4898b177936666cc8bb2840304f41004dd7a2f237321a3c3472b012f8e06c86cb17c625d26e9c5630f6537463c5878503be23626d9c38329c90936a3a9501049a0e7a2cec3cf0b3a49726cdc37924b2225c44c916d0366366c0d8459d88c6123cb35859c9b0f1ab417c4d8581ee018c4de48d9891e48dc1ec88d89a5323b46944d6b869a506a476c8ed1dea3642476c423085e10c477c407780ee23b40704d679e125d1420e8efe9a533bdc7834d1d80a60f8a688c07f032104fe008813e98eb025c04a802a98b705149494c4d82a2264c0de4ba181aa4a7a0b2c00f02c92e764d1921a95a70424ab949afa0721a0a4cfc683113524c662182991899247e19c82a12ed61a4caf2865f142d1c5e498871691f3139c12d48c588ca2782404c245239d12a625a84a8857f2a6440482be9137123c24883db11231194015400d82ae0032411d375063d15be1ae82a50add1fe663a86988ebf0e5491a94491bba1f620ecc7751a51075e0eb81d911191af688491a68a770e1c68e45178e96359a0d4c153035112c62e585cf175511d626f950529690a4e1bd89af29cd09b62e481ada96a478c29d41418d7a549a062c5c92a9d0306060826d0fc20312064cb330eda2cb2060c26d018a03240a081ad16f611d4149847514a61f6c5c48b8716fa03044f885cf2b7e20ec42286ad22ca255c6d194ab235e2d948cd8b5088eb1f6c5c481c115da2e1c23a8b652a065ab44ae8a8d16a111d611e83911ba24ccc5a8820f06de00544cf41ad835a1f6c5d3837b174a35ec5aa836f238a22647518b0c88e7174c6e78dc086533f04194921e865f16dc29041ad835a11cc1bd8e17096211d40d6847306f612c40608d872b7e0c8419786ad1b460a6a258ca49066a54041cf8d7b0d5a02dc9928a4e88eb0dec462837b16d6173c4f88e5718b511ce3ed8bd114ca27c441e829f91323a8c58d41ad8fb607040d6847315fa2b8c19a829e88e71f6c0e081ad0ba612c419f851716322dd4b0a95b5065222443af8bc30f8211d42398dd328ce42fa28bc9a7053e0cd458344b18722484c9998897041e27ec00a832f06de267a0d6cbd115fe0de46bd8b6306de471444c889b13f5050613680c5028209b406281ad0a2e294c59d8b7d0fb612c45c445179bd21f6c262cef3171106b613680c5035a13141bd88230ff2145a411c82309623442411c37b14c6292419a903f2316296c6e9812c898b13145a58b03149a3a8c72f88988cff0ca45ba45179b0e2932262c7db1bad06b613680c5019206b42628efd053e0cd40e08ae2853f0dec4cd9501073e226435680b708e65bf414f8341107e4352262c4c516963a9c5d844c586f6313c26287f9166e0e7c05b829e898b174c4d38db30cfe1efc0d2874102a613141908335065e247c58344c58cfe069c05b8c4f06f6131414f8988835b145c77e8517035a0ddc6bd882315a602dc0d3839f108a0cd444d832b12ae2b8c58381ed11f12b4e1bb8d7b10462b4c14fc36f1af6209ca8088df073e0e8c3568743018e2264132883d151a08d40d282e9053d145e28b87db17a1145e1bc8517016e069c1cf883b066a1fe48b6925b161d145e62788230a2e2a3444c85f91d462c1a28bc36f05d2145c569c7db1135145e6278379104e540446f839f13f61ab43a180c71132099441e8235034a0a7e3fa813d053e145c0af48238fb62d8a33fc37b2ab513161bd839f018e02f44cd8c91112e45b48b295c321f1032613680c5019213145bd87db174e0dec593882322a6295a262c67f1646208c2624aa7ae2a20b233fc8230fb619fc59a8a4b06f6575233fc8230fb619fc8ef8a64935b225c8b695cb1765208e41187db174e070457885d316f626b45d289a716d235ac5cf85d5154e2e7427385811b8251d2553d4b5104e3a944a5482390462a564db8b22904707043ed89b7166a2b944118b32943b3614201482386f62c0419a882713f62cac44b8899076e4594a738b2c84ab5ba457e40c984da0314064825502832dec59f87db028109563ed825516762c745a6867f86f65c7212ac2550d7a287212ac0cb1496208c59440c984da03143ed80c916f62cfc0a0cba71bce2e6a064c0c504da07043ed8aa701922c8c59a8ae5166636cca5a87bf165635ac5968dd3076e1e84b7040c98d7a08dc6bb899515da2e1c5c4838324ae252c4a9916d22ca0bcc44688732d225614a7382550282) (q (ReplayFast.packedGroup 6 0x1cf4156408582be293c546815f017a0efc4108b510fba2d7c5b08b570b8213442f58905126619d42b58825120247bc4c480f30dc612a40b6812b13ba1c6c8d9802f010a066405c859508be19dc3f8880f121e1d0c3b4829d0e612a360af8a4f02be29a658f956116ad281e0a980b71c01264e2b5876d2f7524962688ce68bcf3884793973e877f057c7528a4e877322b4a159286868f1ab4835424189a245320afc15f017a0efc0df8b7d0b860d1c1208b81124a0ee45bd84ad151a179a1dcc1bf16fa0d1c4c982418bc2030c12087e8868f170c0df8b2307722e044928993068e2dea4c9c5c317022e1c2f08ddf2f7e2dfc470c52512050ee60df85c3170e3374a6d88e101860ee46ef8b7e8deb1a3ca4345258b7620f48bc81a5034e1efc3e08153016e1d0435684910b5614921dcc5bb0bbe0e6c3da819b245a0ee423284630b0630cc4c98013001e035c0b183db133e501c36387550c761dd4b0786f50ce1264e161895b158a264a4f8c1a70f8202dc72040af91b627c43a48fd92b4e02ba4f8cb2b1e622ee246dcbcd1e622cca1dfc15f2e7a1f741d983bf06d6178c41085c111b617aa292c5bb1bfe14924eec4bb01e6129a1dfc3bf0186386c3ee85e30bd6240c41e9179144227745348a5693bb030c70d8d6d1eda2c9a1dfc36b0fba0ecc1df8a61149636a452c43bf95820efca6d82a119ba04b4bdf85139b4e240a1dfc5e30a262b041df812d1c3615ac4f88d6d16523a1458043bf8bbe1ed40cd922d09ce118c1df87890eea3c8c2b185ed140e2772289cac11fb22ea42898b2a95832ec42898b32955f381c25349dd8f6a48b43c1877508ca236449ec7572cb203721dfd2870bbe0e6c3da819b15822b1c55784d1077e48b44ee846508c606dc514870302c60f6c333966f014242847e2907120a25eac845893d1db52b1eb9f8e21261a2162560d60f26f90efe0f084d10bda240c8bc83bf185e52d46144aaf985a144c6384a698d72292a510cf81174527c6ab28b30934b2dfca5a8b86924b15ac5c348e1964636a45c248c58ad6395a414d4c11cf506a62e28dde82db12ec079882915bd057e05e815f02da170c0df8b87171253044ae8963107a45e446394b50f821efc5bf86ad0e82232c5bc81a901862dec4628b80835316ec96883cf2a5e16ac0d485249197170c2598bd8918b12b42b585e490572dd4a5a8b6c88cf2caca5a8b3283db45e441e81a7034a1f0405b81530d5a2fa20b6c15f017a06fc5be415f817a057c0b6846703da2992233c98b1fd2289c5d3416d88ce29941c286ed298225744b1883d22f2231c3df85c302da492c9268a5b0ac612cc67e8a5488cf144c079898b1fd2240448188770802066c59a8b890d960e34bd283391d262ddc58d82351441057e0af8bb303db119c2e280c3025a07b452b897922ca570c53141ed83da14f62b58a2f174907b6385838524965eec37386eb0ee617142f48903107a55944f881ec88cf119c73a8ac71ce5119e5d18a2f14c1057e0af8bb308d6119c29e8821165229641c285c52aa220ec8b287cb2b4e1e7c5d8453d8ac615a42b28a591bba33f45c64467870a1c2c92597bb0dce1bac52c85c50bd2240c8bc95650f7e1cac0f6c5c50bd2240c8bc924b05661efc4d0892482bf2ecc2f18e73175d04f63138d3e817b02f409e8b36818f0cac63140bd83da26941bb813d14d2170c4c488c501862d545ad84ad08ba2fcc2b58901120625dc470883d22f2069c0d287bf08ce031c05e87a10e86224c271815f155e20ac46583b50a7923161bb88c51bbe2d641ce8d2706ce2d4c4f6857512ed0eee1ed83d9077529a609e8b56934b04f45b042758e06199c2ab41ed827a07b45b18b551b962d5a0f6c13d03da2d5c5b183770dda492cbae8563096633f45a941ed96ae2d8c2e194c11aaa2d6209ed7c5027a09d40f680c311ea2d1459f8d971202240c4859165107a22845608a690bf22d346a38b3891eb15ac5a241ed873a17843f481ed11ea4054604890322f252d45a148f5934a07b45d08c09120620f40d380b7189a374494386f50e4223643aa88f4989b242c45085f9167126960f68ef3168907b60f68571296a45e44d241ed989a2d0c1cd87b50bba066c2dd83b9245a158c2c18c3308c611944d2883d22f206940a987bf0e8247c41ed83d903d931364cb8b4c981317a46cb85c3198d2e862b18b4519fa15a459e49a5920630245a04275969604f6be2813d174107b63ba8ef6827b313477a813d1c363bfc13a89a51c360e742b59015198a2e7c0f68d5b1b1d269670d8377173647d44d289770bd20dbc19088da84eb0ddc13a85c3118b494c2b18e2d19fa4052299c39d0a6509d68fa83771c36494a09ecef50186090409e88c50f121e0c6a2413d9dea337406183770b86494c2b1857107722cac5b69475046e0cac43b97e124aa46ecbe4888d073e00dc13a86270e861acc09e8c729a8b030c66e8b6b03be0ddc195839f016e23646a248c59dea0ddc94387210e4623142e192531aee46ec3d490b29aef1e7c3d388de918b33745b580c30bbe1ed41bb819b06560e7c05b848f1aee48b41ed88c49aef0ddc1958d45904e2ea2662c0c30ad65c9c6bb8b9e97435f1477a8ba1189b0e746dc4ba1989a0e745d080c3174a2ec470d84ad0bd62a364818d4715192e862ef839b01b21b2c4ba8ba103d6) (ReplayFast.packedGroup 6 0x2084057c9930bc602ba307c5832cde05dc4f744d7850e57449d342c989ce0e5cb228183031217740cd85830592597c0bb8f2304061d54072860f09ad02be2f6890322f202bc3a189f9a96a296a163c2c707f6115c84d964893df058401549dda70a114a4c9c9ef1526558474647938f261562482cf3d1201090658b8a4904822c02471c2af003e5cf46dc88e301862e7c47a8b81178a24142568baa920b0decbae86db1d365c7459648e3855e007cb9e8db90bc2238c47fc7e711eb043c2ef8c0d1aae1be419b895b06ba0d3c14788ff0cda01f4911933b05c1238e08783972c8a56940c481830d06081409b8a29008e011419f8f372ca9236e14591cb2392199c1ab4863991659aa415c23d06de27e2414d461051519de03f83b8840b090c80b417789ce5a3a0b9cafb0cee2b9200fc205017617040ba8085003e0e241508339105220ac1c1886309ea05cc41297bf17a22e94a48897882e72404481916d292220f40d8924113ae05dc0b989de90c717944808903292245e413a482b95fa264c57f43bf8ad60efa414c2050fba20a235ec6bd291920a600f8205017617042948829028e05fe2f497bf02fe36fc5d24829810a02ec102801f02ea20a441588e302ea02ec102801f010a20a441584f50706496c5d889ab10c520ae1c1833905420dac2949015206205bc6618e692e465a6449448299052241200fc0bb02ea021400f88f5070620ac27a88db2c2a05e460f8bd091eb2bf45758aff06fa231200fc2050fba02ec2948175010a23d44828383105613d446d81792062007c2b58d3302fd24162e08afb2ff22bc247ac0bb02ea02144148383105613d446d90ef11c745b4480882491b7263c5ba88638ad614ea415c529202a1794818890302f245e441548298b8214a42f08afd2f7e240c6ef852515e920962e08529194a17a23a1c8db14c51ae62e085ea8bcb170429490150bd109ceb15827684df2bb48778b64817702ec04281750d7209bc41085e115ee09cc73197250e8617945cf474381b23892137c175010a081405d86b915ee1f741378731973e26dc596426f8fe209ba35cc175010a02ec35c8af70b8e1cc439ed7f917811cc65e08af7173e288c41081210fe228c41df46b982ea02ec3988bc10d722cb2398c08502ea02ec57b8b9f0e7a1fc41c195910e861cc23f8c5e10ac637f473147438b8e17a4481917923391cf66558a2319411cc607e8d428e5b558cac0468984ee06c213acbbd296a2f4205dc175040a1a24061872d01761f7413a84e70b7609bc2b187311762349c2ba8b8c8e63496c623884884eb09d4137c3830b8e56442f480fd1202240c5d98e7d191a09bc5b540bb817605d2233c467233a2ee4a5a8bcc8177030c05d873d0ac61d0c74684e70b761cc4623895c8e873a9c5118bce8e7b0e0c2e395910bd203f448091650e6320a45d942759d1a3a9c74840bb818604842ed80bb01b25edc39880fd0e7a158c13a8e8c8e7b2ebc4d583be8e63176c06183832b22158c398827589ce16ec79282748e63171c1c181b32b223a345118939177109d627385db1e461dd413a8f5a8177030c1c180bb09ce16ec3a187310e791d0e06180bb0b76139c2e3874301fa2ebc3b4cac31a4e2e323a1c3830e7b171c0d995911092158c62340bb870602ec54995910e6303f459440bb8b8e02ec07e8e8d0bd2240c8bc919d175d02ee11b83830b8e0dac0d9959110922134746883d0fea21e4b1982971b4e069449c81a7067202ec682472d810a50da164d66f0592597a33ac6750dda1b8c60e46758cea3052344c20502ea0214344471b8186158cb98816d1d411a2657e86890fba030c38d97311a4e3a8238dd0f10bd2240c8bc883d120245943df874115fe55bca6088e317f106a657a81a915fd1a2657d8af315fa1b8c25c9149120a24cc8d98ae28cef2b8457946758dc230422f2ca1b175514ee2e39591206217a48f3827684e70e0cac880fd17550806056802a817745e43df87c10c4e00dc1c1823701761fd435982730e5a08021dfc3830b8e40c4ac885e900c603d44819179077d12a68b6889724b10efe8ce89bc855b12e42658c04853b159496b415786f2171c480890322da20f48a281b3034a069c0ad81570fe509de0318dbb034900360d380bb034a00dc006417582ea2cda0cccb1d15c22d020bac085040a2b9c5a585c702ea2d3429d88c5168a030c6ef8b43033255bc8188d890d122ce20bac2050fba021457385c7169205d413b8b3e82eb2d2c0ba8d9f1f9e349c47a4175810a2b9c2e38b4b040a0dac2f4890302ea37c459c4175810a2b9c2e385e9120645e441e898506fe40c4ac8817102ea455213bca9b1b7d081604294428333158c67e8d9e82db16ec1e784e72cbe5564791875503be357205ec25904ae123a042c0bd010a05b40df8b3a82db02140b68a4d16922d2c268819901862cfc5a288f50b822a6c2f2419996922d2c52684d10bc23f647988b43163a013441088f50b82533470797d112061ab43a0883d034e281c0d2416d83321f740b64199833206fc0b64199810a05b459b8199167e29345178b4c833317840cc88630b822d2c5a688f5040a1b2c6cb956f12062ce419c97a4833301340cc4205949a559458e4199949a2c74ab08b4082db021405e8b3a82bf182cb584085810a06fc0af80bd16a104ae10282768173))) (q (ReplayFast.packedGroup 6 0x3d743d28f4e8bc7295cab28b268b470e5c0cd820305c20b7423480050a0d065612080290a520abc00f85e10bc6052c12080af005214a4157801f072e0dac0df87dd07661e54049862b25e223d43ff8195037a04042d185990d72240c41e86cf11c624162b591331749238e3ff82af003e0ecc049836b0bc25aa40a995cd06ba57f43a1858d2f291eee67896548d9f1704157801f001e058cb2a835d1e6e0b84a1087410ac65f420caccc12866065403e973e82033d0c0808e8a8bcb400c29b910a8297052c01485290bc2090415785e3003d052e0578241005217944809165037e1f742948c490506040625d8f42815f09040148529055e007c2f085e3020202bc7df82a104820abc00f8daf005214a41cb819b0bc20dac0df83b30406548c88b86cf0b1a052c1e781b70a2a25fc0b18d53000a015a367c36b05420abc00f86cf00162b5c121802b02c60f6c6a9940a82970a842c6814b2b9a00ac23295730e425ea20a5c2a103de5a5c3aa80e50422052a367c3cf2ad63aacba8940a815f09040148529055e007c2f080af0bc723fc0e740af820216ec12082af003e36bc0148529072e0dac0df87dd07661e54978862b0bc6044c28a816307b607bc1a986cf281647f49e180431aa616ac79b956b13d6122c90c97250e4a02ba367c5290bc21634367872511c51b3e29485e10b1a158c157801f06a60ecc2e087270d5a24149d184530f761b3a482c56307660dac2e0828d06ba280c3ddc7410f75178e3ca862b07660abc00f85e10bc6163450e80a111ea5c9405748f586d61c8ca57828f06ba0914331976b01c902bebca80af225a5d1463045e38b760f3c0a593a30bc6114c392868f11c71a346ae45e380e62164b2a85271e6d052e147828b0e420d4c121893d2a5d04060a581b7055e007c08780290a52066c2f081cf0766178c150897f257e4ce408045e3855e007c0a5810f0bc2073c1d982410fba0dac0db811300520e5c2e08529202a17a44819179055e007c2f187c11b4e1ab41ae89eb2c0e1c9a2f1c5290f2a40542f08589285626a20a5c0290a52178412082af003e052c47a83bb837e1f9a0a5c241055e007c6d780290a520e5c2f081cf06d61f741d9814b037a16642d283bb0542238c95f43bb8b8214a480a85e1039e17a44828903107a16241dd85e3034e02dc24684911bca1c943908c5509920d6a471c10104221e449c786031405052e12085e1039e0ecc157801f1b5e00a42e08529202a17a448191790bc2073c1b582af003e0e5c0a582a101ce5674b4b48db961a560458047ffa41629222cfd3a311b60a3a26bcbcd2ff22e92252d69703de2a22163c60709d20b1a1ddc5290507178470b42418bc21fa41d982af003e0a0c1dd819b0bc20d244bf84a5158a145408780e9072e024c0dd840109ae07bcb138ac70481144e1ae82a50c0e0a32252c0290a5240542f08589055e007c141810f23490eee0db8283837e0a0a1a4c7b50fc50b1e3be97a30c0d0a0e1d985e1058e0abc00f836b0336178414187e31d921bccbaa9286850700a429482af003e024c1b5828325e2065403e979f2c1a17041cb8c6f0516143c1ae82c98a2617a2141c3b30bc20a0c163c95b0fc50a0e01482af003e024c29490150bc216241b5839702960a8448f952301ce445c6a997952bf229220a5ccc101ce0d740a540298052238c0df812c8053030c0cd82830bba0abc00f82c70222044c307800b245a118c22d88e31a1a03a42dd8029037e01343ee80a1036e2b1428a816302ee0f6c8f885630e821d5c3aa80e506920b2472f8630869317842f6890122ca47bc62485c3094a0fa4abb865f2c620eec6a042c9899a12ec6908e4f192d02be2f09215015d0b1e06182830b76238c01482af003e06fc026836b0bba1f741cb819b07660b24005922d08ca118c514816302ee0f6c8f885630e821d5c3aa835301ca52bc147866306ba0284a3c872718de1ab472f87ba85070abc00f88e3037e013401480c313261f7414183490b3e277425d82c709662ab2163c2af003e238c0df804d0052030c2cf87dd05060d244ee85c3132617a4481883d034e02dc2f181130ffe17741d981b7058e086c3c989ef0e4a573a4f7d7951862414a3ffc2af003e238c0df804d0052030c2cf87dd05060d242f185dd0ffd27764c989051b311ffe089836b07661ffc3a187230e4a1a3422389eb091e5a4c96247ff872e3aac2248fdd222e123cb99872113d51d0e1d9973f18aa4e146f284528bc7264c3ff84bb1491167e157801f11c600a406181bf009a0a0c4c985e1160a37141a481bf212e044c2cf87250d1a111c226848f04364f0c726459f82260ecc1e388591bca27741dd434986d60a8419c83490316343469887872e46167c2d881df052a1242141c2af003e238c0df804d06d600a40618993072e1784b2295a507660624b2a835d01ce354cb4b91172e66086c14787210e4631bc247973f07a62c14057d369150100a647181bf159204b441088e3055e007c2f085e30222044c057860f05060444089860f09ce1f8c66e825b0e86028434c84d700520eec5408c5f1e6230923a1c5dd18660b9c335970887770ecc854425b89ce066c2dd825b08c60eea2f1c8e306d60abc00f85e10bc60b243f185bb09ce0e5cb22819b04b61194514816302ee0f6c8f88add0eae1d5430392868bc7) (q (ReplayFast.packedGroup 6 0x2eec49c8d552d2256146d8953b02de03a43b286db093a52bc73485eb046a2dd41798900828f0abc00f838b06d6171c2b889b1028620d413a41438ede4b6c96e8e51107609da064c5e10052072c07387dd0bc200a40e58143019205c40bf84f5055e051c4e7853a82e30ce4150836b0b8e0b220a3c4f5055e171c2f48903107a05fc818959100c6051cab7817113ae277a0a3c98f0a75050e2f080e700522bf40a18aff0fba072a0a1c0290b8a55bc0d185e9028e2baa064c02903de386c2f4890322f2050c06489a503522eec14e8bc2835307bc0148e1b0bd2240c8bc8143019226941bc85e9120645e482b89b2819300a407382af003e09ac38587dd0191050e57e94b515e903260d48c170bd20b1c481838722f2492c6c490312b22194406482b30f7e268435986270e5623cc48789270dde127c9ee81430a6a21f4a5a8bc283df039c01481ef0fba084c2e385e9120645e496b89a484272bf457a8d0f15e507be2948029055e007c0d485c70bd2240c8bc82c7042626942e385e9120245b4b48958500c60e1c481883d12ee08ec190834503dd0b1e5e88ddf177909d66ef8b6c8427039c3ee80290352171c2f4890322f209d401482af003e039c3ee81a90b8e17a4481883d120245948b6838b0a525a44ac28db102de018c3b28e6925b607be5b6898f001a2c820d4c1a915f9078601481ca834700a4a21417f870e23fa073c0290bc2072c0738029034605fc481917903c2240441e8a2105ae44cc35a916d21de07bc36a836b123e236c33d90ac83df2da492b8b2083c3417457841a381862bdc5cf83cd178105fe2e080c302fd0616275904481cf1e9407385e1069200a4157801f039606140f084010766068a086c10d1bc5068e150838b06d6034497881a30fa21e143c596650d06001c01581ef0a15078615083b306d603443f18df31b9224f437d84a51f9106162f080290f4a039c0e583b3055e007c1c5836b01a207842b181852e4a064c3f183cf158a31d42ce845108b204c49d1828b051e0d74bb582c6830b139c3f18f2303090346121810908ca034405a41ed821a15ba0f0c0e704261d5c01481e10bc2072c1d982ad03da250a156c5c11015084e2f080290f4a039c0e582af003e0dac1c583b303c2064c3f18ac5058e2b4c156858d0d32119c50188f70a2627ac109892288cf00a40c98ac5055e007c2f081cb071616ec3a0875508ce5e5409981350b7e218c44d446798d618c2156cad3079e31d42338453055a4e8c2898a0288cf1a4cb1386090da211ea156c45908a61fec9d18513051a0b74a3c824513e6123a0f0c2af003e178401480e703960ecc3f181850eae597c0f082ad0b8e17a2156c5ed055a2a842f441e183da240a0c2c93d02c618ac3ff40e78f4a061423382a119ee40542f08349055e007c2008df30f1a1fa450b8e6906d60ecc0f0891f0502039c88d809710e9119e0c287a5055e007c67b90150ac617840f087e30732176c3f483b3127a1bcc35c8133026a119c61895fb10511ae61e883b306d61d0c228976b0c660ff415186b88de70eccb1387432bf61bca44fd3852bf619b42ae46f3ae7e388404b81f488cf4c2c320848e830b061401486f3120645e423346f39b2e202c2f441a385420dac44f418d9da257320c2c5e106921e94157801f08021fa41b583b3034637cc6e486f3030a0634482911a83470abc00f84010bc21fa449e83b30f4a00a40d1858f0d32238cbca81352bf627ba471cae30b8e28cc2f441a391c618042f087e907661e941b583d103465dacb3b922b05465a6435cc683091d068e47183d10f4a0abc00f84010bc21fa449e83b30052068c15186b9091e4c2c31f82e302a6059c04b85e10fd21d0c57183ef8b8e0fbc2f446b98c02180c09a868307fa186a0d1c3d10f4a180c2f087e907660dac014958d02a636d4b1f848f016e04d43a181a3107a211448189570bd2171c35c48e3855e007c01485e108021fa41b583990766238c49e85db02c63d6c30384ed0ab625fc2c7416387321f443c1816292ff0abc00f802906d60e641d988e30bb63d6c37d860723a60a9427681d90ab615843a0843b091e3454a3c493d8dfa1e247ad49058d06001a47fc37f16ed23d68a186fe91c74b9c073835d18ce32223ffc6071eb51e962f0802903911b3e8378ed90462423a35ccbdf233a2f4a2f1c76d18a516fea57828f04260d5a2d1c2a12236001416f459b879e113a283c5c50b7d0a0e1418b348783030c39842d7a33a2c9a141cb6f174d090620d9112840b388c84b41bb8b3653ea0cac7812d15058e1ab93f8829704d46184111821e0e5cb228189030628a4341820482030a3c145865d06ad032e1ae834f2d2d02bebb58a0280530abc00f80af037e178412080290a5223fa057c0cb054200a4294819b055e007c2f081cf076602bc0db897f257e4ce473440af81960a84157801f0bc2073c1d9952303360e5c1b5820304821f746b080af005214a43ff9117020242a410882831f7e129401595cd048655cc16b872318a9032e0a58241015e00a429482af003e17840ca80e9021e04440dd81b7039e0404562836b0fba0ecc35c85150f2a024c480890302c607bc315916523de20f41a98c49120a038c12080290b8214a4157801f0bc2178c06591331fe60f040cd858d0b460d844f586090d1a11a42838f4d1ec2) (ReplayFast.packedGroup 6 0x1ac22c9c173033217f42e385930b2a5bbc0618df30db635a45d7876917511ac65ab8a2316bd17f65988a23165106660cc8b488b2b1654511925b2d862f322cacbb116522ebc5b587bd046e529c4a545938fe607ec5968af7175658cc5e041fb879a07ec1c18a2301fa37da2c8c96b14c514ae0ef849089c71e9452744e19f563e8c2968f98832301c40c844c595ce2b8ca0c8aea895b04cc00144a382ba2c4215dc2bb03490d361a697ae880316542514283880200a42e08529006e17841414401898e25ac29480370bc22eec470882485b703f45ab428396c2377cbdf88e116b109762628aec806f030c01b85c704ba1bc4200873c84bb12b42008ba3050600dc2e382db167e09742f597f112065fb459342db895a10045d182db006d12b62008029006e171c25697f916bd12b601b85c708025fe424bc96b1799100607a87dd05050f364b58bb081eb00dc07a80c3178a030c0148b5b13721a7c5e141ed88ba2d8a07ac029006e0f3414180f5006e0e2c01485c703da100422e823d2de225e207ac029006e03d41e6cb63070e23145b040f5806e00a42e380c30fe610041c1845d118a273c4bc916d22ca0f34ac2953b1b620acc1f780f901ea1bac37387730d7617f222ec96b17a110065aa8ba70a2e2e9216dca23173507b60f6840117a22ccc16d913283db2e9c0f68ba4880315acbdf890122ca5f042c88b3487db24645af42f79bb22d5a16dc4010b210a0ea228037850606fc01b428380522ba40618af703f725ac57e40378bc2072c01480c3006e0a0c5af8b5503f62d6a141c2830186386c12e8e1f0bd50a0e5bd872d170a07ee2e097f8806f00a4374803716a22d540fd89b7163d07ee0148e9b17c22d5c36d8b63095a5d7201bc10f05b600dc37c8c0d12b623f43fd816f03f60bdc59089b716d100de16d87fb01861cc42e0803705060fb45d38b9b06f6125ca3a96ed09ca1f2c449852b0bd10a0e14185eb06f613921f6c7f1095a2ecc69d859285b7030c74d8be11c361b6c01b8b7b132a1cb45c48b7d095a2fcc22e8979120655e48f7883d22f2138c2704037806e0b6c2568c6d174d0b6e6368bb2806f030c70d85eb2eba24044818ba7178a275c5d991ef107a45e422e82db034e06943e087bf0946029401b81550d621aec3a283ec8dd31ba433a47fb952a2dea3f9cb450eaf25ac5a546e98fe6030c70d85eb0dd21fec3ab8b808ff7030c70d85eb0eae25ac5c347f38fe225ac2c9c59317491d5e1bb84e48dd3030c70d86e90ead1fc60618bab095a1bc2374c6e9167d1d5e0618b4b1cb62d1233ac01f010a2ba22f6c6750bda2fba0abc903107a0694480916d228a45e41bc85c709ca1efc0ab84ff03dd055e1bc84e502ad0df66598cbd06fa33e2397d40d13b513964819189121508ee3e8855a83fb08ec44c40fb83fa3a2482a40f78fe6127c07d80f711261ff429a872f09c91d3619082e08e871b2c4ba86bf01b24c92396c0c317011c6e2dd889a8df716ec4cf46f58722552a379c36b123d1bc60618b9e8ddf010cb4546d58b965522368c56311d9076630181d88d7f2f8c96c425d84ba03020a7ccf72d09035606a882a803f0abc00f40bb855e02ea05cc14f01711ae60698efc8d6706dc6ed43f985d20fe2318c83d22f218c234fd6ad106118c64f88c468c4f2f5c81145ed8cea2faa2dfc15d07dd14068808fd70a0244ea2c8c5c70e5915c619981e51b6d15be9c2931888c31a7c37784611259131e51b8b8a8783131c1e0424d86ea0932289c387249a17acb9589011206127c6e78c468a0b20ec41e84792f4113e614c832710951296148821106ad11ee1c28a4288f345b48b2871488cf1194246445f870603f4259972a880320ec1e6d16d22ca11e4b48424d8532093218fc395063d0f0651385ea876b19ac9d4429d924a0a721a4cfe7212e14bc84542d7a012449c2979110849b0c8c12642c9848e1bb436f8a9e858f17fc37a42bfad7e20f448185710b22141214ecaa9154909de14c8327057d09d62b48b8084e70d5c3554269a75a4c9c22a4213929625548b68843042508ee41e81ee842706c40f7d16d0366075c13b41ed870e23120adc83d22f257c40d2415786f2171c2f495552062240c031883d22f226840d281a704ee1efc3e0815702b6029431384f9076a26f4447892108be117435f41638bb60cdc37c816283c34b7472882731b6106a66d8969118161d9485541638e4e1a3c0b141a389a2352a0b8c4bb01e25caa0b6d3850436198c22b4147833e29e20a1c2d904d1039e9049098805317840f08029055e25ec00f40c98f6a0e64ad7836f01b20324bdb897281930dbc11e80d901a220ac13290f503da00aa014c02901920f040618e1b2e4e15ac5d289d3176100a60648563028e37f40a380c90ac6039c157801f09ce05b479180292f361be42ed92430f061e243ba83570de100a607380c90ac6051c0b6802902e215d44cb8b788053039c3ee81470192158c014814315fa2f440b8972517863734b0a91790e9a2dd20b8c02915fa16ec2738c470b8e257442489032a7656142f5849d1761050e064856b0fe200a407380c90ad605c42ba82af003e0e2c1b581470b76158c273816d2f36050c5b382a10e9a50844a24143933a13d41578143003d05c638d8af6828f068c07380c900525cc42e382af003e1f747488e8d028e)))) (q (q (ReplayFast.packedGroup 6 0xaf415983810532492c44686db046a3a5415642bd8b8a17a44819179235e5a9c74e8b86856706fc5754255833202ec07b804d16ee2bfc5d981bf0b862e2479689c281ef066412a81210b8e007c13585bf07de17a40ac81551202240c07b974a84ab171c2f4890322f20af205dc01f04d6066409080bb0b8a17a44808903107a069cb5f81a502b2055407b917904aa06fc156d1af15f9095600f826b0332048405d85c50bd22404481883d034e5afc0d2815902aa03dc48588a104aa0a0c70c8b811bea3a7212ac25515d903de8b2916d070e5614b48953b1b62075c07b41ed81b2477205dc199017600dc0268283178a349c5d98b991b862f4205dc199003e02ec0268bbd178a16fc70c8afe83330664b9e41a3803e20841b68df91b2d066600f81990b8a0acc2f486ad120620f48bc81a7235e02dc53191dd2aca2cca0ccc1a3104201345328bd12d6a2cd20bac23d06da16b41088f471b4607240b9c19b072208f41b691dd06d2036c06982a70a2a2f6c01540bb809a131c5de408580520fb200fc0bb003e02140b98b41168a030cb778b431a4e2cf46e18b4a82e702ec00f8757010903d68c28726817702ec00f808501ea262c09083cd176220843a595a7165103d607a80bb003e05cc0df838514b21bb4a60847b02ea492c4ae8a550ac6375a0b9c0f5003e02140df817282eb0e14061819914b905ceb778a5a81eb013474c40bb8172013400f80852dde2ef4157845d057a2f445e289551a4e231c5d988cb173102e602680f501862e9c53285070781007e05c8ae702e602e405d801f006e05d41568d2703d90ab61418af683db2bbc23d8af282eb2ba457a95171d02252a0b9c173017302ec0f680b902ea2614141869f169502e605c81ed817607b4753801f16ae26ac141869f176107b605d801f050600dc0268b63178a5bbc5de8d271732117c5d9415793962eca05dc0bb02ae2b9a0b8c2ad15d1055e05d8157235a02ec0b94157948e02ee05d8a4d02ae0e1c0b88b4082af02e405dc1ed0176055c672884922f20af47538fc717610af60268b63235e2f420f6c0290b2a3394427896303da5f045b081ed1d4e0f320f6c029009a07b20d1c04d08b906664628a6282e7013457f41579392013453240b9969a01360148157017201342ef8085066e1be48a38172809b02e45748199006e055c14181a3057a0de42e380b9009a2d845ad85db1a360cdc4f687890f0625dc0ef857502c62d4a0d1c0b902ea19d40d182bc85773f242ad41a38b8e0ddc05c8b6105b61cba0abc02901722d7c05c81a302e60aec05c839902ae043c4ad823d021e0a2c03e828316b6062cb2a415782e60aec124812101720af41358ae916ae055c8a442bd809a02e45a842bb817219d400f80b902ea0aec5af8d9516ad0aee05c804d003e2d42156d6ef15e90a766518d9a852f240c1e78630849b118c3ba41cd9752496c5a140b982e600dc0e6828301722f0cb778bbb1a4e2ec45cb85c3096617ac61e84e515fa0dd41b38b74817305cc0e680b9006e01342f0874b235e35ec1988951068621fc15e81e312ea1fa20e6c037009a0a5a0ccc04d039902e602680b92dde05cc01b8283052e260c5998199049a2dd214bd6ef170e2dfc5be896b1b862e046938b7883332eec1b38bc282e70134b9e40b9a88601363ee8199009a00dc0df817306da036411e80c904ca1ab405c8ae916be36945ab40b98fba013401b819902e606fc06c823d06da099435683bf053a0e0cbdb838f0f6a0da406490f50e6e02e414b825f03c60ab42ed8937092e0c9415d81531afe39bc3e1449796d6369457542ad855a28d45d5438387062f0214ec5c1053a383a1dfc38f03f61bf444a417382e61f740d1c029163e2d7c5708b5682e7013401b87dd02e60a740d18383099612e45c68bb11a4e0afc5d44383979a2ebcb778dc31772349c5ca429d892e12e41e64173809a06fc3ee81730b8e17ac481917909a246bc5e641a3965a2f045708baa809b06641c1897b0332068c1c1804d025a17043ee829d0e310e0e0d187dd070600a458f8f3116bd068e26b8821077e17040cc836d0fba25ac0d185bc89af0efc3ee84d71762558459944d7a35e1d2c4aa95a7118e2cc48a48b28897756940c583b305890efe1df83838fba292c1c18a60834712ec0d144d1afe217ac2d48b3287072b8452c41fb847a0db48ee97b721e506660fd81bf033201340fd87dd07061644268812d0b8202142f085eb120620f48bc81a5034e5afc0a980b71cb6383c3df84d71c062eea2c8c1fb010a06641dfc04d0b2204b21c1c199009a04b40fd80850fba125a0fdc1fb0fba2d240ba8b4b235e25546c68b4083f7178478f8593003e06643ee81fb104200dc06c838315d2288c5ab438387062bf45118bb0870746bc3a5894b12aa45b4463914915e6452401b85c7070606c42f585e9036605bc265856301d204dc74683bf0bb653745c6843f13f90efe67e8b9083f707ec5748989077e2d820fdc52903f516562c88a4e8b27007c3ee8b5f15f62f3439c91ae833306643ee859316922c7479881bf1499164e0cc81bf033202142c985952dde2cac52596b7164e134459485c31fd203cc3718a2d1202452c35691ef155d16560cc80850b262b847988a588b271f745988593037e29822c9c7dd2b4e1d2c5e641998fba05cc0cc85930052) (q (ReplayFast.packedGroup 6 0x3d7c6f546f985ca0a8419f46f192ce433a375c39522811ba6296852f201d1b9e5878ae31606272c58445e38ee2178a36ed34300fe55aa36acccd0dbe335a368c15313a90e861bd83a083d71ed40f5974117ed1b262e686888d775a944fd46b58382125a348d60f0d211ac63b686d511ce46f22c9c379100d14e60ad88988a1f174417e44d78e961d2464944619e6212e21f6c46103ca135a1dfc3bf0d6e0fb21f7c037057d0d860aa85b486a317fcb2d41c9a41e23d203cc10d01121ab41b1835103360e2c1d981c90fc21f7c130800f00f20a341b091c9012638521b0c00f00f201bcbcf8cb71ac62924a408dac84c3001c770836306a2022435682612b250b761b0800505b90f063a48460870715ac15984c71cb215d20a0c50f01fa14e2085c56b01fa15da083c03709c5033e24d84d481970e6c2ee81bf019606f40c48183020e3ea419b8adb29b6033c0a08593067e042c71081352cc20fb20a0c33f021604d461880c0821704dcb9f80b70d060fbc1e0814107d9033e2ee839b019606f40c181890d92033c09b80471d520302083c1bf0736177406581bd0312060c3c187890b26030427284cb09661a0c0ef83750e36209c29a4025804a5cfc1c140cb8d6a2b6c358878307361774b07810f021624240db81310266041c3e8872508be1b4435d86370eea1a5c4fa84471aca15642d584ef0d5600ac91780cb0b8e2ad2368d3430d77123c06046b587361774087810b121204cc0df833f2e7e117a358c1bf067d031e06084cd09ca132c25980c70bf214d4292c52511311abe06c848f28be5f5233ac0d90d96123a318c44b00920f922fec7af0af1170e21385c28bd713fc01e45e98852228c8ed8568801b00345f645e1801a24c22e3c00d13a117160068c38895700342554315801a0c52168c00d05a1170e006947a8b83003465745bf801a51a22dec00d183516a60068d0a8b2b003464f4593801a559a2c8c00d2c0915fe00687c88afb00349e54579801a229a2bbc00d15f115d60068b2e8ad700345a344d5801a13522b4c00d0af11596006857c89b7003426d44d9801a136229ec00d0aed14ee006857e8a73003465c4535801a2eda291c00d19a1144e0068d228a1f00345fe4507801a2fd2282c00d180513e60068c1889cb00345c144e3801a2d7226bc00d19e5134e0068cf489a300344df44cd801a2efa265c00d16e1131e0068bca897300345e344b3801a2f2224bc00d172511ee0068ca688c30034658445f801a2c5222ec00d18f910060068c4287df003461b43ed801a30aa1e6c00d18f10f060068c64877f00346424383801a3172198c00d190d0c9600684d285ef003469e42db801a33fa15fc00d14bd0af60068cc88577003466942b3801a2eb2158c00d1a910ab60068d2a852f0e1c2e983b712ba21246d881b10eca211a141c5870a4509d697f83fd089d09562e487cf12be25844728805080214e211dc55927c6156a0fec78d057507863c495da816b02d463a41a986a605661ab829082ab1edc3dc80e481830034060412b8c721a4a07cc34b1e65029e4fd839f11be540444b88990e8a1d3c35786b510ee075c41e81a502aa0564158888d014e033440c87eb10da243407c86dd0255068e6c281b08157172c1bd9475136e45b48b296912b0a36c4a9d87770a6a224c055849f08c106861bc89fb05fa07f444b419986f2465a0b9c1731f06382487487a7227d05ce3a0882f1c1244e43d690ea82e305c40b98f19085e3c3a0b9c435086244aa0b8cf15226e10cc89241119a521b440888d91084e43fa088c43321ed030e76a907102523ce205dc1271ef902e676a906d084e41c2047c5db047502163a4874b1881018e03190750f5a428a031c7ab0f5241ca026c0f109f100de00681a080531034047401f9a0e003601480c3009a06fc05d85c5017226245748387001a084c0f0853b0f7e1e7c5b0400d818602e457480bb0b8a007c042803705062d5c282804d02e22c7c4c4838b1aaa24e438a95852d2217ac031890125b60032026c04d0186007ca21810f006e0a0c05c8b5116b60dec0888e1901ae04dc1948172809b030c00f9443021e00dc14180b9009a33bc66f81111c32035c66c8f2d026e0dd40b9d5010d5a1bba042c0c302e606fc0424173817602e45af8ae901720bda0b8c0d91301030e0618171017229a20b8d73d0172208405d81a30ac615942b484e316b22d4c5178cfd16a903de6d18172818702e42714085817602e40428b50817701345b180b9817602e406180f70b8a00dc2b18cfd0b76007c0b884e7188e25744248899120617ac0d4819909662bbc70c81bf16ce1e6c5bc4199803e2bcc70c81bf16d61e6c5be41718b8a00dc2b18cfd0b760a0c5c88bab096617ac289890312162bdcb5388a1037e266c13a40f7817200dc05d8563018633f4026979a81870134b778bbd01862dfc4cb8bba818702e402696ef177a26c414181bf02e21a7c5dd40b98176158c05c85c5018603dc0cc8821025a264c2dd84e71a4e311c56689030bd63fa42668d1e8333158c29490152e4a16ec14b882481ef02e406182bf0ad615d4410812d01ee349c3a58acd2b4e2c9207bca5b165639bcad340c38186066409640b9809a3a44bcd80f70172349c09641998a7a143a07bc04d0ad62f4205dc01f033202ec07b82550b8a17a4480890322f2) (ReplayFast.packedGroup 6 0xab4592837b22a50ab61728b67172e0ab41bd84970656269c46f8c91104e59d42e5874102a604b48be8d1885cb0ab41bd849709260dbc1508b9709ee225c44c9165107a45e4a7381a7034a1f043df812d016e054c3568741076e0b94bba80c089ef3a8c585449386f60e945cb82ad06f6125c44b889922ca45e4a7387bf025a0edc67042fd855a295217cc3db05850ab617c82ad092e0dec14b8b97207e2e3a17cc49703822bba156c7c5172e0bf4585429d85f2069a133c46b0181051e5b3800b028e0c8414d41478a262d9c4fd8897028e0fbc90980c90559051e5b3800b2336144c4fd8899112e022c35685b30b420dbc0a383912b5e08f4060906b0056083cb728b990fb62e5c5ca903f053a20f40d384f7076e02dc689849304cd144e5b3800b047a2fdc57742fd97320cd42d3812d0a26301c0f7c37b0746225c2e982fd113220f44138d7b03dd144e0e085128b4f0deca73896511423a8a0aec4e302ba14d22d1d7cb1729163e6518b248a972d9c577829d853a04b42e68a5522ea03c45c6429d86f25f2c0058121133a03045c88b2501b21734bdb829d167a466c5a98c4f172d142e1f197fb07c1141e40081a4860f0c1c9c845038732549226fc099014201d422744d3a2d619040ed850908c60f8a0bac4df1296254428180c4804b12ec2ba85770242066c2b580c1004a05d425f44bb82422662251c3b320e90b861b696d5288218cc17043ed8dc638fa083c4cb057e041c1f684c688f717742c186132cbe4744641440188b637ea1f6c76f07020acc2e794bd0f950f7628b869e83d71d040a981ea878301eca1540c9819203021dfc2f51ed10d167be81b71fc502ce0598368858b062c16295a486670d74b2b431988020cc48ec83cc862f3684012c4bb0fba1ed4087819b22c20ecc1d88317250e0c649fd8024863309fc9a44317850e1df418d4313a0de14bc7f142eb93464f7a170d5e51cd9090638c872d04821cc478042dda16e42ec38790a085a3486490d4015838a005215bd049204d07ce1458809051d053e8588711217100961c5828d0b5a4ee200ac14f037e15dc01284c7002a1d946d8895d021b45e43b94025802a1f4c3e887dd0f1a1ed415b802507160ec416881f3047a4734a8a810d269107ce1d982dd03e641dc96c859485bb117c1d98c55095a1704a8483ec85a3589c31c86332daa027604e845e856f009415ac4e308be0ccc2594253a15a1c3c85741dd826a1bbc24783cf013d00561d98014831b12cc27184b904a615d2042c08518f61d446224015804a0714271818d038a005437a81dd08be15d425c8253096507761088391256204c40fd80c0831b1f740e284c7037e07140c68577068a252c3b9418d838a053e01284e2815f41d483783151ef90276271857505d612e200ac09d015e0ec400a40af872253b200ac09d002a030204ec28127d9005604e80130d06001c00a83911c8602bc1c8828b1c8607140128137008a1bbc04b80490e4228f43bf94070b8e163c0a782d1226d02be04e80130d0600540e281bf0db600940998287063605bc96c80af0df6123c0b483d307ba252431783530ec2179c1df818d09460ad2057c6ad0e423d643688056802b07140df86db072208f400a81dd1c8646dc12f90f519323bbc31780e90aee45a4263409d813a0a9c01580d10181027604e81c5037e1b6c1c88025062e0c64143828102de1d8c1b48e430f6a00142d3818d056e5a8c057937318aa117a0c6c5071a12134a057c77f0d0e15d2012cd6106d60ce40c68153004a285c16e8025142e08443218e68804b06340a981c506720a841b58d6107220094107831305c22b4c057945d0e825a5c01583c1158a11ea170c025031a054c19c836b1ac20b761408db5041e0a8416f94630b4500960c681c5037e0ce4150836b1ac20e4452082dd05c200949fa8ed105be1f443c8860303e900963e8839114820a843c385550a961f8c1a98723004a04cc022828b04863f22012c457004a1914bd942e185420ce40df818d0c860b76332878f2cca3d5a0c6c1bf06720dac6b083910f9206341b582a10f920ce417087332c9a0b741c8850b06ae1f3c08696d6831b0a843c7866d031a29023e4c36b067224ac16e8a171cd2083c1088ee115ae0a04321c2a1067259941b58d610f920b7449582e10f9e3b8450b8ad70c8651e413f81368f930a8419c9665037e0dac1c88ad302a63d5c7e48db52d2d009622a8024815f0a8419c966506d635846618e6904221f243e7815313aa51743568741015e1c9a3e7c2a107220b7449582e12c9a5c8c77087550a151f2619c82a1038a0dac6b083910de612e422f84b30d6e19ec04590ad040659f23dec39110451ee623892e90d16136a3dbcca903ca33b23d5c33b040d014e50a805322f9081e36c8169040e2aac7e847a5a17e432420a8eec8eef021c22f4773a35e12ca2f4c4fd0bd11da63b490bf218210bc86147698ed2434421290dc8ed310a421190d28eaf06fc38587e887870f0c3e0473d8d2621ac34c470d8e1a1cf4876871321cd1cf6386873d0e22439239ec70f0e191ce65e78b49175e3a9c57d472f8d9a1cba39bc6a709211cc639684191e211cbe1e892d28e5b1c64120842f082e3c0a120c4330862090238dc775298d0eae1d583168e33359cba28435083e4432067c41b019d1c561ca83ab0dfb))) (q (ReplayFast.packedGroup 6 0x4f5c07a4041820e01042ec85df0fcd01060ae8041090e1b2c02980a7018e0e5c087979f02e255ac6f481bc821f05740838041090e120424486cb0d8e1b0402980a70336043c0aa8619018e0e5cbcf817123f206f407482951bd24f0c10d833f065a05b2087c5f30d1a1bdc0cd87e7256a0cdc08785b50cda0d1c14780430a2a13ac2c4415d820e0104243848109121b1c3608053014e066c2ee8f9702ba55642c287e682bb1b1c16881de820f031c27b404180a6029c0638041020e4e8c0b1815d00f612fcbcf41638082041c9d18053014e031c1cb81630bb207dc0de81130782473496285f31bd2165a0fbc0c7072e05c403f885d285647fa0b1c041020e043c3f3410780a6029c020816307fa031c9c295e703ee081c18c82bf006e041c19e973f06610c661fd85dd033616e42c28a19197e116453983d108fe153c1b0420783ee014c0538041270a1774220843d1fbe156c063885d159d07de0638053014e01041fe95e7270a058c1fd85dd072e066c718854d11821554b7193512c8a11ec22c81f703860cfc1968723239a0a3414a93c32e8241ec541808483ef0afc01b85c72da60ad455a85e10631058e1fd816282bb50acb1791f8821f177c4568336808301040878053014e031c1cb815d0fb617640e18795067e0cb4bcf8eab02e206f40748295258a4f0c66a868d043605b61a2907d150641bc7e1904b25c23b520aec041018e0afc01b82b5067a25f43ca8206821f031c11e95ed021e08f40ae8053014e0e5c2ec81bd02261e042f983ed02da1c8c8e6415d818e0e5c42e8c8880830d9402980a70676031c02083d300961144b378585057e00dc19e86d90b8e0ad40ae8fd08083029c347868d018e0e5c020885d0312060c3dd4041814e0cec2ee8529018e0e5c0d581bd14e64e9c27785590b0a160c15f8037067a05a436c85c7056a07dc77890331fa23fdc2c7804086cb014c053833b0bba031c0cd83ed068e33542c2858308fe121415f8037067a1b642e382b51caa150481c8a72867717740638397008650cc3c081bc85a30554a774207803e41f20b8d3111982037205cc50d03bd014e05c805303860cfa05cc05302e21f7405c4171818e043a05cc0c707de0cea029c0530172070c19640b9818e114c2bf4053818e014c20680a080a7014c08980b906ca081c0db8113081a0e5c8c293051d3e287417382d12e7e182c2ff866b06ba0d3c2f984930eb6230c042817086cb103428391850be61da205cc053081a031c15f80370172081c0898397033651f48c29305143a0b9c16887272e7e19ac0af836508fa120c198854302e5163e82f82211de116365488a8714fe0a4c547405380a61034063858f03861f740968a1d003e1e54159840d0b1a360c259458f865a014c2068a1d018e1034050833f040d152e79a8262865b3b1c196867f170d0cb619a832d16c9144e09381251d59141e3d28eeb1dd2106c85e41cf818e114c0e744f78386114e3ee810f820e12ca029c0c700a60cfc19e81c307dd014e1cb9645191208f41a7835d081a031c050818303121eec5ce810f0fb6070c27b89ed08a6014a27bcd5309260d1c24bc725091d124e6f297b2840f41c476a841b20dd014e029820688a731bc02780b880a7253cb838052821f103405082bf0eee00dc15a8ed4818f043c0e08757097206fc06395a501961f9a1f6c4570483090405340c7837e07043ab84b9018e30343f340c7837e0704063434788a61d4c05342fb875a0ec41b442e58b7620f48bc8c47034e1f042d58d86828f062cad28c83131a526a053c0a716f2125c0e1849715de0b940a38a55092e333c3f08b9485cb1f7c5cc4147838a125a053c0c1092e0b942dc82fb0d6a1c2c0538377074a226441e91792f96069c3e08147016e1ab40dd86af0be6311a17ed75703470de4be58897113245b40d142e585f6029c1bb83a5113a24cc5cb889922f21efc81f883d034e02dc0d281530f82125c06082e50be625c2172cabb1a320fb462c40a7814e2cf2156c3a5112e075c4c18899107a45b43648592814f125c17287db055a0de42d180a685f7125c24982e4855b0ab45cc8aef092e1f6c5ca8497014e07047988a5483c3066c2eb87b50b0248b40c1818902ee2242053c1e1055a125c0538c9d0fb6051e1a38c9a814f0784577849705ca1f6c053812103c20de417e812d028e5d5c44b916d21de2e5c2a58d7b19c5051e17d837921de051c58542fd892e2e5c27b82fd11320edc28342fd801627ec2fc832105f9141e5cb8897113245b48bc95cb296a346227bcb972eae22648bc84f719c21efa27bd757092e0edc44c40a7814e0b9217ec29b16cd029e0f080a711320bf4bab8a7085fb078457784970fb627ec17e858f19350bf60649191172d029e24b87db172a078424b87db05fa2bbc27b8379014d13de0f0834701922d4a053d6a7014d0d1e2c78be485fb25bc5388a611572068c17dd16d1179068e2e88379034648a20f0c19b164a002c17e81e123362d4a0f0c2e505fa2d9c5cb8375065617e444c9179112e220c24b8397001607042ec82fb025a078427b95af068e145451486b901810d1e005834689ef20f424b83b70a0d0d1e11e8b5301822914152917085f7002c11e877116a60bec06083470f810bee1cb95af148a0bec53944938fb62e5217ec983172d0b965cc82ad85fa) (q (ReplayFast.packedGroup 6 0x1cc9ed8121062a1c2c15b87e923860054b294331863a14a415e90270c9a1e0479792e913d22294036927120260fc408284992055023618e82bd204e1124762808d203a08c422f408d863a1124762843b2042018415e90270c9a103c294858307ee22ec434881709b219147628061063a0af4082901326320f34198932905d20cf43a4902d05aa3ef401880370119191676290231ee6049c15f8315026e1c4c989902889b30c742248ec50876408403082bd204e193429483f7116a234c2c19023209240ac25c84990e4e136498981291e5d103e18e844908760af49f880c0863b0c7415e90271d8a10cc811432380460bd49a3431d857a409c81184250832407c810804900ea027a15ec31d20420c8c762844d057a408c207901f0a8601242c0939300050af61918ec5089a0c748109023081e407c1918ec51226404c024844d063a408442b809f0cba01bc815828f1ee63dd413882bc86470c8c81144d5a3d60f2a1b7d28909a90c8e2f9832306de1fa41d986f3203a164422f436f856a4ebc80e4323863a408420d8447203e1c2c1918f7306de1c8c81584991cba22d4469832508de1c94814436f8ca6196c815810520250c8e385841b00c2049c24d854d09b240a4467871f24e240ac32983f4863b11042038ec52046109c9a1901e84f3003c1f2426f887e101c80f92e9204d059e0b3827883df3f847f782711ecd02a643780a9219614dc87140a98a5e1bc2013c0c103560e1c01382af0152071413796ed2a762f8c0f792131076225c4a586bb034907be3e2831d0e71009e060832303de009c5ab8ea7166e1d0c8ad8b5e804f03041c385d30356036406a81b301d204dc01396690f9a0c8453b895c804f030406c80270f8a5edc36d831d0e7225d436586750bee4cb40dd80f90be6150c5fd8a0d014648d206ac84922da29dc44b8cb4804f0a841b797b7047a03549928391004e097a191c1c503561f1406080d904ba2d445be823d264a0dbca6886ad2a722e12054c7c502fe02a44c783dd16e902a615785d304920714137879b2b6a0c8c64088970f8259a456887450e9e45b40eb82f30d3a194405481b283df030406c81ef0c8a2d84ada87c10d5a1efc3a0836f04ca08d41ae82f31076225c0d289fb02a61d32322c0c1169e0dbc5b58ea7167208f48e294d112ba544c5b941ef873a0cb40f7426f970e17cc06080d90e9651740a996ef16fe362c00591af12a2200c4a5916d132a5edc0e089fd15da0f641ee8b890bae09bc5c0917d245a40ec0af93771802486a137c0c101b251740a98d8b0fb62e1427b85d7038209bc2aa83950c8a1ecc3488321225a12d45be464581b2175c3e887850f1628143758f470e5e2364357459796222c4c58c8b1b294a2b8a26bc59709ad137e26f81108c873b44bcf8e3a8c6307942ba462f87de138a16dc4231e2505060a082da8c3313bc0fe46138f1a1d7a2fac4f72241179e31b894884ab155412a45a1821e168212ac10f096a0952197d425065e178633281da84ab0e1c3b686df04a9172e46983248b2f165c69a913c8a17012428545c78b6e55d22afc5b70abd170e8838423226d170631390a5082e18122d6d0b5049e3d122d1cf3f1e5214bc79d45a186b6442a2cbc52f0a5a40422c7d085211e1044851440da106107483f408d881a02322c4c40d0d01135620684d48ad310342b44565881a159226dc40d09b5136620684d8879310341e443cb881a0f2a29ec40d0a7914ee206853a87ef10341fb43f5881a0fd21f8c40d07e10fce20683f2886f10342fa4325881a0c92053c437014d10ae21580a68ae719f4053442d885a029a214c429014d021e04380a6896f12dc05344b5896a029a2b6c573014d133e26780a6884f109c0534425884a029a218c431014d15562b680a6883f107c053441d883a029a20dc41b014d106620c80a6882f105c0534415882a029a209c413014d104620880a6881f103c0534435886a029a219c433014d10be21780a689ef19e405340ab994602aa240c4f70901057690c815c8003106400043ab872a0eaa065c1c1019507f62ed81fc83f70e2c0fd4553884a1ee2067c127019d153601a85c2825f04bc6f4412b8cc604aa1beccbb06f9076630881d88a8718dc318454183821d5a289c1550c3114369ff97c30221059600d81648847108c05341f78bce1114541416790f636ca09fc13f03ee059a1dfd30309ce45fa177d07120ee1c4c83a42ed8a1a0bbc7b882ed1f290bbe17783be8a1b3d947bd4507935214bc2968ff089ef1ba480585372271135e88f911920021574298812c89273f944d485312129122611e836d07160da2240cfff222614c488e4247848e298223dc6a90b690ef623d83bd17a911ee07780f11869116659992c914c5114e6b780a687d71c9c1298a60868b0aa43c392632aae11947e44253a5660d1412943658376542c248855b08c646a21b0c54f0aa624da1a2d2b30e221c4c85a433b8cde02046e340bba0e202ec76a42c99e92144c75b8f20848f0b2412386e315450cde5f88f7714e90c66ab6921a85a31b543708d4c852b1cf408842078cde198c1a341f78042006c08f4111822211640534171a0ea41c4388907882db16ac27791c70055058e0c985bf1fd905769d193a90515043e1f580a680030c942e288d100021a52083c6cb01ed03d626b8b3280a7) (ReplayFast.packedGroup 6 0x4e8c0309020819b005c7628001204a10d41e78495011b316c7de406d818211ac00b8ec50002409421a901f00da023401a862324be475c1e5408d802e3b140009025086a19cc98c823104d24072036c673002e00047629025086a11543258067881640ba01dd3211e5d005e26c803b087e408422590270c9a005c000902500ce3f6c036901d0f5e1594474927104dd01b60338fdb09b200ec21f90210896409c32680172046000481283070182404c235806d011a0fdc19888b7205a48742b287a3205e0c2c95c406789b200ec21f90210896409c326801720460004812806b1c720cc445b902d243a19042b285690f4613d48f6902e80770004812806709b200ec22290270f5240b43d7901d002e407c2f493b11f7900ee033902100021364227803b0002409432b86530cb640bc8159013279a40743d6947f205900ee00084d9089e408480f8017204640940668f2f007611c41438fdb1c7222cc45a91eb11a60f2c30e862920525104815849917560c9438587f8850f407c8118f2f08e200ec26c8001204a01c413788b323d60f2c1e4862d09fa40b47de80c1008a051428c8467005509be00b902309b20fc41fb849b093201b47b9902b20260a1c9f3420d89ea13f49908fbc819b408410688b7243a04d480f801709b20004812826f1f7a4dcc066878102ca000c1f785d5237109be27e8568819b04d4b054067802e1364000902500ce3cbc0769021019a08341e088b6841b005c81184d90002409471c83f11fb6126c3b58f72819b407c0338f2f01da408402180cd0cb64f6c80940ed80ea4dca033d01f019a005c81184d90002409401d847100ce3dcc03780a509fa149c7de40a5841a14f2033d02308e200ec05b801709b2000481293bd014a019a066c017204613640009025024204cc09a8f731e5e029401d847100cf103c3858067204211141379027115222ac389881b243a40a4066853d049213d427d80ec80cf019c24d836f07e5103e81184d91cf2154c8108445204d0f0690e8564802f14a42568016860714ec106d1db0791005e1068017203a0c0c7ed8307202614a4001858b081e408432a83c1205508361818fdb09b2005c80e8529000610fc810820d260d103e1da85290006408c26c901f08ba3cbc2c59021088a0f0420790268b17005c2c5901c88bb14a4001806f2bcd0c0e26c8001204a14bc8108445087e50742948e2e802f14a4001902309b20004812845d2042111421f83c1204e407c81582b70f5e17f432483031f7a3cbc00b8fdb1c6650722c5c001204a14a4297820d0b15191681685e185aa1b62106c001204a14b4297820d205d162eaff8fda89b3000481284d92042105c81145838baa48b226cd02300024094211842f203e2454813440f856e0c0a1dac52900024094207902709b21e8c3d487af205e40b480e93bf20264fd4060846b2046000c1da902100da0232207c001204a1554207858b088a1174810440f800240942948583000240942aa80c1204611ac2b38529081e3f6c2979021088a10f4762901f00ba00d41e488af102e1914ac4440f800240942aa80c10ace14a42f0902d0f5a4074185932703261e5493b90130fb640ac0db8f73051e103c138941f1685178632f85290e66503c31a80e50fb6118c6b2840f25a1162e26c8001204a15542b385290a6a03041e785bb0b16197c33c8fdb0bc240742bf87ad205a503c3ee943a8cf313640009025018211ac2aa85670a6a0f3c80f8ec5006a0f2445788170a5214bc02e90212b12408c322c12705fe3dca2f0d23d06165c0428e458b800240942948583a05e50742968fdb204201fcab444d99d8a000481285550ace14a481387a30f521ebc817902d203a4efc809931900be03045888207079e407a26ad1e92631117600090250a5e3f6c29487ed0005103e32f893e879b23a4938833c866319343d48330875f47b4816433d87ee0fcc329865b093640ac8098f730e461f449f543318aca50d41fb431d8002409432091ed09ea15a4474927107ee1934329902728fe40aa180c1212b121b6401882d51f790af627d8e1323b614ea15ac00107d2020c1e284550cbe4094a1d8693205a13ec70988ab243a14ec2b487ad0a5214bc80e9357041b0c2c7ed4207806a188c9e080c1101e11ac26a41d58d4217820b5c1c3023503b6985902c800317cc000408da09240ac01fc4990b89000622f831d000240842218ec5011a408c15e9027022a37bc98c8231040e4cd49c2901d007e3dcc09382bf002a031c0e5403fa70a4cd40409023020a0c0482484b9075e1f9c68d91f88003023480f9023057a0fa41a3803f000603b400087811e5d000615e902708e205ac082904920561264000416b857a409c97488a50e0e00ec32690131c4201b40b5855302424f1c1f7826b2e1a0cf20b5c2bd2026409c3118e7f095a0afa076d023011a407c15e83e9068e00fc00190270c9a11740768f2f25d2040c2c588a50e160adc383810520264ca43618771205d03b601f808d057a0fa41a38781000500fe18e85830a52023415e83e9068e409c326901f20460cc47b98067142227a445988bb1e5e21a402183cd2026103c0ea82bf01323b3c01b807102d60ad47ed8fbd203a00fc09d833d0fde0ba4076820c881f023415e83e9068e14a480f9023204e0cc47b9806713d204d479743cda04e))))) (q (q (q (ReplayFast.packedGroup 6 0x126424d8f9084d3079400042679dce049c850420d829a5882103c54b091d080e172895c84030b5c2f285310a5a3ff20eac1d5040214c429b8f9a84032acc7b541d59f423ecc2978f70822b121c08a41439ea63ac421a8f54822b1c9408840cd819a04547d284171f390456217841d1f3103367d18f9b08323eb2048c0910f4e1e7c7c940919f761eb47ca408d870a5b2a033c5e318a21de4647405f80be10c420f908a80bf3b6420b8eda80af015c218842b2101015e76b84231db500ee3e888b08003000481280171d8a0334014c0290076005c7628001204a017402f80611fb6404c8108057203a4c9c81387a300cd015e00b8ec500be404c03090210cde01747ed803b000240943d687a7205a1fdc817402980760ed400b8ec50002409402b9027005240bc3d3879f203a40b404680c108d6024480f843d079e408c81092cb099a22d445d855d11a6205c06783011ee60afc094876b1e5d0246060846b00ae409c0009025007600a4817879f205a18d400b8ec5078a00d481180910242562440888d309b61c2c14a4091811a00ec0009025005240bc3d394232039023604690210182015c813843d0cc200a42dc9023203e0004812803b205e1e7c8168635076a005c7628295268a1c2c814848b091e15340908127025a3dcc3b59556811b0004812803b005240bc3cf902d00ae409c1da80171d8a0fa496580c1116a11ac4699023019e3dcca3f902b093238f45d58f2f0ed61572014c057204e00ec00b8001204a00a4060808d0d1e0244228901d079e1eb41d7408d80ae409c046863726f1023600b8ec50052408415a901e8053023402b902700760ed400b8ec50002409421e901f006a345c014902d102648742b484f51ac9023602b90270cbe00ec00b8ec5000240946f78091203a1eb4112902d202618d439980e5022a10f49c29335011a0c44187835704061d640ae881d05b2171a048c091022b4084060846b00ae409c01d83b5022a18dc9bc90230e161c8c19e902b116a12642e54115802e0004228409180ae409c01d83b5002e3b140009025087a407c048902d1c2613ec084c8ab243a15a2048c057204e10f40468d650c6a197c69285b7281e55d416a881c811b015c8138635002e3b1421e901f006a00ec1da8001204a47b427a856911e2205cac4812107de207202bc03b002e000481286730f5e1e8c80e902f00ae135401d8001204a1e8c81787a9205a005c76280c1040e407c32083cf23d9015e01d8001204a1e8c81787a9205a19cc1da801720420c7422a403b802e3b1402b901d0076409c1188b1880db20e42b2403b80ae407400b8ec500763f6c02e8001204a01b4817941d09560bc4810808d0aca10f447488f1203e408c3838833102e00d46b9885f02fa56248098fbd027204a409380811e5e3dcc025820080db005c7628001204a033400b8ec500024094048843d203e00d415e902d0c6a1ccc03687588123000481280171d8a00ec7ed902300ba408429783cd0ac9023600b8ec5000203348124057802e3b140009025019a02347de80171d8a00c402b9021000240940488661087a407c81184fd060611bc9a290288123005c762808d1f7a00c402b902100763f6c02e8001204a409c2bc901f20460244a0e84d50052204c40a921d123a14ec21b84ff0e260adc81681d52051024600b8ec5011a3ef40188057204200ec7ed805d000240942b288e911e220cc40b958f022a00a2046c01700ae4084046902302121354813800102224cfc81686210cd63b1481284350182050c2b285290122205448e84372bee0adc32795952025024600b8ec50122049c9d48f728287005c7628001204a10d401d8fdb00ba23c44778817123a00a421b802f0e263cbc24390288213042427a808d00ae408432280171d8a00048129027086a00ec7ed941d0aca23bc48e88e9127640bc32586210bf657dc08ac2e90add042600b8ec5000240940469027086a14ec47591eb0a36407c06083cf177502360009025002e3b1404680cd8862408a046c0572042005c7628001204a10f480f8035057a40b42f0806d89ea083202bc0171d8a00ec7ed805d0002409420f852f0956159481788e924e20fdc32d901306124e4201dc0171d8a00ec000902500da407c228842a8077000481280171d8a01b480f842b204601fc01a80cd1e5e04a401d808d2b1100ee08a80171d8a016c7b9803b204e198402f9013274e37bc03f958b04fe01b40009025203e10ac5459023019a3cbc0948471006a099c08493a30a523f24052805709ea13ec816814302d1099e0db807f057e03048f08880819b000481280171d8a01b480f842b006a0334106c53b11d647ac13383c8819b00041069024811b204c90e85650a5255aa036c0c10076409c00b8ec500024094036841f28a64082036c03b204e18dc0009025087a0f3c810806d205e47b48168bbb09fe0232036c0171d8a000425590248077005c7628001204a19cc01d93190462481c80e902f275a12ac810403b80da0304134891d00760332134c06d04d2005c7628001204a10d406083cf0ce604546f795f7086e188430f902d2052115c1b0847d0906408c4a38e11056d09a6327864b2026481c817403b802e3b140009025086a0f3c018802f00763ef2066c8ef102a01b406080171d8a00048128435019a404c2b280290a52) (q (ReplayFast.packedGroup 6 0x13601281c5004a070c05380c1009a1b7c03b812d011a291c531953b294a09544ae8a5b0b0e375a046c02503860304096836d014e1b7c25884bd023a2bf43e3895d12c245e440294b50f822bd4356808d238a1af2046c4a708a6116c968407794960474572404d8616009602680250aea02340538077020e16fc2ba80a70d6e132c26681631c8e0d44259879717b9041e35b854128220afa046c04d0996009426682b30fba131c083856b0706283c04682be820f132c26681cf02cd03c60df83ee809b0acc026836b06720a841f78015037e15ac2bb8da719950136026829f0fba00940c6845e809b138c012804d096502fe2718575018207940f88000809b15d4159874b297a53042b58015057e02fc3df895112a621fc439857108bd00961b682b3099a030401284c7009a036407884cb002a15aca60838512ba45948bc87c10d5a099411a87f5042a5bac27140f18182131c6ce895d22f21f0435681ed0ad6283c046c1bf0aed013615f8037099a009426384e30fc60acc026808d09960e04b6584b2811b030408384b3011a15aa026c2bf0aee03c47bc84b2804b092426682b30b921f7403b810b057e0fbc271804d021a00942bb410d871e177c0de83170539013625984cb0ee20afc1b680c109c61d2c14c8327009a15dc0cd82770f6252fc14e85350ac615540a996db12e5042e3ee80a709660db415984cd0eae15dc08684cb0b7e042c27191af110e364a085c7570aee0dfc06080d9019215ac08586e31b662124426917910f21f043568265046a09f422f410d8eae15dc00a856b021a138c19c8a771995043600a856b0eae23242bb402589c61f8c086802482cf58542bb407785d201dc0e281c3014e04b40b38af314b22d041858f3104f62ca2174c077038a070c0968167014e2bcc52c95f5061501de266807705650436ad8810d1091059e053830100ee1f7c0b387050fbe0a7c060816f038607142f9891119fa1b7c35e8a2b0605059e03b81c302ce01dc180816f03263b4400a923b0c8600543ef829f0182029c174848f079e0c3c18142e98716167c00a8e4719160d44915920f0c364f6c147416780ee07140b3819324760c3495884bf1172083c130848882cf070c03bc311014e0c0403b8167057e12f417484c70dbe0c748c98574863b029c180807702ce0c44174838d03360db40db86b3256212fcadb969c85d3066c3da82e9057e11842ba4311814e0c0403b862f053b029c15f84bd0ad603cc25986e322f61ab42e480c1235e252c4a8895523de237442196dd1532116c14e853482cf029c2bb82bf01e248ec25e8f7e80ef05bc0608757032615dc00a80770ad636cc0b388490aea45e406c84b3296a1f0409b88510a6a1ab40ee430f88b21ac408e8af48607298c3588a5a8603043c053948f096a422a174c6b3091107ae231922a814f0ba405381eb097207045308301179a2ebc2e782e9170a0dec4e380c108d60c0c44b889922ca45e4a8d87cd0ca21d9c372813c86070ba41288b8486032f341748b85107a29aa09ec7bf0f82554409e41eb95f60c0418182e9170a0de425c829703d50c0e17480a686030ba418080a7814e0a7a180cbc115f62ebc1748b851d4e0c0453089cd22da34ba180c2e9170a12e401380ab16610ba625c84dd09722f341808303178206ac7bc81c505d10c2e3ef829e86070c0425c84dd09722f344e3829707ba2ee45af94b5136a252cb418b7286030a7c3ef84b8814f2e1418080a715f50c065c28bcd06f20c0427a8303055a2f02181c379179a35ec5af84b9076e212444c8baf13f617e42e8832116e606c41ca963486032e140f5cbcd207e2ee2053cbcd0f6a12e40cd81c114c2260c5af80a717721d2481f95a706ea0ddc5988b7323362d22053cbcd0972260c5af81c114c2029c5b98a6b107a45e4aa881a50f7e07ac59840a7979a12e40e08a6101820dd419596bb18fe5f241cf8899113a1d043568baf016e20f41db88bf034a04b40a98d8b2d1a12dc2aa810f078a2c5c04380a685e32f0459697cb17010ba657d8e9714c10b6659d8b1d2f962d2214fc4c70be605fc5c48bd1053e03048bc82e5296a2ef20abc15715fe0704263415782fe2e2406081ab06f2055c59a82e901b20b645e786cb17a235ec5b180d5264a33ea16cc4c705d2048416c42e982fe2e2453289ad2ead055e1748b4d02fe055c5c442e982fe2e24060823386f25d5cbe488990d5a20f40d380b7049e123c79a800083f712d484c417f82fe2cd45d984c705e22bfc1818a6506021f845e7417f83f605fc11941fb898e07141788aff098e1f845e7870503f505fe1788aff01821b2c0bf8705179e131c0e281fb969a2ecc07e81ab035f12bc08d8f8482ff1ab41788aff0182131c3e0894b22da0714532823d06da2ecc2e880f1036656fc0d7834302fe02dc0b78d6105d207ec108825f16c639b40f186650f860c8418d4303838a131a11bc237181d0c0625e80f122990bc60e184c68467131c1b691dd238a02dc42481a7108a255c3df82e9046603040f68a6502fe4adc5d942e99ac22f443a58b6285b329940e28b891766275c17e42b7856e2bca16bcedd082a420a16ac41f08223b5a15ec58f081a104c214908c856f2bb48ad8afe856b0d2c9b84287899e12d452c417996262b8c1948b07032605e47f1426996122c8c1348b5084df) (ReplayFast.packedGroup 6 0x184a04ec4b3003e12e433d809d001a0afc00a8591094503ee22f84cb004a027407d856a813b072c0f7801f001a0afc3f1824f29420c9404e81ef0cc6093c10d807d270a1a140e5801f0fc61a4c31b893f0256032c1d9845f0b22399c2ca8fdf01fe16fc906409d83de198c12796c12942072c00f893f247e04aca57835d069e0ecc16f809c849f007c0f7812b03961bcc188801f001a0afc0f7812b0cc624fcbea80c0843f0a7412782d520fd07be10f800d057e0c0c09a8799003e1a6493986930896182432f81ef06d637cc37585990b4a1fa41d883b3091a0bcc73841ef803e087c00682bf060604d43cc86930cbe04cc9398385051e032c2df819303de15aa1c2c7e3003e3d6c3f4421f8606007c34c844b043e030400697d9057d0c0e18181ca86d7007c3f1430388be0ecc00f80cb02820eb43f186392c4e4de42ed82f30b2216fc0c98fe285e7007c06586f306363b44705414180020504541424f853a0b542158ed8843f007cb2e4141843e08ac76640bf9c425b34b9f401f8772131c1da83b7003e138c1c282b2803f0edc05f80c1077615d4127895d10920504a9d8db12b0a302c1c586db0eca007c0748291046a0d7412283030d5a1f044a582f309950c0e1b5800d057e0c0c3428663026e0ecc05b976b034e0394422873f12ae5672127c83d22f2069c3e080b70d5a123c1278de5000105062e9895d109256140a094ab09650506065814087770edc06080bf001a0afc36580d90cea06eca8583b314ee2574424953b1b625a4436d8765003e05bc2fb93430ac10ede1db83b98fba072a1dbc1cb02fe032c0068577057e00542b58ea705650ed60658576875f04446f29318873f017c76e841b2119073e76d9097086a017cbe19098817f02fc065800d057e13942bb84cb02ae073c259438f8932126c83c81051ef90e3600794168397032c0e540bf819602fa0dfd04d04423b5a065c00d057e06fc06587e6806f1ae4514400d806e138c25d85770566003406584c7070b132ca9684b2852b0444319829487073e1c093909e870301ec8f0436f86de0fd2126d243049a1542058c0b1015a22021b0c4ef0c1901b609d806c86873114b778c7a867b431487490e10bd23f42198cc6f07d50ca621a842f1db50bde76f90990862428a168d12b21fa10a489242bb85a2304a158c7270f7a1c2213bc11109a607c60f882771d0e10d46b84277886210bc6bc41f184ee35d20d0c3751ba9058e55880fd152d043653e8a7b15225ab454740f78ba20682078c23d1d3e0a2a05fc5a90b7a1412006c0cb017e0eec3f382bf001a066c0788da3009a030426384e70bba16ec07b82b31a4e16d42b584b7080103c61dd83ef062200340f880c0817f0eec1f7800d01e202fc22f40f18492030462b8574801b058c086800d01e21f9a149cafd15ea0a4c576400d8562003402642b1819615fc2728535096633ac2bb400d8fba15fc198833d0196003415d8343065250a415842bb8a46209c15d42b185ee209c158434381961f74198833d001a15fc46f433d8fba1392198c7dd09ca1f7468d80cb0a6a15f42bf882709650ca657a874909f10c9606482e0816702cc23d4323ad421b7c497431d9e7241c40928f7c86230004188845e862f1ed42ef85b4862318c4271430f8a0e124a186c5b927910c2e24289ae86071c9c12984b886033ecc3d08fb085d3518456b407780ee029a16bc65906450a7616b908c850f1d2c69b427dab7a52d20bbc13500ad00662ff81770032486a132c11104ca123a13dc6f9068109de74184331d1d099644086a32455096e789841b22290956a6393ef291e207a10ad3ef298e1f620f6c5d5270a356430641cf8ba6073a059c0b30b690796213843122010786504816919b63f420e7c32b2ce505de30083d908d1015e02b9083212e109c76e4167a03227ea086c10d0a69057e33b8d810771042e06580c11c6e032c0bb81670e1603042dc85df0f6a066c085812d0b02139c91691f708ca096c50a91fd0d36057c0b2921b07d9042e0bb828702ce032c0e181cf0a52043c085908a839f2df45d8898316ad05de0e080ca82cf032c0e080c1039e33f40e781770182032c0b3870b0bbe0e6c08581e107da389c26183d927a5078698690352ca201249c3940a839f17cc0654177819603043858176831b133c52c41778be616acb4785ab1e4611940b385df0736063433b861502ee0614b2884c307d905de33b85df073658340bb418d8b563c8c23285df0736256c562802b261a01ec0bbc3ed1cc2130a0b3c5df0f6a066c2c0922d03c207040bb8ac513c9032e2ef87b50336030425980cb014e1d5c3f4802502ce48b41b384650996096c31784e70b761d2c8d7832729ea25440a988032cde147c27b8dd282cf032c0b1c0a70eae14d41f7810dadde138a065c97d019614d4063856b096606fc2bf8f2b09c9032e060897d018e15ac0df857f09ca0ddc06585250745032e1b380ca821722b49f79286811b071c026c04d0fc20092026c025014e070c0268af3011a2ca43ef829f0216071452c410babea041e13d8b40811b00941858025009a2eac04680a7233a252c4aa916510863674aa88b6b002a2962046c1c315e617340538b4100ee1f7c14f89e30386071435e40778fbe12ba026c0a7004a013403b81c306161adc36f92c71c1a291a03bc1c50049))) (q (ReplayFast.packedGroup 6 0x7362ea800c838b160400641c38b0e00320e0c585001906ce2db800c83471f6c00641858bae00320bcc5d90019059e3f0800c827f1f7c00640fb8386003206ac5f1001903262dc800c8163009c053402f805e420c2168edc805f10d42148ed6804f003401381c5019200bc27b8b87038205e2017c027005e02c40fd8bb08163003406480b1038a009c01780d516fa12d40068e87049203042dc870b0be6448435b856d0aaa44a44ea8b7f17020d44723815311f2139c31d852081ab0324013802f01fe426425a8ca315e5032600680b10182071401380fb096a2df45d88b2901fe2bcc1bc8c4f16ae032406a8b4124b240fc44c81cd0be60b9207dc02701f613dc2b98b1881f700bc84c40f786f217446bd80f70426588a058c2870019009e00681c50382032c09f81850162055c01380fa8163032c0608cfd001a032c0e281c1027e0614017816706f202c45d4903f1761059e5718afd0cf63a8c851853915e902c600680cb038a070409f870b030a02c409085d10346032411e91810e3a0a2c07481668347272c1bc898503460e920c2c00d01822bb45be802719fa0a7c5bf8b872dde52d45a8894b019245b492d8b3a827f003406581c1038a02c401780c103ee04d40998c3103662df45848b2304d204fc82986d713762cec24e80d118ea06145bf8b870cf61adc0ad871683670034060802f016207140e080cb03ee04d46188133012e1c2c11990531c420c842ce81b3067e08d44ff8ae4846b0e9c44b916d11320de411a815b039908d606080d1051e1f443de816f1f9240f417841b3801a071405880c1005e070406581f7026a30c41198e210642055c0d98969056d08ce5718ca3160107de1d78b0901820ebc3738ae304662c02058c00d0be602c20ccc71d068205c2058c1990162003401781c5065a0cfc0b841e18a060032058c00d033202c404a81e1036624a42eb955283c30034060802f0332094c0588133038a1c2c1c8821119161f9400685d71be6521c3754199801a02c404a8097005e03042dc870b0cd2470cb2980d1005606640e4861925fd066605880952ca6025c06091c301a200ac153819d002a0a14140866907a227640aa8369033204d40044199801a067438591cb0f0a13c4b7b85d7001a03040e0802f126e0b3cbea924516662e1c0bccca315f9002600686690b72002439b80e48163003401780c10b7204441f683d307a20cec33793a30102381450580b102f20d14b294179801a16e43bd80e50d4e0c2c24840b1801a4e8c19d802f018216e4129848708fa04dc81c901b036637cc8f9402f801a03042dc870b046a19740bc80d9005e1bfc9078736805f003401781790162030406c872f0e16175c1cc962682f3003411a80b1005e03043858179051206642eb8a3d0262123c1e89626833300340bc82350cba03042dc870b0dfe483c3538131092105e6006870b0182032c05882350bde071401780d1018e51fc11b8407087a04dc0e580d720820e643e89441283e3f7c0bc83fd0ab607f40b794cf1ab20cb419f96552e8207840fb81990a1e2b8a0bcc0c10e1610f40e59441283e0e64203942b27461b740ae9699056a1ef4ba0827b04d205040bc4237846a02c406580c10e1649cc1e8863304a108d600680c1005e032c0588235046e0914143c1c50e161f92122c00d0bde0a3c33185b924860e64a8a829106c60914915825107a2112c289847f026d0946bec8450846f003411a81c50162032c01780c701821c2c074813308a20f4412793792486055c11b80fb15d908de8b4958522de08da127c5ef001908d600681c5016200bc06085b90e16198421e82350baa0ff412781311bc6220424785b10c6609343f2424f805e198411a828f049e0a7c6f99384849f00340e2870b0f8a1f9211bc00d038a1b7c1288b7c846b4ea49d1828e805f0034385802f0cba016c06085b90382287c38186a7092202dc06c8235046e2cec573837905b108de09f837722a20e9209fcaed2c662c8a017c02f01631c2c34c405b838a0032017c00d0be600340e280c103820484017909d046e2df45d88b4106ee33f481f8ba8805f093c85380c108d61c2c090802f016e036409a8131046a3b8c7c2805b0936424c21e9087006a562440791eb1c260f2c1e490b90c5213d498590b4805f00342f790a7018206cc0e081c502423d140589093050e112c1e781371dc604fc030802f1f9656244069271259642ec6b290b909fe2d0c57a8b7f09520732143c00d1102123c23186330dd60cb419f907881630034203843d026e02c403d811e849f1c3c00681c1038a048411b8b7d16820ddcbe442378dc6261459d82fd15cd08d659482371681086e24c865306dd06665948b7d17622bcc0cc8b5683df00342dc865d143e450c38141cb801a16e432e81c8836700340ab81c50382072c0f78af30ba606ca0f7c25d0b9e219a0e5c00d038a2d048ad8b3a83672d044338b7c8363271400640ff8382003207dd15b15e5032e2f9800c813b01d4a15408f801a17cc1f640259cc2003200fc1332e7d0036006801f097212cc0e5809d09c646bc4a5916d004a0304065857709a20afcb7783dd0a6a131c69384e709ee0acc2e8925b0ad600542658299064e0dfc4468287036206cc11a856302de03a404794ae813b007c3f180250bb612cc00f84b908be19ec04e80fb0672) (q (ReplayFast.packedGroup 6 0x5c5412f8e0b022f0db411e825f000a4774356838b2346024a087c05b023503e60648667039103863698a7480cb2fdc0e3405397020b3c5c3403987a2123a018c0ff01621afc01880d9040e463c11f80e1026d00c68208de5091d008e01180390836107c06591228047008c01c910f086200c201ec2630c0a292a01cc0231e0a3c2c20b80318196096a011c023019600c4785842b224500c61e281e505b5008e01c90ad26864c1401c8053220a418ca298ffb00ca3f4c018813b01f2187431a86391c3a40dc15c8221007a07a42f5850110a6065c3838023216d03e6330869680cb00e488291852f86014c87d81e5038a5a62029c0391df64d0c78b403980a63bec01c8f13085e3c2a01cc065038a261c03281c528be3b2c31285491d82151c85b853f039a14a46be86731c6a4d44759930500723b4c6d5802310c221540f482af01f23c7498e831881f31e740bb406588123b4c0518f0b0a223c745128ebb301e065c9f78ec1216e3c6c17a879d04e2127468082551999014e0298433086a448c21980f90a5207142a3854928be42dc80290232f6a4c1402e8625045e419c17a802310c2219442a92df03d2563c0be82af1faa04e403240f98812419c051851122622894c07819727de3e9c80290b7225e09c417a879d169609545ba40a3880a100c2ff827880a710cc87d404f8182093c027811700924e4c02d80ff0192014c9ff810f0016028c05881a30e4e1ab423e9507011216d427481df053e12c407c832125e60a7c147867104ba1d941d040f9822e013c02493930162068c07f80a30016043c39386ad011211f40299507053e14242fb805b27fe4bcc14782eb05e24364b9a835b1681028e08b804f27321b6c027813500b603fc064805327fe045c024807100e602c40d187210922118c051833f0f2a0cb405480f90e863cd42e0828a81f31c241be85ff07ca09741d182e51131028e027813501921c8424884630376068c08b80492726016c07f805327fe043c15982b10f7a0c6c2ff832103e20f941b980f901460bc42e0905318422f4c6119429184d0ace39081a30db6013c09a805b00a64ffc08b93b90e7615143a18f35257e1704190828b1646312c14f428b994232547228cac85130e440f941f186823d7c19f410f8e02045c02780ff00924bcc02980b1034604cc147829f021e2d145d581db9d4e2bda087c04f022e02c409981a3053e0124979828f01fe014c9fe81db0aaa2d2c57e8bb10dda03f40878f9e83b7013c08b804925e604cc147805327fa5cd42d08b4080bf04cc1474053809e045c0e680531bc2150c07f91b909ce0b4c005828105660efcbc8846303b5014e08b804f009207c4144813500a60f94a8385ff03764bbc02f4053839a045c02781f10512002c06491b909ce0b4c2da893708c602c43938053051606c20f8c1cd022e013c02481f12372027a159c1cd237201240cf80eb1f92480a0f8c04f022e01240f383e518b617fc02f41e789ce5e1a02fd3df0509013e08b805f026e0b549aa804f05ae11fc0f3945f09820f94bb485ff0c020fb40f8921b260a100cb4c807f00161544058805b03460ac419f81732e7e0aca16bc011282e0fb20e7c39f039d079e16b811700be04dc9aa81e707da4fbc16f41e7822e017c31b85e705e6079c14742f3822e017c09b804f282e179c06c82d70c6e03fc02d81e705e65cd405881a3053e09745a28b1d01562b9a179c05f026e045c027941701b203fc02d80b105e3068c14f825d05d615545d58de716890b5e08b805f026e073427382d70c6e50541df42eb97622ccc57e89f716950b5e00583ed03e24d44008405f822e04c402f947d00f6001c0089185144a073400582d7245a11f416fc72701610b5e02f807b230a51f416b80ff00b602c439386ad01ee15b45c38afd06f25f2207bc0f716fd076e32f81da85b32e0457b8bb52452056c424405f80be0b5e76e909705ae10cc03d918505ed08d64c6823485af423420d909685ab06cc064946a82ef1cac16b4117816205dc08b82b5892e030208bc2bd022201d4099813501fe016c06081a303ee123c98293df0a1a52749eb82eb0b56169423286ad0ab609740a29733022e0ad4b9a8b430e922d2a0a2c0c923fa47040a2802a822f044415e93df2e660ad407b84ff13a903de5dd8af501ee2ea2078d30501e100be3889086803300bc84290a308563b7a008c011071a4612008c1170872002c27381cd036607c42da801907c634740078010822f246c1ef811707c217fc0e983ec85a307340d991f683ab1af40ea42cf8eda0a7a15fd069226a09c47d64283957e2982139c0e506a609ca01dc1cd0b56555c353803b0ab1099e26d817b8d165a1a008c1b3050607c4008817a812302441808f8c840b12d425b8a6082c70cdc0b1826701761e9c102419f8192067c8da42b7834229b215ac2d10b8610bc212910285670b8c1a140eb850e03ac11a410d821a299a153c1cd2b81089e1139098853b19acb998172801b0d8400642999c92003214bc30d001901de03b800c84cb099400641ed83da0032145c32f00190a26285800c850f5f7400642858c1a0032141c55f00190a062c1800c82d705ac006426986760032128d3d300190926397800c848b0a0c0064237852e003211ac8c3001908ce4a7800c842730ec00641fb942a00320fbc8810019) (ReplayFast.packedGroup 6 0x28ec088965f0a5211942d8926f08d637cc3f282e901f60054b85917727b60f1c016802f1e963e3c0928a611556053a017c0ed014a00bc05340ed9ca62eea052c0a509fa13ec7e6402f805e4212045c661087a058a010c05100ae008421e84968043014402b808b07a2024c1fd866f0041024e06480e508c614aa010c057011608b40028d5f079e0f4402880212a162af408c402180ae059c045822d000a3b0c1a097831abe0f3c1e8875907a6077c33583ff01260084279893702f234440f892932871024e76197831abe00ac049824f126d024e19f814d029235ac13d408b80ae059c0288005091e1b1c3bd81df2ee2052c1fd866b03ee119403b870b08d6110c71086d7067e0d0404581c7072607c43f689bb093a3d1484390af024a154a045d0530c8e1c2c0908c75095a136c049826711ae5ccc842891d211218943d4858880a303b4065805101ea022c02b811107a2121c3938353266a0eba028c057000a03d40c680510162015c07a800502120634088847f07a232fc0c780c9263209a49d1866f266a282c445903914e6071a0c6c43f0886010c09a84de821303b4084405183820142084c0f5000a315207ac08b000a015c2038661087a04240df86350c661a3c14c825108ca016c07d83b301ba0e04b2c8e67014e1adc52580f5031906fe06481be8213015c21e8661011600140648109037f03948a186c10d250426220843d080e1a3c084956b01625e7a084c4410c6a18cc347843d04a23f7c10184070282119430e810903f20cfa084c52908d600b4000975f156a06fc27d81090795080e23293a3270a4cd451d81f901ae1f9416281c683f307f43f2408b800a015c06480db01a6022c0fc866108823d1c1288fdf228616cc2d880e50d1e080c9d18081270a4cd4a3881fd05c21f92101c4411fbe101c10182170766050210bc68f01a6036c3f281fd067e0502101c68f01b201343f2815f038d07e606c81f900ea579a0fcc08b0297032c088408b8192015c06d80d3045a10ec1e8843d08fe007c0028051a7464c6200fc1cd2cf20ff40aa8ce8800b015c064800500a20f4c6f2808b08fe034c00f81cd07fa33a200fc0511bca022c12b80d9090e015c10b801f107e0f4c1e881f9000a080c13893a90296059c25f813f0e09080e33382528297019419f408b80a2379402b83d1023e0fec1ff808a823f03240728f472fd1022e0288057042e007c1e9822d23f250ac55b8d2d1bca20fc16582c107a6032404581bb279200ac1d98151023e071c0db8330823f03249e480ff026e46dc08f408b9bca20fc00289e704b21b2c058808b07120192045c3a9067d014602b8217003e052c2ff83fb07fe014410186ad1472022c0fb85ab08ca032c08880470132522463a96cd01fe0a8c0a889e7060a064a101c48f0196080a0a5c0570296085c072863f091e032c13a8202829703240a542178192198421e863901ca052e2319143147207da00fc05701960a0c0a5801f042e10fc33a80b0829737940a58110803f0a0c02b80d9040e09247a3877b0cde007c14742838516032c141428b80ea2162141c11103f25cfa138c0e5140a07d202bc0cb009e0284138811104e2101c065805684e34d0c13842798196013a139ca19038d09c611680cb028d0986116931884a71c9c12980a6848f18f43bd4147828e0bda116c07527c1001e0ce80070d060982106c15507a2002a101d3730221063e0c78001045608b476f418f80025b3c76a416b88a2087a0a3c3291dba10cc84b4119819205548fc80e50036118cb0b410da11e14bc7f540ef89e6067a05ec4f70aaa0afa048c6032d0101de5d8816716fa01dc06581a3017a03fc09680c117660244101951c817b2eac5798221176501de065816700ee02f402781c6817b03bc05e4077817a01dc077cd27018101de06580d5017a139c03b81a3028e14cc07780c105ca185a077cd03188e31da05ec077034602465d48bb30e925d9a03bc16716f901b60b880a680d740ec3f2403f9fea434486e90cb21be01ac388803e80bb07340e0805d088a155c2ae80fb041901760e081cd02ce04fc02d805d08a208cc2ab855d0c6e13bc276875901f621040c792e700fa0f9c0368c6f048e05fc35e9169148d01b60b3813f090e01b40bf86bd22d21312036c2bb048e17b404880ef023101760b58167027e1c148f9843d0382073429480fb017a555c2ad810d00ee1af47c88faf1d7a3ee47b782ed1ec61e9c02e806c821b079c02581f7018102f607d83fd087a02f40d992032ae902f607d83fd04c2059c09f870523e6198421e80c124064b9c0c792050042058c06e918705f602f479b81412d9202140868383077a01dc75e4163927e123a08cc70502320cdc14182dd0ede058c5f3426389da09ca12fc1c505a10046088801107d9043e34c810e84b71a64a1986dd18d102d609a81330169095624e8f88847f12642508f8a84772d442368b22845f077c13942218b9a1db41c38517294a5f04728895d12c620f44d0884f0d1107a61bc903f0559079606484908393073411d419795ea29bc15b8a74831b0e0c772417d82aa067a0bbc64123d90586102818d014d04ee0bc81bc827313cc9a8410f838a0442049c1b302c2264203cc10f02720db402d838b00f208f4b1e809328825b52049c23d0716024ca208e9282730db4087805b047a)))) (q (q (ReplayFast.packedGroup 6 0x240e690390e465d1c13880df005e00ac1a0871d00b20504bde80bb00d900260658003000a0fb4346816b0c6e024c23f83d3004a0024ba3802f81ca077c0648723049e1aac13889072f0e5d02004c003000a032c1f6816b0c6e0f4c7a080070e3a0d040d1868d0f22024c23f822f00ee00240a095990152027a004c003000a032c0b583d31e82001c38e834103460fb434687910c6e024c23f822f025a02a4acc8140800f059c02680090006032c002816b07a6001c31b802f01f60ecc9bc8c692bca05046f280792562419402e4009800e059c34c4007800600140474001807e00d40018005001200040228211041e001c0578065014d0006001800508d600e4334820f000e02bc01c810518d204ac22380011d6a08ac838906f20da05ec06740af868e27640c74065825624fc733800104565a54838404587225cfc0a086f5051a18e432f8356801300fc01a8003000a11ac00480652e7e42a40a086390d26182432f80c7054248d41d58393008a048409381af014d011600180652152002401f800508d602bc022822501e9031e0a0973f0e3a5b4c06180afa0de018403640658006001403295e50c6e032c0b5406da0de41c410d907880cb002401f80350006001423583471382063c03286cf00c2029c0b8875d0462039c094821b215d01966f2883f04ae03640324009800600140128c6900724dec10981c1238615ec939800900360d1c43a8138807f000c002803f008a01ac0658c6880d73b8c76d84991db101165d8833516f900fe0018ed480735cfca3b8140806b0cb401c8003000a11ac76a906f20e2018401a90790932194c1b780c30176029c0b8870f2d8241dc51c8140806b41c4002906f00063b542358c69038200fc223804520da187431c9357006a0f2c0a0907d114a0e3c32b92711cb900fe76a806120e2063cb9f90751dde0e3c17785c480730cb400180051daa41bc838803920f24deca7892732e7d00e6030846b0932194c1b7812716d62ec41fc8b408007032c01f800300724f1c0bc806b037a0e4c97d834b06aa03ec76780a1000a02bc036833f089e0f3c949958d107e3882057c003007200fc9e3806b12b603ec3f2406b80720284002943326960f4c24781f70b5601ac0e081b1089e197c031893e80d700e40508003007e50cc1e9934b03ee118c24780fb000a57fc065844f00c6287c31988cd0fc900e607f8003807e0014045806b034601b400180bf0072016c03b815704ba0a4c75385a7169500e601c806b0006068c01f80ae817f070c2cd40af80ee027e0ab81db1689000e065803900d604b47678191007e4f1c0d18005000653240ea40038072022c002806b00da426c9ed844f1d9e064401f93c700ee04b404f8de50006414c36b810d044603d204fc06b0072022c0368167025a001484d93db089e0f3c163803f0346281407286710eca1af414f8e51052501b6052806280d700e4058808c80af42748579093062a3e1201cc00500ae0294065806b00c601b4319803901333f7c9a5828480db00bc9bc934b26ee07da031c68d0d1e06fa02bc0cb007e0014035844f2136015c1e783d10766059c09f805b0e0a1d649ed94330aba1d9404c806d014e089c25e814f00c62ec204cc17f14b2291ca568a4c80d7013c0504057800a113c84d83d10132015c099809500d6379409083cf007e027c2d584ef03ce06ec05a86a501ca02fc2ae80c7187e470c1e38f3703321c7405740c78ce21c848e940bf8cda2504ba080be813f073414281b1043a0b34710406b823e05b430481b10eea1f9433285f680af0264002844f07a2426ca19855d050a06ec02b86cb00d5015e002909b27b600fc9e38057089d026609a81c680af379435e89ba807f03b404c803f089209e201fc03f01da026408480f9009e0f441a9833f0266049201fc0ed013204243a18de50e160344063812101f20124002805708d638841e38073013e00ac22483cf07a2136c1a988d50e4e1d6490e81df0cda08440b9832d0292064c01f80a90ac9052627781ec824b0a3c1c884a4821302c404cc0ed0092001405093db0132592422483d1051e01c41a98607024a04b4084830e824b0a3c1e8860706a600142ae81f307222562084c2892bb903e602d838b01da012400280a127b60264b24844907a2059c14780710c0e07cc2ae804c81eb413c24c9058817f0d0405f40ed800a015c04580cb089d015e02b80a58896022e13c80a080af01440228057051e1a14331839102b1015e3c081f70b56118c072865f270211340d88133025a1fb418740518c66123c3c0937300e60a3c9da80710c660944226868f012a00ec3be830f025901161a98607039500be9bc855c80430004bbc831304563b642978ebe802b0a3c1c8828d06ba090c8d881d0800b015c00a83d100a200840458005019200bc07284630922091c1168c5504c24e8c9c28df30fc900be02b866f002a08b402880210116001498c401580ae0144010808b000a0054333866f1c4207dc2d285ff08c60ecc6f6802d8dd60cfa00bd4ff074d005602b805103ee123c010808b000a3d1c31d8015002e110c98c401783ee11942d5811125fe38841d987e5067e0d040fe8cdd012e071a00ac1f708ca16ac24793a3270a4cd40e0965f022228ec00a80f9041604fc0fe8173008a0b8c00b871d1a721eda00ac1f70382) (q (ReplayFast.packedGroup 6 0x2606081a3053e11ac004870b00b6015c5848995000201dc39485cf298203cc376895d1cd636f441e917903fe08e409e405780ae496202dc0c103460a7c23580090e162c0c59d8001066a3a8c1bd950100ee1ca446f9153112e1d1c8b2837b0b9e1f340eb8e4a80af225c8b2805680b3000c0d984e707a9015ea60807680ab05e40cf82f8808b1c8c9a180448013000c5298a49149a298c03b8335129a225c8b294c10011014e02a8167034601dc14f825d00a6015c19a96d11bce2b9a02bcafd1d4e2d2a02ac0030d79014e14f8ae31d4e2c0a027c00314c5012eb3080c3149500d6001811a8067541c1a881d280631adc591402180064c2200ac003038d001600180e32f3e07040e68039126a139c012860f1e460fec0be40038182000c02d80ff15da0014001805b01622e040d1815704422e1a002c0050d5a09e40e681c10f82252c8b680150162068c0ab8e0d08e6561424f8076802b000c02d80ff15d9000e00181a30161000e00286ad0112032402d80ff04f202c40ab824f0e4a032c00a8031004200cc04b800303ee55642d581df1b820d1444b832d1335000e13c80b101fe005403b80050d5a10fc001847922bd00ce00286ad011209e40889679041a02e2018c0cb000a04d408a4021819602c400287250e421b2c13c8031079e02fc08893a300be0082018c0ff0162032c00a80050d96055c01880770b2e3a9c2d380ab166500c60ab837b176a40fc5e1402181fe02c4010815700ee0bac110809e801b03249e484911f920d943c79556800b016c07f82790162068c0ab800d0e4e032c00a8077070e0014225843d000611e40188137037603a47288765036200d2018c0b10346055c03b80ff002a000c23c883b0095001601880ff01620034065801504f2068c0ab872700ee3a9c1c3805b091e018c09a813101ae05ac002828f1686097481f8b4a806309e4058800d0e4e032c127952f00664b4414c83cf140216ac03187550e66284c0b2855b2ad500360588279001a070c01983cf0e460442006c6db04f202c40d18157019203fc065801522d23424a9d80e902de257441e9179009604dc9e4848f037601dc63a843f1d4e00342cb8001055605440188168809702dc0d34027af1a5184146401da91637940b54003a11602c406081a300b6055c0018077003a1c741a08be30d7e408c11d8133047e391200ec01d0162068c0ab80cb01fe00541c3805b2116009c25095851ca245b401ad47500a5009e05880cb01fe00540d1815722d2000c05880cb01fe005400e80e901fa009c06080330162068c0ab953b12ba45e441e8d0902de00c2019c279012a0772018c0b104f2068c06085970096000406882a518ea13c40a881530349009e058802702421c943908056803b09e40018097012a02c40d181570196030407f80150192422c9b9813300ee00742508d0902de0a142ae800d0b56079c0dd816d016a12346f2974101d6250200ec00302663dfa001c0b10196030407f801504f2068c0ab80c900b6000c8458f0707da009439287231e1a007403b84a11ca23ae43b2813126ee124200ec5d300ee128416c852d0a5e410a001c0cb212e02c4060808301960fb4391807704f2059c0d1815701fe00542e98387004a000c845801d200e12840da884f12c61f2c3b284ab0eda157416c401d8162020c06583ed0e4a00748458121060e00c4bda8e4d04960162018c031018100768388083011e032c06080b100b609e438e832d05421a3c00e8083004a068c0b580ff07a6316cba681772e8e1cd40d88597215208ac03e8e29147e00a200ecfe700070074058805b04f205bc8458061010638ac8388e2901960fb40b5909706921c8c196909d0ca6000c1fb90231176205c732400384f202c434681a302ae030431c883f00aa379401a829b00062eac3768b44803b020c13c80330052032c13c80c1004a0fb40b5909700b603fca2b801d1f8a427c27f80f68067422c0308279010604840f180332b122034938804f2142016c02c833f0612393202cc0b10346055c190805b01fe2b8c5688b08809f14dc32b83f680972d0ca5a8b4a808b01dc02290c9047e435a022c26f04aa433201fc111013a113a01cc04b2f620372017c0cb05790086065801580b62bb4004801515ea2bf41bd8827066a2b8a00ac04f19fa0302004c1a3053d001e0c781410cc605ac31b86970e46059c10c8889072201dc010812d01fe2b4c003871d26d60f5c01497791aca08ac07b8bc30e923b92003d07120de0e3c0a04005819209a49d193851c0a0d12001c0c9039a0d12000c0050006032c0038009005e00940b583ed0c6e0f4c01f812118d21a4caf28001208e00e4848833f008a379402c801502361af447d4059867e05e41c981f10c2a06040c580ee808b0cfc0648fb707262fdc0dc81f0807f0024058802c806b036408f402d800e002452c802d14a6456c530402d853e000c0658005005e0fb40b586370012001c0c28c690d260004304802c805f002434c80050006032c12040098196000c002816b07da0024017865f0e4a00d40e740398682382c0a04035846606c4bbf81ba805f0fb49a0816a8013000c065800507da05ac31b868d07a6077c04980e5001203fc3918a0501be0372004c003019600141f6868d02d618dc049847f045e055407281df07a6009400380c908d6) (ReplayFast.packedGroup 6 0x7c03b839d00e200ac24781f706b200ec9c4818b10b640343d5402b81b6034c01582c32b9101c6003824926f6036c0698515145100de127801f019601943da8071033e0224943807f2076092436680db006e0b0c73b407f849e0e6c719815f2c1e05ac031804126e60922038c01f00ca3f7c366807e803f01941e88071003e01fe03f804ba50e022200fc01f08fa0194064804b011101c6001807700ca007c23e839d019201c402581c680e3000c1e880650122181c11e80cb0fae1f4400f86c50b5e1cd4276885b14ba2aac0ae8071272a135a048c0070006019406587d1003e11f436280c90e064e2450f866708ae01c49f3811b0aba13cc02540818dd601ee03b800300f501fe81d9536803f093c00183d100ca01dc00f8a050dd601ee52d8a630342294201bc02b1d5202b414b401f87a60f44065806501921f4401b86110c121a9c90b811f01a600ac00f8089009657842794073800601cc03b401f800e093c001807700ca0f4408f80d307a6032c1ce80c9087e4cf400f807f010229740af811906be0c7c0cb80738b2607a419b4037800e000c03287d707a601cc3338703006e02441c0807b12da0792048c00700e601941e987d70cce1c0c11e8ea907fa057201bc15f0a2a00da039c007049e000c03280cb0fae0f4c03880890a2a1c0cb07964907d901c6001806501961f5c3e883d307a201dc1ce8ea900ba01cc0388715065a07c42ae80a914b9023e0018a4c8113000c042d39b00ed019603b800700062984032829e8107000c94a407d8006296203cc24f019207dc0f285b509da091a03bc00314a604fc0018a63009a001c00180fb14c20a7c5238a592a2625748bc823700df000c4fc406d8006046c35e8fb480d7000c523406980060382033c007000629845268a4b06ee5f2a032d15b14b1018e037807102750186065850c80bf01c40a2405d800e31a202dc007052901562738054807308d401c4059800e597202bc0072d91014e22782bc8097066c18b404583662212020c0070d2500f60038090807307141434029800e1a62013c1b30a39007606481748023032c84b400d8a3a091427596b8800f059c003400996022c64b598b10800f000c0e3800302f2066c00380110012032c00680c10bee1b2c1038daf15b21bdc6d1804101a6137c30a83d126a2016c00e400d801a030200ec009072e00a2006c00d019600241cb801d004e00a609d811300524e8c8fd86fc804f032c00481b7030e00a49d180268053000c003801127a20fb2013c18728560a3a00ec00300220b1c096800700120cfc1968041003a06dcaff8cc107da04440fa9385079e015a00ec0030012004402081a30f2a0cb419f812d072e001c135870b027602a49c293a90c8e182c00080671ff241848758f5121b601a410481030e0e431c48b83cf053a10da006c00301aa032c004839702f2001c00881a30a5200347678eab00b2568400e833f065a03046188027027629cc44f909b009206541fd848d0e42555c9fc8e212dc63cdc042833c804f000c0658007002200240db9433213601249c2848f0e420a3a00ec003001a05e406580591d56035400380112b4a062cb24909b0182000cb248049091a065402e955712820aa2006c0c1000e032c0888de5002259e40bc819b00120f4410683d30172016c9a8800d067e0cb4001804a800f000c00880090d1a1a3c0aa8007088210f4222801d00f60bfc8ea81cd0e461c9402d8015072e009c9c293f9239a0d741a780d50166010413240278012001c00e82ff00221a3c346872500b6073421e84410316156c3c380630181007600880070882002400a8445072e04ec36e95a5270a2b3a003c003038e000c0228725000e59240ca80c0800f000c03b80110e461c9400383410012066c347868d02aa0cfc8cd80cb003a0114013802900d606dc06a80c106ca04b42d18129069100a60018a4b007a189c24c85ad0051009e00187812c8e05aa003c0cb01820024022802704fe5b043928723072e05e40cd80110d1e1a34064944b036e0394721834d0a26001c103878108fe05aa003c00300221a3c34687250e460024022802704fe512c07296c1036e066c1cb8e43069a1e1c0968733283e044c03b801d06e20b8cb058039000e2c0485286270c0a14bc24c8fee804f000c391804500120e5c0bc80110d1e1a340d191cd051a00741ab8027036e0ccc3c98795015204b2013c0090e3a0cb47578026808b032c02280a500120e5c09d934b0569011600483970276066c0b5805300fa4c9c51f920700120e5c09d80110d1e1a340d4805f0c561c74022405f8012316c391804505223cdc38e40538e460a3c00440118006002405080cb038e0e5c008805f02d618dc9a0860b0cc604040018009019600440e3839700be02840b581b702260184096865f0cc6014c37e832d0151018631b87250392157432f805a80bf514c8c2807b0275004600180cb038e00241cb80a107da0044982805f00c20b9c0db860b0cd6526c0298001053a2c62030c003038e00241cb80a101960fb402f801100164c14088813b2b4a060c0c4854f00aa0cfc949921b28be5ccc171829d04520d0a02fd48f144a04ea02ec0030142132403a83fb2bce077c247405b8b56098a02bc00303463b0c164858c80a70cfc1c981f08013014c07d81a3053e00245c380571695))) (q (ReplayFast.packedGroup 6 0xa4007801301f62bcc00c84f70092001c09f829f0dbe464c1e18ae50d5a477400e806c805f03ec0078013005e010c00c84f715c600a40238ede805f004c00380c10032013407d8d27005a2bd457296ef15d2045c01a4007802603ec060801915e6008400385b3005e2bd4018883725a100c6007801909ee00a47434007802603ec0038af5005f02dc13e800e800f03040268d27009a139c06080c900a2001c23f8056802700c400c8013005d0186007804909ee032c890405f8f3e427a017c02f00b72ca40168018805f00bc0184033801e01242fa403183560052017c019027e0a7c0198106802f00645918031005d003e00b80fb170e2ec400c80c1001e1ed400b810b177600b4b778b3316c2016c01f805f074a5f2444b88990d5a031441e845b034e02dc0f2405f802e066c1bb83751696466c5ba405b802e5bbc5b08cdd16ea0dd48dd874103b2000458c400f802e03ec00740598f6a006a004c2010aba00fa002c0090009015e1278476800f001c08740038006001c0b04053849e067a028c00304bd013e18e80048097000c0464049899e0012023c08700090116003937a8087000c5534041800e4e2201fc003025900ee8a58004806f000caff4033abea0012017d411000900b67988004804f4af4002402581e60012011c1230009008625e8004803b001c382401b800e1f9200cc007014d005e00380a7002a2bf45d88013800a04fc08e829e801f2e1c5d8915b053d001600280c0801b181c0f04005809e001c0018017064229840068065001e292c35b8005079e004c03e807b00360b1452d806f14ba56fc3a48083016e007200bc007000629840068a4b13fe01da009c0070006298403b800d1496328c03540058196003c006801704ca004c00c80052cdd006600180130196019403b839d0032094403d878d2aae062c0e34019849e000c0658077073a0084032800d002e099405b801302d6044452587b501921ab43198a3d10e2093404740178006004c065806500ee0e7400c8023091e07dc35681c7002e1e340c59556802f000c03b839d201a005a011c00300ee0034032839d0086008c23280dc8047093c00180210f6a03242da854f038e04bc4ad40198196003c009800d089e009402c80988027093c032800f0196004c00c844f00360e64b078022804b123c0f581f680470144020401b801a019c03b4019800e000c00980cb001e003404e844525fe0d441f540138006003c065800d04ca5e7cab5400f8196004c00d801f001e0064be1821e803f000c003825f021d006e065801300ee0e74032800707b61a6400f81468027001c04580cb0d320fb400180070026022c0068a4b14c21adc01980228027001c04580cb0049003e00393ff01961a6415e400d849e000c007800d00ca006c0098077073a009c0168df3005e4f7c03a949d2e661f6404d9387201a011ca1c87aa805f001c01380cb001a0092016c01b001a0182013c01b00260034051800f00ca37cc009807a801f001c032800d0036004c3eb93d7001e009c1f280f126f5009e003801b019600349eb8075004b1a64088401b800e003434c80cb07da0194006801b009201dc1ce801e803700340174013801a00a4127800300ee0e740658065001a004c00d802507da4c14512815f042a4fbc1ca8399004e45b444b900d074d009e003800314ba032c5308069017a2a72012c007000629740658a6127fe00bc1ed92690402120410284f715a9006e1278003046630049eb80248027093c00680650f6a032c03b839d00261ccc014801b0f123d1c6a8801f04ed006e0068029298e00bc1ed8065019601dc1ce801f07d9004e003800d00ca032c34c87d50fa2281400983db07b21c6c00d401f800659440e3401b80060fb4416965123fe1af40664013849e07ec10a8052801b093c03280cb00ee0e7400983cf0036003400f87d51c66583c911879709d2009a00fc00300260f3c065806500ee0e7400f8299004e1b342748359004b4a1c0e3401f80ca012c0658013079e006ca3f803e801b00341278395079e28143ec8d4f0dd61e2c7198f470c6a0a62006c003000e00841e787b50192071c0af8025089e07bc8cd80570019006e001801300ca01dc1ce801b06ce071a00dc00300ee0e740e38003049e001c03b839d00ca004c806965f2cde10843da80cb004248b4273819f079e298400d87d10076278402f805b1aa1006e27392872076011431a870c80270194009801b1be601ea00dc01b049e01940098a050492020200dc24f003e006c0ce80650f6a032c016860b09e247e49a8803d00a500b6127800300ca297400f819d0f6a032401680370b6a116c0018a85150e2a3c2e48474806f093c0018a5d002628140328077073a018c2ff86eb006e0e641cd8073032d00de127801300ca1f64b07803680c703947a383d11fbd00de00180cb1c664c4c1f540138006007c00d80cb00ca1ed403b839d0fa200dc03f8a5d28560c3c12780070006006ca158013033a018a03fc00304e5018e0a6935104b6014a01bc24f000601943da801f01961f443eb803700ee0e74124811f0c0e583c333970307da000c00994330006256c0e34037800e4e24b7b95af0db1007e001808500ca032c01b87d7003e01fc0af816b089e018c04480db15950226a20848e80ff001c00180cb0336019401b87d70fa2) (q (ReplayFast.packedGroup 4 0x17243b28019027605bc013800b23fe06b45a1400b801e00641368009805a2caa002c00500b5000606580190012008400080108013001c02d8059003600160038013001e001400c8b7d02162ea40d08983207e2dac5ab837723362d02002c19b0025000600780010a52159c0258005053e003c3b690a0800b003c00380030a52016400c819b250e042c0af8ba916fe00240168983036e2cac5ac84e1004a2d0c8cd803700b90006009800b00320a7c943810b000201140208759001e017c8504001801e001c01f80152b4a000c50c8001067e44b2000c03f007a4a1c00c810b07360304000800d00e2001200ac0190216000c06092870f6a28640cd81b70aba555c1538079000200ac0024013800e0052005c0070f8a006a001c029000e005400780070196000c0098019053e13dc019856d00162dfc1918ba88017003c0658003003200cc2aa803f09ee03040cd800b003e0144140847f00aa3c240a1803900463e92009c013001e13dc00c4013801e001c06591210ada155401f8bff0032042c5bf8b6d06560cfc8694007827e004c07d8af300320a7c36f804d000e07042b1801d0e02018200ec019009a001c0e080492139001e009800f018200640268007005e03ec00e813f07662bcc14f804f0042349c84b8af502b61e9c4ae91bc803b) (ReplayFast.packedGroup 2 0x182032c003801b000e004c02c80010032000c1cd87d102160014010800b0f1a1e243c18009140a40ec031824900a602dc06d8a2901d200ea004c007001e006400b8009034200b4590400980120062005c013000e006402c8005004200fc0af800107361f44085800b036e0d22005c013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41193 : (runProg 6 (evenMask 217) (s41193,get4 s41193 0) p41193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h62 h64 h76 h78 h80 h84 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,Z7367,(R u1 Z3 1)⟩,⟨Z953,Z4350,Z953,Z953⟩,⟨Z1811,Z5257,Z1811,Z1811⟩,⟨(R u113 Z2507 113),Z6392,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3570,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1187,(R Z4789 u84 84),Z1187,Z1187⟩,⟨Z1960,(R (R Z5405 u84 84) u124 124),Z1960,Z1960⟩,⟨Z2649,Z6596,Z2649,Z2649⟩⟩,⟨⟨Z323,Z3758,Z7749,Z323⟩,⟨Z1388,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1388,Z1388⟩,⟨Z2156,(R (R Z5684 u103 103) u124 124),Z2156,Z2156⟩,⟨Z2835,Z6849,Z2835,Z2835⟩⟩,⟨⟨Z550,(R (R Z4062 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1566 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2269,Z6018,Z2269,Z2269⟩,⟨Z3024,(R (R Z7111 u24 24) u88 88),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R (R Z7503 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z992,(R Z4558 u103 103),Z992,Z992⟩,⟨Z1828,(R Z5313 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3619,(R (R (R Z7665 u24 24) u88 88) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z4823 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R Z5482 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z3810,(R Z7797 u104 104),Z353⟩,⟨Z1413,(R (R Z4954 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2185,(R Z5767 u103 103),Z2185,Z2185⟩,⟨(R u128 Z2868 128),Z6890,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4084 u12 12) u76 76),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z5024 u12 12) u76 76),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2317 109),Z6084,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,Z7143,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,Z7550,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4706,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5345 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3668,Z7690,(R u14 Z262 14)⟩,⟨Z1335,Z4864,Z1335,Z1335⟩,⟨Z2042,(R Z5551 u103 103),Z2042,Z2042⟩,⟨Z2763,Z6774,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z420 1),Z3857,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z4971 u12 12) u76 76) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2219,(R Z5822 u103 103),Z2219,Z2219⟩,⟨Z2946,(R (R Z6976 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4102 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5043 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7213,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7586,(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),(R (R Z4747 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1894,(R (R Z5379 u84 84) u124 124),Z1894,Z1894⟩,⟨(R u113 Z2604 113),Z6542,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3716,Z7715,Z296⟩,⟨Z1356,(R Z4902 u124 124),Z1356,Z1356⟩,⟨(R u45 Z2095 45),Z5610,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2796,(R (R Z6824 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨(R u93 Z1495 93),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R Z2997 u126 126),Z7034,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4215,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R (R Z5205 u84 84) u124 124),Z1760,Z1760⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨(R u128 Z3310 128),(R (R Z7320 u24 24) u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R Z7375 u104 104),(R u1 Z11 1)⟩,⟨Z959,Z4402,Z959,Z959⟩,⟨Z1815,Z5272,Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3581,(R (R Z7649 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1194,(R Z4793 u84 84),Z1194,Z1194⟩,⟨Z1970,(R Z5411 u84 84),Z1970,Z1970⟩,⟨Z2653,(R Z6608 u104 104),Z2653,Z2653⟩⟩,⟨⟨Z329,Z3763,Z7760,Z329⟩,⟨Z1395,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1395,Z1395⟩,⟨Z2170,(R Z5699 u124 124),Z2170,Z2170⟩,⟨(R Z2839 u103 103),(R Z6857 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z556,(R (R Z4069 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1580 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6038,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3042,Z7119,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R (R Z7507 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z999,(R Z4591 u103 103),Z999,Z999⟩,⟨Z1832,(R Z5320 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R (R Z7670 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z4834,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,(R Z5491 u124 124),Z2002,Z2002⟩,⟨(R u113 Z2726 113),Z6704,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z3821,(R Z7803 u104 104),Z366⟩,⟨Z1418,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1418,Z1418⟩,⟨Z2189,(R Z5780 u124 124),Z2189,Z2189⟩,⟨Z2893,(R (R Z6920 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R Z4088 u12 12) u76 76),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u80 Z1638 80),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2321 109),Z6096,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3066,(R Z7148 u104 104),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z7564,(R u65 Z65 65)⟩,⟨Z1095,(R (R (R Z4735 u12 12) u76 76) u84 84),Z1095,Z1095⟩,⟨Z1859,(R (R Z5355 u84 84) u103 103),Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6502 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z266,Z3679,(R Z7697 u104 104),Z266⟩,⟨Z1343,Z4869,Z1343,Z1343⟩,⟨Z2046,(R Z5561 u103 103),Z2046,Z2046⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R Z4975 u12 12) u76 76),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨Z2224,(R (R Z5829 u103 103) u124 124),Z2224,Z2224⟩,⟨(R u62 Z2958 62),(R Z6984 u104 104),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4106 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1734,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1734,Z1734⟩,⟨(R u45 Z2393 45),Z6216,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7233 u24 24) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,Z7612,(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z4770,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5387 u84 84) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3725,Z7720,Z300⟩,⟨Z1360,(R (R Z4924 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R Z5631 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2804,Z6829,Z2804,Z2804⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z3974 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2247,Z5990,Z2247,Z2247⟩,⟨Z3002,Z7057,Z3002,Z3002⟩⟩,⟨⟨Z907,(R Z4254 u84 84),Z907,Z907⟩,⟨Z1765,Z5225,Z1765,Z1765⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6286,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z7336 u24 24) u88 88),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7395,(R u65 Z20 65)⟩,⟨Z980,Z4466,Z980,Z980⟩,⟨Z1820,(R Z5288 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3594,(R (R Z7655 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R Z1198 u88 88),(R Z4798 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z5434,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2675 u124 124),Z6636,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z340,Z3769,(R Z7774 u104 104),Z340⟩,⟨Z1404,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1404,Z1404⟩,⟨Z2176,(R Z5753 u103 103),Z2176,Z2176⟩,⟨Z2846,Z6863,Z2846,Z2846⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4074 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),Z7124,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z7516,(R u1 Z37 1)⟩,⟨Z1009,(R Z4625 u103 103),Z1009,Z1009⟩,⟨Z1836,(R Z5327 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R (R Z7675 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1317,(R Z4841 u103 103),Z1317,Z1317⟩,⟨Z2034,(R Z5500 u124 124),Z2034,Z2034⟩,⟨(R u62 Z2742 62),(R Z6723 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u80 Z381 80),Z3827,(R Z7809 u104 104),(R u80 Z381 80)⟩,⟨Z1426,(R (R Z4962 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2199,(R Z5792 u103 103),Z2199,Z2199⟩,⟨(R Z2916 u61 61),Z6948,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4093 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2325 109),Z6118,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3075 u64 64),Z7155,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u65 Z69 65)⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R Z4739 u12 12) u76 76),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z1866 u104 104),(R (R Z5360 u84 84) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2586 49),Z6518,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,Z3690,(R Z7705 u104 104),Z277⟩,⟨Z1347,(R Z4878 u103 103),Z1347,Z1347⟩,⟨Z2050,Z5567,Z2050,Z2050⟩,⟨(R Z2782 u126 126),Z6812,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,(R Z5851 u124 124),Z2232,Z2232⟩,⟨(R u62 Z2965 62),Z6990,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z830,(R (R (R Z4110 u12 12) u76 76) u124 124),Z830,Z830⟩,⟨Z1750,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1750,Z1750⟩,⟨(R u45 Z2397 45),Z6242,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3242 128),Z7245,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z1167,Z4774,Z1167,Z1167⟩,⟨Z1937,(R (R Z5393 u84 84) u103 103),Z1937,Z1937⟩,⟨Z2626,Z6576,Z2626,Z2626⟩⟩,⟨⟨Z309,Z3732,(R Z7733 u104 104),Z309⟩,⟨Z1370,(R (R Z4928 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5643,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,Z6836,Z2815,Z2815⟩⟩,⟨⟨Z524,Z4015,Z524,Z524⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z4997 u12 12) u76 76),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2254,(R Z5998 u104 104),Z2254,Z2254⟩,⟨Z3009,Z7066,Z3009,Z3009⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4284 u84 84) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1786,(R Z5232 u124 124),Z1786,Z1786⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6356 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3320,(R (R Z7341 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7495,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z4510,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,(R Z5304 u124 124),Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3615,(R (R (R Z7661 u24 24) u88 88) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z4816,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5468,Z1983,Z1983⟩,⟨(R (R Z2679 u84 84) u124 124),Z6648,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3794,Z7779,(R Z349 u103 103)⟩,⟨Z1409,(R (R (R (R Z4949 u12 12) u76 76) u84 84) u124 124),Z1409,Z1409⟩,⟨Z2181,(R Z5761 u103 103),Z2181,Z2181⟩,⟨(R (R Z2864 u24 24) u64 64),Z6871,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4079 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1594 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2313 109),Z6066,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3050 u124 124),(R Z7137 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,Z7527,(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4652,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1841,(R Z5336 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3649,(R (R Z7682 u24 24) u88 88),(R u14 Z249 14)⟩,⟨Z1327,(R Z4860 u103 103),Z1327,Z1327⟩,⟨Z2038,Z5527,Z2038,Z2038⟩,⟨Z2750,(R Z6740 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z406,Z3843,Z7821,Z406⟩,⟨Z1440,(R (R Z4967 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2210,Z5807,Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4097 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5038 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6136,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7168,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R (R Z7574 u24 24) u88 88),Z88⟩,⟨Z1128,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R Z5375 u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3704,(R Z7709 u104 104),Z289⟩,⟨Z1352,(R Z4886 u124 124),Z1352,Z1352⟩,⟨Z2055,Z5597,Z2055,Z2055⟩,⟨(R Z2786 u126 126),(R (R Z6820 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u14 Z476 14),Z3880,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1491 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,(R Z5867 u124 124),Z2237,Z2237⟩,⟨(R (R Z2993 u124 124) u126 126),Z7019,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4118 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z5198 u84 84),Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z6258,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3263,Z7284,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R Z7639 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z4785 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1946 u46 46),(R Z5398 u84 84),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2645,Z6586,Z2645,Z2645⟩⟩,⟨⟨Z317,Z3738,(R Z7742 u104 104),Z317⟩,⟨Z1382,(R (R Z4932 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2146,Z5662,Z2146,Z2146⟩,⟨Z2822,Z6842,Z2822,Z2822⟩⟩,⟨⟨Z531,(R (R Z4055 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1556 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2264 u12 12),Z6006,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨Z934,Z4334,Z934,Z934⟩,⟨Z1791,(R Z5250 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2496 49),Z6368,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,Z7351,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R Z7370 u104 104),(R u1 Z4 1)⟩,⟨Z954,Z4352,Z954,Z954⟩,⟨(R Z1812 u103 103),Z5263,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),Z6396,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3572,(R (R Z7645 u24 24) u88 88),Z141⟩,⟨Z1191,(R Z4790 u84 84),Z1191,Z1191⟩,⟨Z1967,(R Z5407 u84 84),Z1967,Z1967⟩,⟨Z2650,(R Z6602 u104 104),Z2650,Z2650⟩⟩,⟨⟨Z324,Z3759,Z7751,Z324⟩,⟨Z1391,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1391,Z1391⟩,⟨(R Z2157 u46 46),(R Z5686 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2836 u103 103),Z6850,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z551,(R (R Z4063 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨Z3037,(R (R Z7112 u24 24) u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3393,(R (R (R Z7504 u24 24) u88 88) u104 104),(R u65 Z29 65)⟩,⟨Z993,(R Z4559 u103 103),Z993,Z993⟩,⟨Z1829,(R Z5316 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3620,(R (R Z7667 u24 24) u88 88),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z4825,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,(R Z5484 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3811,(R Z7798 u104 104),Z354⟩,⟨Z1414,(R (R Z4955 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2186,Z5774,Z2186,Z2186⟩,⟨(R u128 Z2871 128),Z6903,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4085 u12 12) u76 76),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z5025 u12 12) u76 76),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2318 109),Z6088,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,(R Z7145 u104 104),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7552,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4708,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z5347 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3671,Z7691,Z263⟩,⟨Z1336,(R Z4865 u124 124),Z1336,Z1336⟩,⟨Z2043,Z5555,Z2043,Z2043⟩,⟨Z2764,Z6793,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z421 1),Z3860,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1473 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2220,(R Z5824 u103 103),Z2220,Z2220⟩,⟨(R u62 Z2947 62),(R (R Z6977 u24 24) u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4103 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7227 u24 24) u88 88),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7592,(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4748 u12 12) u76 76) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5381 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3718,Z7716,(R Z297 u78 78)⟩,⟨Z1357,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1357,Z1357⟩,⟨(R u45 Z2096 45),Z5613,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2797,(R (R Z6825 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨(R u93 Z1496 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,(R (R Z5982 u24 24) u88 88),Z2242,Z2242⟩,⟨(R (R Z2998 u124 124) u126 126),Z7049,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z883,Z4219,Z883,Z883⟩,⟨Z1761,(R Z5207 u84 84),Z1761,Z1761⟩,⟨Z2440,Z6276,Z2440,Z2440⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z7332 u24 24) u88 88),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7377,(R u1 Z12 1)⟩,⟨Z960,Z4442,Z960,Z960⟩,⟨(R Z1817 u103 103),(R Z5274 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z6414,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3585,(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z163 u12 12)⟩,⟨(R Z1195 u88 88),(R Z4794 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z5412 u84 84) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2654,(R Z6616 u104 104),Z2654,Z2654⟩⟩,⟨⟨Z331,Z3764,(R Z7769 u104 104),Z331⟩,⟨Z1396,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1396,Z1396⟩,⟨Z2172,Z5701,Z2172,Z2172⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z557,(R (R Z4070 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1581 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6040,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3043,(R Z7120 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R (R Z7508 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1003,(R Z4592 u103 103),Z1003,Z1003⟩,⟨Z1833,(R Z5322 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3637,(R (R Z7671 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R Z4835 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2031,Z5495,Z2031,Z2031⟩,⟨Z2731,(R (R Z6719 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3823,(R Z7805 u104 104),(R (R Z377 u16 16) u24 24)⟩,⟨Z1420,(R (R Z4959 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2192,Z5782,Z2192,Z2192⟩,⟨(R u49 Z2895 49),Z6925,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,(R (R (R Z4089 u12 12) u76 76) u103 103),Z724,Z724⟩,⟨(R u128 Z1639 128),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2322 109),Z6104,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R Z7150 u104 104),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R (R Z7567 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1101,(R (R Z4736 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1860,(R Z5356 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2577 49),(R Z6504 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3680,Z7698,(R u14 Z267 14)⟩,⟨Z1344,Z4872,Z1344,Z1344⟩,⟨Z2047,(R Z5562 u103 103),Z2047,Z2047⟩,⟨Z2776,Z6801,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,(R (R Z5832 u103 103) u124 124),Z2225,Z2225⟩,⟨(R u62 Z2959 62),Z6985,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4107 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1735,(R (R Z5050 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7234 u24 24) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,Z7618,(R u1 Z103 1)⟩,⟨Z1148,Z4771,Z1148,Z1148⟩,⟨Z1924,(R Z5389 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6570 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z302,Z3726,Z7721,Z302⟩,⟨Z1364,(R (R Z4925 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2805,Z6830,Z2805,Z2805⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3975 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨Z3003,Z7059,Z3003,Z3003⟩⟩,⟨⟨Z926,(R Z4266 u84 84),Z926,Z926⟩,⟨Z1770,(R Z5227 u103 103),Z1770,Z1770⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6288,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3317,(R (R Z7337 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R (R Z7489 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z981,Z4490,Z981,Z981⟩,⟨Z1821,(R (R Z5289 u103 103) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3595,(R (R Z7656 u24 24) u88 88),(R Z167 u12 12)⟩,⟨(R Z1199 u88 88),(R Z4810 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5436,Z1975,Z1975⟩,⟨(R (R Z2676 u84 84) u124 124),Z6638,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z343,Z3773,Z7776,Z343⟩,⟨Z1406,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1406,Z1406⟩,⟨Z2177,Z5754,Z2177,Z2177⟩,⟨Z2852,Z6864,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4075 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2303 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),Z7125,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,Z7519,(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),(R Z4626 u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1837,(R Z5330 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,(R (R Z7676 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1321,Z4843,Z1321,Z1321⟩,⟨Z2035,Z5521,Z2035,Z2035⟩,⟨(R u62 Z2743 62),Z6726,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u80 Z384 80),Z3829,(R Z7815 u104 104),(R u80 Z384 80)⟩,⟨Z1428,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1428,Z1428⟩,⟨Z2204,(R (R Z5793 u103 103) u124 124),Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z6949,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4094 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2326 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),Z7156,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R (R Z7571 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z4740 u12 12) u76 76),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z1867 u104 104),(R Z5362 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2587 49),Z6520,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3691,(R Z7706 u104 104),Z283⟩,⟨Z1348,(R Z4879 u103 103),Z1348,Z1348⟩,⟨Z2051,(R Z5578 u124 124),Z2051,Z2051⟩,⟨Z2783,Z6813,Z2783,Z2783⟩⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2233,(R Z5854 u124 124),Z2233,Z2233⟩,⟨Z2970,(R Z7009 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,(R Z5193 u84 84),Z1751,Z1751⟩,⟨(R u45 Z2398 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3243 128),Z7252,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R (R Z7636 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),(R Z4776 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,(R (R (R Z5394 u84 84) u103 103) u124 124),Z1940,Z1940⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨Z310,Z3733,Z7734,Z310⟩,⟨Z1376,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨Z2133,(R Z5644 u124 124),Z2133,Z2133⟩,⟨Z2817,Z6839,Z2817,Z2817⟩⟩,⟨⟨Z525,Z4026,Z525,Z525⟩,⟨Z1553,(R (R Z4998 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2256,(R Z6000 u104 104),Z2256,Z2256⟩,⟨Z3011,(R (R Z7083 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R Z931 u84 84),(R Z4296 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6360,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3321,Z7344,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7496,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),Z4518,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,Z5306,Z1825,Z1825⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3616,(R (R (R Z7662 u24 24) u88 88) u104 104),(R Z189 u76 76)⟩,⟨(R u29 Z1266 29),(R Z4818 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1984,Z5469,Z1984,Z1984⟩,⟨(R (R Z2680 u84 84) u124 124),Z6656,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z3797,Z7780,(R Z350 u103 103)⟩,⟨Z1410,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1410,Z1410⟩,⟨Z2182,(R Z5762 u103 103),Z2182,Z2182⟩,⟨(R (R Z2865 u24 24) u64 64),Z6874,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4080 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,Z7138,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7529,(R u1 Z42 1)⟩,⟨Z1065,(R Z4662 u124 124),Z1065,Z1065⟩,⟨Z1846,(R (R Z5337 u84 84) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2553 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3651,(R (R Z7683 u24 24) u88 88),(R u14 Z255 14)⟩,⟨(R Z1328 u30 30),Z4861,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2039,Z5531,Z2039,Z2039⟩,⟨(R u62 Z2751 62),Z6743,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,Z7824,(R u1 Z408 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4968 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4098 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7170,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R (R Z7575 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1139,(R (R Z4744 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1871,(R Z5376 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3706,(R Z7710 u104 104),Z292⟩,⟨Z1353,Z4894,Z1353,Z1353⟩,⟨Z2056,Z5601,Z2056,Z2056⟩,⟨Z2787,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z477 14),Z3881,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1492 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2238,(R Z5870 u124 124),Z2238,Z2238⟩,⟨(R (R Z2994 u124 124) u126 126),Z7020,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4119 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5200 u84 84) u103 103),Z1756,Z1756⟩,⟨(R u109 Z2420 109),(R Z6262 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3298 128),(R (R Z7308 u24 24) u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R (R Z7640 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z4786 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1948 u46 46),(R (R Z5400 u84 84) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2646,Z6588,Z2646,Z2646⟩⟩,⟨⟨Z318,Z3739,(R Z7743 u104 104),Z318⟩,⟨Z1383,(R (R Z4933 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2150,(R Z5664 u103 103),Z2150,Z2150⟩,⟨Z2828,Z6843,Z2828,Z2828⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4058 u12 12) u76 76) u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2266 u12 12),Z6008,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3021,Z7105,Z3021,Z3021⟩⟩,⟨⟨Z936,Z4336,Z936,Z936⟩,⟨Z1799,Z5252,Z1799,Z1799⟩,⟨(R u49 Z2499 49),Z6376,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3326,Z7357,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨Z955,Z4366,Z955,Z955⟩,⟨(R Z1813 u103 103),(R Z5269 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z147,Z3575,(R (R Z7646 u24 24) u88 88),Z147⟩,⟨Z1192,(R (R Z4791 u84 84) u103 103),Z1192,Z1192⟩,⟨Z1968,(R Z5408 u84 84),Z1968,Z1968⟩,⟨Z2651,(R Z6604 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z325,Z3761,Z7754,Z325⟩,⟨Z1392,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1392,Z1392⟩,⟨(R Z2159 u46 46),Z5689,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2837 u103 103),Z6851,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z554,(R (R Z4065 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1568 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2273,Z6034,Z2273,Z2273⟩,⟨Z3038,(R (R Z7114 u24 24) u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R (R Z7505 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z997,Z4586,Z997,Z997⟩,⟨Z1830,(R Z5317 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R (R Z6458 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R (R Z7668 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z4830 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R (R Z5485 u103 103) u124 124),Z1999,Z1999⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3813,(R Z7800 u104 104),Z357⟩,⟨Z1415,(R (R Z4956 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2187,(R Z5776 u124 124),Z2187,Z2187⟩,⟨(R u128 Z2877 128),(R (R Z6905 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4086 u12 12) u76 76),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R Z5026 u12 12) u76 76) u124 124),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),Z6092,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R Z7146 u104 104),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7553,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z4726 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z5349 u84 84) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z6496,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3675,Z7694,(R u14 Z264 14)⟩,⟨Z1341,Z4867,Z1341,Z1341⟩,⟨Z2044,Z5558,Z2044,Z2044⟩,⟨Z2770,(R (R Z6794 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2222,(R (R Z5825 u103 103) u124 124),Z2222,Z2222⟩,⟨(R u62 Z2953 62),(R (R Z6978 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4104 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1712,(R (R Z5046 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2385 45),Z6192,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R (R (R Z7230 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7605 u104 104),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R (R Z4750 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5385 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3719,Z7718,(R Z298 u78 78)⟩,⟨Z1358,(R (R Z4922 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2107,(R Z5614 u124 124),Z2107,Z2107⟩,⟨Z2801,(R (R Z6826 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3886,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2243,(R (R Z5984 u24 24) u88 88),Z2243,Z2243⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨Z894,(R Z4223 u103 103),Z894,Z894⟩,⟨Z1762,Z5212,Z1762,Z1762⟩,⟨(R (R Z2456 u46 46) u64 64),Z6278,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R (R Z7334 u24 24) u88 88),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7380,(R u1 Z18 1)⟩,⟨Z962,Z4446,Z962,Z962⟩,⟨Z1818,Z5284,Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z6416,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z164,Z3589,(R (R Z7653 u24 24) u88 88),Z164⟩,⟨(R Z1196 u88 88),(R Z4795 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5414 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2660,(R Z6624 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z332,Z3765,(R Z7770 u104 104),Z332⟩,⟨Z1400,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1400,Z1400⟩,⟨Z2173,(R Z5731 u103 103),Z2173,Z2173⟩,⟨Z2841,(R Z6859 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z558,(R (R Z4071 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1582 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6050,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3044,Z7121,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z7509 u24 24) u88 88),Z35⟩,⟨Z1004,Z4602,Z1004,Z1004⟩,⟨Z1834,(R Z5323 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R (R Z6466 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R (R Z7673 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1304,Z4839,Z1304,Z1304⟩,⟨Z2032,Z5498,Z2032,Z2032⟩,⟨Z2734,Z6720,Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3824,(R Z7806 u104 104),(R (R Z378 u16 16) u24 24)⟩,⟨Z1422,(R (R Z4960 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2197,(R Z5783 u124 124),Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z6946,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2323 109),Z6106,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3068,Z7152,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R (R Z7568 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z4737 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1864,(R Z5358 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6508,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3684,Z7701,Z270⟩,⟨Z1345,(R Z4873 u124 124),Z1345,Z1345⟩,⟨Z2048,(R (R Z5563 u103 103) u124 124),Z2048,Z2048⟩,⟨Z2779,(R (R Z6806 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,(R (R Z5836 u103 103) u124 124),Z2229,Z2229⟩,⟨Z2962,Z6986,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4108 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1736,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1736,Z1736⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7235 u24 24) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R (R Z7633 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1161,Z4772,Z1161,Z1161⟩,⟨Z1934,(R (R Z5391 u84 84) u103 103),Z1934,Z1934⟩,⟨(R u113 Z2616 113),(R Z6572 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z303,Z3729,Z7723,Z303⟩,⟨Z1368,(R (R Z4926 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R Z5635 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R Z6831 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z3986 u84 84),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2250,Z5994,Z2250,Z2250⟩,⟨Z3005,Z7061,Z3005,Z3005⟩⟩,⟨⟨Z927,(R Z4274 u84 84),Z927,Z927⟩,⟨Z1782,Z5230,Z1782,Z1782⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6350,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3318,(R (R Z7338 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7490,(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z4498,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,(R Z5291 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3613,(R (R Z7658 u24 24) u88 88),Z174⟩,⟨Z1200,Z4813,Z1200,Z1200⟩,⟨(R Z1976 u104 104),Z5458,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2677 u84 84),Z6640,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z347,Z3774,Z7777,Z347⟩,⟨Z1407,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1407,Z1407⟩,⟨Z2178,Z5757,Z2178,Z2178⟩,⟨(R Z2861 u64 64),Z6866,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4077 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2306 45),Z6060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3048 u124 124),Z7126,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,Z7524,(R u1 Z39 1)⟩,⟨Z1042,(R Z4628 u103 103),Z1042,Z1042⟩,⟨Z1838,(R (R Z5332 u84 84) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3645,(R (R Z7678 u24 24) u88 88),Z244⟩,⟨Z1322,Z4844,Z1322,Z1322⟩,⟨Z2036,(R Z5524 u103 103),Z2036,Z2036⟩,⟨(R u62 Z2748 62),(R (R Z6736 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u80 Z390 80),Z3830,Z7819,(R u80 Z390 80)⟩,⟨Z1431,(R (R Z4965 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2205,Z5798,Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z6952,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4095 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5036 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2328 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7159,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R (R Z7572 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4741 u12 12) u76 76),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1868,(R Z5373 u84 84),Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z6524,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3692,(R Z7707 u104 104),Z285⟩,⟨Z1349,(R (R Z4880 u103 103) u124 124),Z1349,Z1349⟩,⟨Z2052,(R Z5581 u124 124),Z2052,Z2052⟩,⟨(R Z2784 u126 126),(R (R Z6818 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u14 Z465 14),Z3878,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1489 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨Z2982,(R Z7010 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,(R Z5194 u84 84),Z1752,Z1752⟩,⟨(R u109 Z2409 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3244 128),(R Z7267 u104 104),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,(R (R Z7637 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z4781 u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,(R (R Z5396 u84 84) u103 103),Z1943,Z1943⟩,⟨Z2633,Z6580,Z2633,Z2633⟩⟩,⟨⟨Z314,Z3735,Z7735,Z314⟩,⟨Z1380,(R (R Z4930 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨Z2818,(R Z6840 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z529,Z4046,Z529,Z529⟩,⟨(R u29 Z1554 29),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨Z3012,Z7091,Z3012,Z3012⟩⟩,⟨⟨(R Z932 u84 84),Z4322,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1788,Z5242,Z1788,Z1788⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z7346,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R (R Z7501 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z988,Z4534,Z988,Z988⟩,⟨Z1826,Z5309,Z1826,Z1826⟩,⟨Z2522,(R (R Z6450 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z190 u84 84),Z3617,(R (R (R Z7663 u24 24) u88 88) u104 104),(R Z190 u84 84)⟩,⟨(R u29 Z1273 29),Z4820,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1987,Z5472,Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3799,Z7785,(R Z351 u103 103)⟩,⟨Z1411,(R (R Z4952 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2183,(R Z5764 u103 103),Z2183,Z2183⟩,⟨(R (R Z2866 u24 24) u64 64),Z6875,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4081 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5022 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,Z7139,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7533,(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z4682 u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z5339 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3652,Z7688,(R u14 Z256 14)⟩,⟨(R Z1329 u30 30),Z4862,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2040,Z5541,Z2040,Z2040⟩,⟨(R u62 Z2754 62),Z6744,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z7830,(R u1 Z414 1)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4969 u12 12) u76 76),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2214,(R Z5818 u103 103),Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z776,(R (R Z4099 u12 12) u76 76),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5041 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6180,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7203 u24 24) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7582,(R u1 Z90 1)⟩,⟨Z1140,(R (R Z4745 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z5377 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),(R Z6538 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,Z7712,(R Z294 u78 78)⟩,⟨Z1354,Z4897,Z1354,Z1354⟩,⟨Z2083,(R Z5605 u124 124),Z2083,Z2083⟩,⟨Z2794,(R (R Z6822 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u14 Z478 14),Z3882,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,Z5966,Z2239,Z2239⟩,⟨(R (R Z2995 u124 124) u126 126),Z7024,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4120 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,(R Z5202 u84 84),Z1757,Z1757⟩,⟨(R u109 Z2421 109),(R Z6264 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3299 128),Z7310,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R (R Z7641 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1174,(R Z4787 u84 84),Z1174,Z1174⟩,⟨Z1956,(R Z5403 u84 84),Z1956,Z1956⟩,⟨Z2647,Z6592,Z2647,Z2647⟩⟩,⟨⟨Z320,Z3741,(R Z7745 u104 104),Z320⟩,⟨Z1384,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1384,Z1384⟩,⟨Z2151,(R Z5681 u103 103),Z2151,Z2151⟩,⟨Z2831,Z6844,Z2831,Z2831⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4060 u12 12) u76 76) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2267 u12 12),Z6012,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3022,(R (R Z7107 u24 24) u88 88),Z3022,Z3022⟩⟩,⟨⟨Z941,(R Z4338 u103 103),Z941,Z941⟩,⟨Z1800,Z5253,Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R Z7362 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7373 u104 104),(R u1 Z8 1)⟩,⟨Z958,Z4382,Z958,Z958⟩,⟨(R Z1814 u103 103),Z5271,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z160,Z3579,(R (R Z7648 u24 24) u88 88),Z160⟩,⟨Z1193,(R Z4792 u84 84),Z1193,Z1193⟩,⟨Z1969,(R (R Z5409 u84 84) u124 124),Z1969,Z1969⟩,⟨Z2652,(R Z6606 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z328,Z3762,Z7756,Z328⟩,⟨Z1394,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1394,Z1394⟩,⟨Z2165,Z5693,Z2165,Z2165⟩,⟨(R Z2838 u103 103),(R Z6856 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z555,(R (R Z4067 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1569 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2279,Z6036,Z2279,Z2279⟩,⟨Z3041,(R (R Z7115 u24 24) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,(R (R Z7506 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z998,(R Z4590 u103 103),Z998,Z998⟩,⟨Z1831,(R (R Z5319 u84 84) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R (R Z7669 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R u93 Z1292 93),Z4831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5489,Z2001,Z2001⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z3820,(R Z7801 u104 104),Z360⟩,⟨Z1417,(R (R Z4957 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2188,Z5779,Z2188,Z2188⟩,⟨(R (R Z2889 u88 88) u104 104),Z6918,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4087 u12 12) u76 76),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z5028 u12 12) u76 76),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),Z6094,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3062,(R Z7147 u104 104),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7562,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,(R Z5353 u84 84),Z1858,Z1858⟩,⟨Z2575,Z6500,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z265 14),Z3677,Z7695,(R u14 Z265 14)⟩,⟨Z1342,(R Z4868 u103 103),Z1342,Z1342⟩,⟨Z2045,(R Z5560 u103 103),Z2045,Z2045⟩,⟨Z2772,Z6795,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,(R Z5827 u103 103),Z2223,Z2223⟩,⟨(R u62 Z2957 62),(R (R Z6980 u24 24) u88 88),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1733,(R (R Z5047 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2386 45),Z6200,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7231 u24 24) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R Z7607 u104 104),(R u1 Z101 1)⟩,⟨Z1146,(R Z4768 u84 84),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z5386 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3722,Z7719,(R Z299 u78 78)⟩,⟨Z1359,(R (R Z4923 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R Z5628 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,(R (R Z6827 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z3899 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2245,Z5986,Z2245,Z2245⟩,⟨Z3000,(R (R Z7056 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z906,Z4250,Z906,Z906⟩,⟨Z1763,Z5223,Z1763,Z1763⟩,⟨(R (R Z2457 u16 16) u46 46),Z6284,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7386,(R u65 Z19 65)⟩,⟨Z979,(R Z4458 u124 124),Z979,Z979⟩,⟨Z1819,(R Z5286 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R Z6418 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3591,(R (R Z7654 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R Z1197 u88 88),(R (R Z4796 u84 84) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z5416 u84 84) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2666,Z6630,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3767,(R Z7771 u104 104),Z334⟩,⟨Z1401,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1401,Z1401⟩,⟨Z2174,(R Z5735 u124 124),Z2174,Z2174⟩,⟨Z2843,(R Z6860 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4073 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6052,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3045,Z7122,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R (R Z7510 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1005,Z4604,Z1005,Z1005⟩,⟨Z1835,(R (R Z5324 u84 84) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R (R Z7674 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1307,Z4840,Z1307,Z1307⟩,⟨Z2033,Z5499,Z2033,Z2033⟩,⟨(R u62 Z2736 62),Z6721,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z380,Z3826,(R Z7808 u104 104),Z380⟩,⟨Z1424,(R (R Z4961 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2198,(R Z5787 u124 124),Z2198,Z2198⟩,⟨(R u49 Z2907 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 Z1645 128),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2324 109),Z6108,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3072,Z7154,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R (R Z7569 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z4738 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1865 u104 104),(R Z5359 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2579 49),Z6516,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3689,Z7703,Z276⟩,⟨Z1346,Z4875,Z1346,Z1346⟩,⟨Z2049,(R Z5565 u103 103),Z2049,Z2049⟩,⟨(R Z2781 u126 126),Z6807,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,(R Z5844 u124 124),Z2230,Z2230⟩,⟨(R u62 Z2964 62),Z6989,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1749,(R (R Z5053 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u45 Z2396 45),Z6240,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3237 u61 61),Z7243,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R (R Z7634 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1164,Z4773,Z1164,Z1164⟩,⟨Z1936,(R (R Z5392 u84 84) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3730,Z7730,Z308⟩,⟨Z1369,(R (R Z4927 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5642,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2810,Z6833,Z2810,Z2810⟩⟩,⟨⟨Z512,Z4009,Z512,Z512⟩,⟨(R u93 Z1531 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨Z3006,Z7064,Z3006,Z3006⟩⟩,⟨⟨Z929,(R Z4275 u84 84),Z929,Z929⟩,⟨Z1783,Z5231,Z1783,Z1783⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6354 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3319,(R (R Z7339 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7491,(R u65 Z23 65)⟩,⟨(R Z984 u84 84),(R Z4502 u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1823,Z5302,Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3614,(R (R (R Z7660 u24 24) u88 88) u104 104),Z180⟩,⟨Z1254,Z4814,Z1254,Z1254⟩,⟨Z1980,(R Z5465 u103 103),Z1980,Z1980⟩,⟨(R (R Z2678 u84 84) u124 124),Z6644,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z3793,Z7778,(R Z348 u103 103)⟩,⟨Z1408,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1408,Z1408⟩,⟨Z2179,(R Z5758 u124 124),Z2179,Z2179⟩,⟨(R (R Z2862 u24 24) u64 64),Z6869,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4078 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1593 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6062,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R Z3049 u124 124),Z7131,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,Z7526,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4632 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,(R Z5335 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3647,(R (R Z7680 u24 24) u88 88),Z247⟩,⟨Z1323,Z4859,Z1323,Z1323⟩,⟨Z2037,Z5526,Z2037,Z2037⟩,⟨(R u62 Z2749 62),Z6737,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3833,Z7820,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1438 u12 12),(R (R Z4966 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2209,(R Z5799 u124 124),Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z6957,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4096 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5037 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6134,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7160,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3491,(R (R Z7573 u24 24) u88 88),Z87⟩,⟨Z1127,(R (R Z4742 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1869 u104 104),(R (R Z5374 u84 84) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2589 49),Z6528,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z286,Z3694,(R Z7708 u104 104),Z286⟩,⟨Z1350,(R Z4882 u103 103),Z1350,Z1350⟩,⟨Z2053,(R Z5585 u124 124),Z2053,Z2053⟩,⟨(R Z2785 u126 126),(R (R Z6819 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u14 Z466 14),Z3879,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,(R Z5863 u124 124),Z2236,Z2236⟩,⟨Z2992,Z7016,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4117 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,(R Z5196 u84 84),Z1753,Z1753⟩,⟨(R u109 Z2411 109),Z6252,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3246 128),Z7273,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R (R Z7638 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),Z4783,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1945 u46 46),(R Z5397 u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2639,Z6584,Z2639,Z2639⟩⟩,⟨⟨Z315,Z3737,(R Z7741 u104 104),Z315⟩,⟨Z1381,(R (R Z4931 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2145,(R Z5651 u124 124),Z2145,Z2145⟩,⟨Z2820,Z6841,Z2820,Z2820⟩⟩,⟨⟨Z530,(R (R Z4054 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1555 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2263,Z6004,Z2263,Z2263⟩,⟨Z3016,(R (R Z7095 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R Z933 u84 84),Z4326,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z5249,Z1789,Z1789⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3324,Z7350,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R (R Z7502 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z991,Z4556,Z991,Z991⟩,⟨Z1827,(R Z5311 u124 124),Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3618,(R (R (R Z7664 u24 24) u88 88) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1278,Z4822,Z1278,Z1278⟩,⟨Z1993,Z5476,Z1993,Z1993⟩,⟨(R u49 Z2693 49),Z6666,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,Z7794,(R Z352 u103 103)⟩,⟨Z1412,(R (R Z4953 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2184,(R (R Z5765 u103 103) u124 124),Z2184,Z2184⟩,⟨Z2867,(R (R Z6889 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4083 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z5023 u12 12) u76 76),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3055,Z7141,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z7548,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5342 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3656,(R Z7689 u104 104),(R u14 Z261 14)⟩,⟨(R Z1330 u30 30),Z4863,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2041,(R Z5543 u103 103),Z2041,Z2041⟩,⟨Z2757,(R (R Z6767 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z415 1),Z3855,Z7840,(R u1 Z415 1)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4970 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2217,(R Z5819 u103 103),Z2217,Z2217⟩,⟨Z2942,(R (R Z6975 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4101 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5042 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7210,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7585,(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R (R Z4746 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1885 45),(R Z5378 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2603 113),(R Z6540 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3715,Z7714,(R Z295 u78 78)⟩,⟨Z1355,(R Z4898 u124 124),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5607,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,(R (R Z6823 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R Z483 u12 12),Z3883,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨(R Z2996 u124 124),Z7025,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,(R Z5204 u84 84),Z1759,Z1759⟩,⟨(R u109 Z2424 109),Z6266,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3300 128),Z7311,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7643 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1186,(R Z4788 u84 84),Z1186,Z1186⟩,⟨Z1957,(R Z5404 u84 84),Z1957,Z1957⟩,⟨Z2648,Z6594,Z2648,Z2648⟩⟩,⟨⟨Z322,Z3756,Z7748,Z322⟩,⟨Z1385,(R (R Z4936 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2152,(R Z5682 u103 103),Z2152,Z2152⟩,⟨(R Z2834 u103 103),(R Z6848 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4061 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2268 u12 12),Z6016,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3023,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z943,Z4346,Z943,Z943⟩,⟨Z1801,(R Z5255 u124 124),Z1801,Z1801⟩,⟨(R u113 Z2506 113),Z6388,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41193 ok41193)
