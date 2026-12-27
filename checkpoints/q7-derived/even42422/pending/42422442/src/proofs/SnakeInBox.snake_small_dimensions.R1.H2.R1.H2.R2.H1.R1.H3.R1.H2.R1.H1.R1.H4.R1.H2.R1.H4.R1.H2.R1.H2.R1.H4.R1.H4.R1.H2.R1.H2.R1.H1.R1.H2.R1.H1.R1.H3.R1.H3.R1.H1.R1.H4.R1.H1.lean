import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 1071975468637208598) (lf 57349)) (node (lf 88253503491431971867082756) (lf 7084306412609045069848) (lf 140753864687732) (lf 88253503491431971867082756)) (node (lf 2056371) (lf 11677630510) (lf 2056371) (lf 2056371)) (node (lf 15101305049) (lf 118760543928347) (lf 15101305049) (lf 15101305049))) (node (node (lf 1122313) (lf 3375457) (lf 1108013059601661984) (lf 1122313)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649893058) (lf 7896125303430559924288) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 118756382867464) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722761) (lf 878300893987373086) (lf 1153022670817132582) (lf 9597722761)) (node (lf 35737416605737) (lf 783718699374067752) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871693) (lf 118756382826504) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 9002650696090946486284) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619768341) (lf 13087703092) (lf 8560181064089500958776) (lf 18143619768341)) (node (lf 135801968418983) (lf 864785692092792876) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 108856349032475) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248813248) (lf 1153012773601722382) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1062939679260966944) (lf 1335435)) (node (lf 1368103) (lf 783709903683698712) (lf 1153055660998295662) (lf 1368103)) (node (lf 4362592287) (lf 900818886755680308) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 13490266249) (lf 3195245) (lf 9002758795676143108132) (lf 13490266249)) (node (lf 15772000427) (lf 8855220868584682405918) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 7231871349203642138632) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801122309) (lf 783718705078321192) (lf 1153049059096592422) (lf 46732801122309)) (node (lf 12282388627) (lf 8264961092519480180776) (lf 12282388627) (lf 12282388627)) (node (lf 15101173961) (lf 138003205947404) (lf 15101173961) (lf 15101173961)) (node (lf 1153054011731837160) (lf 9002758782482003574796) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307280507017) (lf 1080969474624847936) (lf 1153056756886061112) (lf 119307280507017)) (node (lf 35737953558553) (lf 11543363628) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 8781713106670514438158) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 127550328537120) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 8264961083723387158552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356228145) (lf 123157382692916) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693605) (lf 140754334679156) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206988890263601156) (lf 3473785) (lf 972885282657959972) (lf 1206988890263601156)) (node (lf 846771849111306380) (lf 8855301933377975222302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490512009) (lf 13690896460) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 7231952413996934955016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 900814494413422636) (lf 891820483057057840) (lf 47832447000599)) (node (lf 103916265447589) (lf 8265060171711282511912) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1130538755930636302) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 1044953870201847820) (lf 2023543) (lf 2023543))) (node (node (lf 14765162636) (lf 117660831105102) (lf 9076861041537218084932) (lf 14765162636)) (node (lf 106115288719541) (lf 819750794927980590) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 3326223) (lf 1153030366190682132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 1071964470836232224) (lf 2617368583)) (node (lf 31339370061861) (lf 1008889885857792024) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441906360) (lf 963870381587415094) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472325) (lf 774708756306296856) (lf 9003056033251550101540) (lf 13758472325)) (node (lf 91277957943850287122169894) (lf 131951999451166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181279307) (lf 131955757547606) (lf 7181279307) (lf 7181279307)) (node (lf 7584210991) (lf 1062968268442927112) (lf 7584210991) (lf 7584210991))) (node (node (lf 118207768879239) (lf 900827139535339566) (lf 1071984262045827120) (lf 118207768879239)) (node (lf 65424767508519) (lf 8264925065921484406828) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 137998776008726) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 882783596853854222) (lf 7852597305) (lf 7852597305))) (node (node (lf 53328528793625) (lf 16107044931) (lf 9076870049835984470086) (lf 53328528793625)) (node (lf 516157) (lf 8265042160611307880494) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1130531062167699512) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 8707610882799672016918) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 9003074039953478221846) (lf 286731)) (node (lf 88255274414894044026257412) (lf 8855193843688383250456) (lf 9076861061328427384936) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 123156980039726) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 1130534361642156102) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1108015258624950304) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 6715389548831227346974) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878448541828) (lf 963875879145553984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9530605704) (lf 878307491057238046) (lf 1153029267886997542) (lf 9530605704)) (node (lf 11215908654132681343016) (lf 95668786282536) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738445) (lf 1130534357481406472) (lf 14832738445) (lf 14832738445)) (node (lf 1657386792662138928) (lf 76969035431948) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 31338296188951) (lf 963870386754863158) (lf 1062968271664152632) (lf 31338296188951)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 138004279394336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 140747018207246) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 91262686642208) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516151) (lf 918833285265195060) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 140754334580840) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3211631) (lf 891802890870849572) (lf 1006739467)) (node (lf 1417261) (lf 8855247890182446678046) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 1080973869248528456) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 8707610875103090622472) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 99516071190675) (lf 878307491728326696) (lf 1153051258119880742) (lf 99516071190675)) (node (lf 1482805) (lf 864783492666884136) (lf 1482805) (lf 1482805)) (node (lf 1843405) (lf 1130537656284774412) (lf 1843405) (lf 1843405)) (node (lf 16577880275) (lf 118756651433996) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007061) (lf 13087801408) (lf 1153030369411907652) (lf 119309428007061)) (node (lf 3825655833) (lf 117659287601196) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 1130534359360454692) (lf 778315) (lf 778315)) (node (lf 3490059) (lf 1153052356020912142) (lf 3490059) (lf 3490059)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 135247849455648) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7527136356769936703512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 864791189248278582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 5460875831733246869512) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155211) (lf 3416479) (lf 8707755005684329529380) (lf 1155211)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 131948912214094) (lf 14564270277) (lf 14564270277)) (node (lf 132507057873069) (lf 1153022668803866632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 963864889196724268) (lf 140750642249776) (lf 47832447049751)) (node (lf 103915996881045) (lf 11274928168) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 137998641790996) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1153049057351761932) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 123151745450051) (lf 1153055658179723332) (lf 1302559)) (node (lf 106115288719513) (lf 100067235512366) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 138001863180336) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 8707908119275567382548) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 1044943972181000224) (lf 4765048839)) (node (lf 57728185999397) (lf 8265105198911463276568) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 6051207670890045292552) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789794827) (lf 864780748853870616) (lf 1153051257985663012) (lf 43432789794827)) (node (lf 855780147877691534) (lf 7084324435803647606824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1053954476615417994) (lf 1130481580922486792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110620845065368920025317422) (lf 140751984984072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 140753326932016) (lf 118209782145171)) (node (lf 65424633159703) (lf 7379508371979579588652) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 138003206029334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716105719864) (lf 1107963581577822222) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1297089471455674392) (lf 6420178589958019465240) (lf 1062977069904658536) (lf 1297089471455674392)) (node (lf 516147) (lf 918829987132964910) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1130538758749208632) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 1044917583901753366) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1153055655092715542) (lf 1204357)) (node (lf 99517145063557) (lf 7895981166252251250712) (lf 1153055660595642472) (lf 99517145063557)) (node (lf 12953559213) (lf 819754093462863924) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 138004280311912) (lf 876647) (lf 876647))) (node (node (lf 10268778631) (lf 3309923) (lf 1108019656671526944) (lf 10268778631)) (node (lf 8560118005452542083208) (lf 8855211861385427648542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435608825863) (lf 1008911876090396736) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047028777) (lf 7305649318299359805448) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 107212987596830) (lf 1153030367398641702) (lf 12013707411)) (node (lf 11216124835161333678120) (lf 810740297540993064) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 61028197556295) (lf 1130484879725854732) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 1062926485121400844) (lf 16175194349) (lf 16175194349))) (node (node (lf 31337759285257) (lf 12214362166) (lf 140751985377336) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 8855337969871575646252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 135247849324571) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 972886380693209102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 1044926379994693664) (lf 2483101701)) (node (lf 96218610196615) (lf 810731501045317656) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130538762238869612) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3375473) (lf 1098968476816900132) (lf 11476770955)) (node (lf 59926672416805) (lf 7896026205547059920926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1477237857281687560) (lf 8855401035659521736776) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040960235) (lf 882780298319101960) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 13087604776) (lf 1153055656166457382) (lf 99516071190661)) (node (lf 64325255864341) (lf 8855301938875533361192) (lf 64325255864341) (lf 64325255864341)) (node (lf 1974473) (lf 137998239006734) (lf 1974473) (lf 1974473)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 1080973874818842696) (lf 1098997069488488516) (lf 972878684850667668)) (node (lf 31339638497305) (lf 7084360467899201519662) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 137999849750566) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1107966880112705556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 1071957873766367264) (lf 13221666949)) (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208974138999439392) (lf 7527172402059630149686) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443613413) (lf 7305550239107557474312) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758472331) (lf 3441023) (lf 1044953871812460580) (lf 13758472331)) (node (lf 26941189316623) (lf 1080950779504345118) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 1080987063388209230) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152620) (lf 8781532959386884407304) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517546408279848181766) (lf 11544059948) (lf 140750776483888) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 8855446054063609479208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 138003206012948) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805928259766) (lf 6124994650483552600078) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86441664369572064459407374) (lf 1597524) (lf 1098997069622706246) (lf 86441664369572064459407374)) (node (lf 101716973658265) (lf 864786791604420654) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810637) (lf 138004547862576) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 1107967979624333334) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 127557845188640) (lf 13355786375)) (node (lf 57727649128457) (lf 131951596797976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 131953610063926) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 8707538817509052563464) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593105864873598986) (lf 1080971123154092056) (lf 828753594659766310) (lf 9961593105864873598986)) (node (lf 1071961176664227982) (lf 774711500521963560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 1130493675550572552) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 9003074032256896827400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145159) (lf 11677491246) (lf 140753998102576) (lf 118209782145159)) (node (lf 93696104703966975552176150) (lf 98967589650476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 1130537656955863062) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652382) (lf 972867688995258382) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 303139) (lf 711652309242986520) (lf 140753059381352) (lf 303139)) (node (lf 1564861) (lf 95663149400110) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 118760409694235) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326247) (lf 972885281718435862) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 828752495148040224) (lf 1204359)) (node (lf 8412526040113757855906) (lf 6715398552731947221016) (lf 9076897092324469669996) (lf 8412526040113757855906)) (node (lf 1548461) (lf 7527136372163099492404) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 138005085618292) (lf 1925349) (lf 1925349))) (node (node (lf 11342520453) (lf 3228009) (lf 6789149506826970382372) (lf 11342520453)) (node (lf 3154485291) (lf 7379481342685233922078) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 117660629778496) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388489) (lf 9002749773083725561864) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 945853788350218387) (lf 10940039198) (lf 1098997067475222566) (lf 945853788350218387)) (node (lf 92487031301390908245950482) (lf 7379517376979811090472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 1130494775330652172) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 7305649320498383061004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122774184073) (lf 107215269249088) (lf 9076861034940148318264) (lf 84122774184073)) (node (lf 31339772813353) (lf 7896125292435443646508) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687640) (lf 1130494776941264932) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 1062968268845580302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 140748628738080) (lf 4630618117)) (node (lf 127004935774343) (lf 98966247473176) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292319) (lf 12080234548) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820592747806859) (lf 3252619) (lf 8560118002699601379364) (lf 909820592747806859)) (node (lf 90673421238057828838834188) (lf 864777995108745246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 131954818023496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1062924286098276360) (lf 16040943787) (lf 16040943787))) (node (node (lf 17044108140563) (lf 878300894926897196) (lf 1062950674377408560) (lf 17044108140563)) (node (lf 93091568007182266614972436) (lf 8265042157312772997160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 1130512367651176462) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 972886380558991372) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 221195) (lf 963882483530252364) (lf 9003056050843736145988) (lf 221195)) (node (lf 4362543145) (lf 98967723868206) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 138003206160422) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 118757188304916) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 891820483057057824) (lf 1543577607)) (node (lf 57727649128487) (lf 918817892505059352) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 8855337975369133785142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 9002650693891923230728) (lf 16443547813) (lf 16443547813))) (node (node (lf 1417357) (lf 734173610880778264) (lf 1108004266595762212) (lf 1417357)) (node (lf 61026049810471) (lf 8265105202209998159902) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012041) (lf 1080987063388209236) (lf 15638012041) (lf 15638012041)) (node (lf 1080994217999302828) (lf 8707754990291166740488) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87421443301511) (lf 878301994572759086) (lf 134154915053616) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7084333445201925619756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130537656821645332) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 8781325797102559870990) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 122058542669974) (lf 15033720928) (lf 8781713137456840015942) (lf 122058542669974)) (node (lf 864792845495992472) (lf 105564793733166) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794719) (lf 17181925424) (lf 794719) (lf 794719)) (node (lf 3277089) (lf 9076536757075279380502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 135254426697760) (lf 11208417415)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412128261) (lf 8855337980866691924032) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 74770012176392) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 756694358199435294) (lf 1107976775717486630) (lf 10671480967)) (node (lf 62125695688749) (lf 94569274638376) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601153036) (lf 882780298318929928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 9076870015751124008968) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 107214463991860) (lf 8707746009480191049784) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7896026213243641315372) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 137999849668640) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720439936224313406) (lf 7231871352502177021966) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1400995) (lf 86871619387416) (lf 140753327816812) (lf 1400995)) (node (lf 1564851) (lf 11677581358) (lf 1564851) (lf 1564851)) (node (lf 193520556802080) (lf 1130534361507938372) (lf 193520556802080) (lf 193520556802080)) (node (lf 3506477) (lf 8707754997987748134934) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 1108004265656238102) (lf 90117)) (node (lf 88255274414894044227608610) (lf 7379454317788934766616) (lf 140753998905462) (lf 88255274414894044227608610)) (node (lf 2056363) (lf 8855401021365870575662) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 138003206422598) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 40134926082057) (lf 3408225) (lf 140753058463776) (lf 40134926082057)) (node (lf 101716168319113) (lf 8855193846986918133790) (lf 101716168319113) (lf 101716168319113)) (node (lf 918844288368394372) (lf 8265060184905422045248) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 1044909887320227848) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171597) (lf 819744752982736926) (lf 972885282792177702) (lf 1171597)) (node (lf 62125695672361) (lf 7895990182247599030312) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832738501) (lf 138003205914632) (lf 14832738501) (lf 14832738501)) (node (lf 62129722695729) (lf 1152999579327774732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13745439023113) (lf 878307492667850806) (lf 8707755016679445807160) (lf 13745439023113)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 138001997414432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303352131776) (lf 828740400520232974) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1098968476816801824) (lf 1597579)) (node (lf 30239724216359) (lf 7895990173451506008088) (lf 1153056760509939822) (lf 30239724216359)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1130534363923857512) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3244397) (lf 1153012775078117412) (lf 110512261243017)) (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 112163608428616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 7305658325498614562824) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182836929063844724740) (lf 878300894658461736) (lf 8781713119864653971494) (lf 10182836929063844724740)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 16174915785) (lf 1130531059214909452) (lf 16174915785) (lf 16174915785)) (node (lf 7986913395) (lf 1153012773467504652) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 1080971125838446656) (lf 972886384317087812) (lf 119309428007063)) (node (lf 4362543159) (lf 1008900880974118956) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 138003206144036) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 9076861011850404134926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 129749620228128) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 8855256894083166552088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356162593) (lf 131953475846196) (lf 35738356162593) (lf 35738356162593)) (node (lf 7852564549) (lf 140754334695542) (lf 7852564549) (lf 7852564549))) (node (node (lf 1207006482449645572) (lf 3539321) (lf 8707745998485074772004) (lf 1207006482449645572)) (node (lf 1062952877763674276) (lf 105563719991326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 117661435084876) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930162339885) (lf 7305739390291907379208) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 30238650327059) (lf 94568939372588) (lf 118760409694256) (lf 30238650327059)) (node (lf 103916265447573) (lf 112161460944936) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 140754333843470) (lf 64327135158341) (lf 64327135158341)) (node (lf 974963) (lf 1062968268711362572) (lf 974963) (lf 974963))) (node (node (lf 14765490324) (lf 131954482479182) (lf 1153051260133146692) (lf 14765490324)) (node (lf 101717107974313) (lf 819750795330633774) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 3195157) (lf 1044953870738718740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 1107993268392067104) (lf 4764852231)) (node (lf 26940786647049) (lf 1080947480969461784) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1080963973643878454) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 972858892499451912) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 783709901133471768) (lf 1153049058962374692) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 6420241649148895789096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 131956428636256) (lf 5302214667) (lf 5302214667)) (node (lf 62129856700463) (lf 1071975467697684488) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782161559) (lf 107214061289518) (lf 1108013059601662000) (lf 118209782161559)) (node (lf 65424767508503) (lf 8855220876281263800364) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 1130504671606538262) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818216) (lf 118756785520654) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 53330676293663) (lf 16107724912) (lf 1153052359779008582) (lf 53330676293663)) (node (lf 499763) (lf 8855337970971087274030) (lf 499763) (lf 499763)) (node (lf 778319) (lf 1130533261190987832) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 9076545764274534137878) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 9076861016248450646038) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 92369177608216) (lf 1153051262549065832) (lf 99517413531813)) (node (lf 4362575917) (lf 131953073193006) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130537660177088582) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 140753326932000) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 7084324430306089467934) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 1008911876090347584) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 738665108900970504) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 900806791725080606) (lf 972886382303821862) (lf 1204243)) (node (lf 91882494649641645491191848) (lf 6715425583125804515368) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15906480269) (lf 1130537656016338952) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792527921200) (lf 882782497342226444) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 1071975470918910008) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 130849265942555) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 1153022669206519822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3350935) (lf 828753594659684384) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 6715425574329711493144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 918833285667848244) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3244399) (lf 118758262046756) (lf 2885804043)) (node (lf 26941055131685) (lf 98966650126366) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 13422411848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 9002758780282980319240) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12147925139) (lf 900812289282998307) (lf 9076870032243798425638) (lf 12147925139)) (node (lf 31339638579237) (lf 864783493069537320) (lf 31339638579237) (lf 31339638579237)) (node (lf 1974477) (lf 1130538755796418572) (lf 1974477) (lf 1974477)) (node (lf 16577880243) (lf 1098955282677366796) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007049) (lf 109956397858883) (lf 1044953873959944260) (lf 119309428007049)) (node (lf 35737953542185) (lf 123156845821996) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 1130537657895387172) (lf 778267) (lf 778267)) (node (lf 3522827) (lf 972859992816402452) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 17180262432) (lf 11074117765)) (node (lf 1384489) (lf 864774696573861912) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568160) (lf 7896071254737473241142) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 6051171642093026263048) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3359103) (lf 8781541981979301953572) (lf 11610988683)) (node (lf 1062952877763625100) (lf 918821190637289502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638012101) (lf 688206) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84022336846697872777953286) (lf 1008900885470511148) (lf 118760543928368) (lf 84022336846697872777953286)) (node (lf 134702859460773) (lf 1008898681950863400) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 8781713105571002810380) (lf 7986896983) (lf 7986896983))) (node (node (lf 18144022421519) (lf 131954482479188) (lf 1044953874094161990) (lf 18144022421519)) (node (lf 101717107875993) (lf 7379562416274619760686) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 138001997414448) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 9076861015148939018260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062958370958917664) (lf 9597689991)) (node (lf 57727112224777) (lf 8855401009271242670104) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 6124994647185017716744) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863667727) (lf 878307490654584856) (lf 1153052357497307172) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 7379472340983537303592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679437) (lf 1130484879457419272) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 8707908112678497615880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 1080971124630487086) (lf 140753461166128) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1130531059885998102) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 6125057700878335901710) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1297089473536073758) (lf 6641539518842936737816) (lf 1071984269159415912) (lf 1297089473536073758)) (node (lf 516123) (lf 7896125293534955274286) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 140754334187576) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 1107967979624464406) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1153056754604359702) (lf 1335429)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 1153056760107286632) (lf 125906229469349)) (node (lf 1581245) (lf 819754093865517108) (lf 1581245) (lf 1581245)) (node (lf 843843) (lf 138004548747372) (lf 843843) (lf 843843))) (node (node (lf 11342520455) (lf 3342691) (lf 140753863868448) (lf 11342520455)) (node (lf 1044936279962468488) (lf 94568603549726) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217785703672605851654) (lf 1080969471202066496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 972867688592605192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 1044953871946678310) (lf 14161191059)) (node (lf 11216124835161333661736) (lf 8264952085320225423400) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 43435743043599) (lf 1130485979237498892) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363561) (lf 1098955282677235724) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31338296188937) (lf 13087719478) (lf 8707908139066776682552) (lf 31338296188937)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 138005219033120) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 8707754993589701623822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1062940778772611104) (lf 4630585349)) (node (lf 127005338443943) (lf 810731501447970840) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 98961684283444) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 140754334613612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3441009) (lf 1107975676205858852) (lf 13624254603)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477237857281671176) (lf 117661166649416) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906726091) (lf 891787497708060680) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925125) (lf 783720904101576748) (lf 882806686598234160) (lf 12147925125)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974497) (lf 1130494775464869902) (lf 1974497) (lf 1974497)) (node (lf 7852679253) (lf 972885281047347212) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684850667656) (lf 13423370312) (lf 1108004268743245892) (lf 972878684850667656)) (node (lf 3825639465) (lf 810743595673223214) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 1130504672680280102) (lf 1810643) (lf 1810643)) (node (lf 3260685) (lf 972867689397911572) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 1098979471933243424) (lf 13221798021)) (node (lf 57727112241189) (lf 900803493592891416) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744825) (lf 900819986267308086) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 972855593964519432) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155205) (lf 3473791) (lf 1062968270321975332) (lf 1155205)) (node (lf 61026184060967) (lf 10603839518) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 15033172046) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301523) (lf 13087637548) (lf 127557845188656) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 123156577386536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 1130531059751780372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805928128694) (lf 7231799294908138962958) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 105014031999119) (lf 1080981571400237142) (lf 140751985492038) (lf 105014031999119)) (node (lf 106115288604825) (lf 7896071250339426730030) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826911) (lf 138004682096688) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 738672805482364950) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 129756868476960) (lf 10134610055)) (node (lf 57728185999369) (lf 6346436652957855711262) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1153003977105915912) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105864873598982) (lf 10939990040) (lf 118758396264486) (lf 9961593105864873598982)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 1130494775062216712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080995317913796782) (lf 9076861008551869251592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6715326495144419672198) (lf 878301994975412276) (lf 7305793459875714990136) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 7379517379178834346028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1130538756467507222) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 8560027918612425900046) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 319523) (lf 711652309645639704) (lf 1071986468182671468) (lf 319523)) (node (lf 1548467) (lf 963865983540903982) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348640) (lf 138003206406212) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375401) (lf 8707745990788493377558) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 882795691481792544) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7084333434206809341976) (lf 1153055660864077932) (lf 8412490009117514285188)) (node (lf 1564735) (lf 864790089736650804) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 135254426697755) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3309929) (lf 972868789983297572) (lf 92919001325701)) (node (lf 3154468875) (lf 783713201815928862) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575462789314) (lf 8855446067257749012544) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388457) (lf 1153011673687425032) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 10603749406) (lf 1108004266729979942) (lf 1220629)) (node (lf 12282405043) (lf 7527091329569755938856) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879339946054) (lf 137998104920076) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175177961) (lf 972867688861040652) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715094462613) (lf 105558753960000) (lf 1153051259327840312) (lf 101715094462613)) (node (lf 31339772813337) (lf 8265060173910305767468) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374549144) (lf 137999715532836) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 1071975468100337678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 101158828245024) (lf 2483200005)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 963869282075836468) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 140753461166107) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3408249) (lf 8707691955289546227748) (lf 1155085)) (node (lf 130303739125925) (lf 864777995511398430) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 963882476215320652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1071931485487235080) (lf 1941613) (lf 1941613))) (node (node (lf 17044108140551) (lf 819749701120606252) (lf 1071957873766367280) (lf 17044108140551)) (node (lf 93091568025198314593222676) (lf 8855337967672552390696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 138003205963790) (lf 7718215763) (lf 7718215763)) (node (lf 16443654324) (lf 8707754992490189996044) (lf 16443654324) (lf 16443654324))) (node (node (lf 12684796045) (lf 13691543628) (lf 1153049061109858372) (lf 12684796045)) (node (lf 4362543129) (lf 7084369475098456277038) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 8707745989688981749780) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 118760409694240) (lf 2617319431)) (node (lf 31338833174537) (lf 7896125281440327368728) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 109963377180726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1152999579059339272) (lf 15369543845) (lf 15369543845))) (node (node (lf 1679501) (lf 878288798956634136) (lf 140751985213476) (lf 1679501)) (node (lf 34637770711055) (lf 8855401012569777553438) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 15033172052) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 864786796906020910) (lf 135254426697776) (lf 100615985504407)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 140754333892628) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913385) (lf 738668406630514702) (lf 7986913385) (lf 7986913385))) (node (node (lf 122058542669966) (lf 15033172035) (lf 9003074066341757288518) (lf 122058542669966)) (node (lf 833265998702641304) (lf 7527172397661583638574) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 7231871356900223533078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 17181638688) (lf 13355901063)) (node (lf 128104447402149) (lf 7527028273677414498334) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 828737101985218568) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 774708756708950046) (lf 140748628820006) (lf 11745222791)) (node (lf 35737416622121) (lf 6715398561528040243240) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124504285601103884) (lf 1130511267736879112) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974385) (lf 1153052355618258952) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551489900678) (lf 963877534721294388) (lf 8781532985775163473976) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 100067101294636) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 16844718112) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419248833) (lf 972868788506902542) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1466531) (lf 6420223625954293252120) (lf 1108016364713328750) (lf 1466531)) (node (lf 1564843) (lf 963865983540953134) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 1130537660042870852) (lf 15101321433) (lf 15101321433)) (node (lf 3359023) (lf 1153030366324899862) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8707908120375079010326) (lf 90119)) (node (lf 88255274378863047984037892) (lf 7895963151853741735960) (lf 8781713156148537688168) (lf 88255274378863047984037892)) (node (lf 1126004373065187498) (lf 117659421818926) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17248821469) (lf 1130531063107223622) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740061028098481635332) (lf 3440993) (lf 1071986461069115424) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 92369580261406) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 112163071557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 1107960283042938888) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171593) (lf 878301993499017246) (lf 8707745999584586399782) (lf 1171593)) (node (lf 62126769446957) (lf 8264925063722461151272) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 1130531058946473992) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171752) (lf 972859992279531532) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759301653) (lf 900827140072210486) (lf 1153030368606601272) (lf 31337759301653)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 14495776795) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303352131776) (lf 118756785651726) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1107975676205760544) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8264925054926368129048) (lf 1153056760912593012) (lf 88858040197222780681601030)) (node (lf 4228309039) (lf 8855337974269622157364) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1130537662458789992) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 828752495148138532) (lf 7379454317793297612932)) (node (lf 15772016811) (lf 810734799982854174) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 963880277192065096) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 972868788104249352) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83418980840614172431630340) (lf 819747502097350696) (lf 9003074048749571244070) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 7379562412976084877352) (lf 16308920467) (lf 16308920467)) (node (lf 1679561) (lf 1130533258238197772) (lf 1679561) (lf 1679561)) (node (lf 16577896691) (lf 828739301008605196) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 12886237248) (lf 8707755023276515573828) (lf 101715094446217)) (node (lf 31339772715033) (lf 1080958476085788716) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 1130531060825522212) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 1153051256509267982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 130849266073632) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 100065759117336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 7379562420672666271798) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852564517) (lf 972854494452875272) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 1153029267752779812) (lf 9887797121270128132100)) (node (lf 1062944631225090188) (lf 7527172388865490616350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429734148749317144620) (lf 972878683709046792) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 47830836371475) (lf 94563637682220) (lf 1044942872669356080) (lf 47830836371475)) (node (lf 101716973625493) (lf 1008898681950814248) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1130493676355878932) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 1108004264985149452) (lf 974935) (lf 974935))) (node (node (lf 14765490316) (lf 639043) (lf 9076870048736472842308) (lf 14765490316)) (node (lf 101717107974297) (lf 7896026214343152943150) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967398977738) (lf 140754334040102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3277077) (lf 1062968269248233492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 140750642249760) (lf 2617434119)) (node (lf 57727649128485) (lf 10201186328) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 12214452278) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 8707529810309797806088) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 783715955561054232) (lf 8781713118765142343716) (lf 1171471)) (node (lf 131404458746023) (lf 6641602578033813061672) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 138005084799003) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 1098997065461956616) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615985488019) (lf 963877534318641198) (lf 140753058463792) (lf 100615985488019)) (node (lf 30239992635415) (lf 95669054717996) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996332616565440534) (lf 1130511268676403222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1693418338862825528) (lf 1062927584633028622) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 53330676293657) (lf 6198817661073102192664) (lf 9076897071433748742214) (lf 53330676293657)) (node (lf 499755) (lf 109962840309806) (lf 499755) (lf 499755)) (node (lf 6375989279) (lf 1130534360702631992) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 1153012774138593302) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1153052356557783062) (lf 1106053)) (node (lf 95119098552453) (lf 6420241640352802766872) (lf 9076870068527682142312) (lf 95119098552453)) (node (lf 4094074925) (lf 7084369478396991160372) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1130538759688732742) (lf 942181) (lf 942181))) (node (node (lf 9740205152083657170950) (lf 3539297) (lf 1108016358136594464) (lf 9740205152083657170950)) (node (lf 1044936279962468516) (lf 7527046288075924013086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834058006599) (lf 1080969471202017344) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 918821190502735902) (lf 8707755006783841157158) (lf 1543675923)) (node (lf 11216124826914795126824) (lf 7084360464600666636328) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 130305886822541) (lf 1130538755527983112) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 891789696731185164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619751945) (lf 1008906383028650038) (lf 1098997068683182136) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 900814488709169196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 138004682096672) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 972885281181564942) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3375425) (lf 882796790993436704) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7084360455804573614104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516143) (lf 7896125296833490157620) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 1044925280483147812) (lf 80396297311661228071944203)) (node (lf 33538393350181) (lf 7084369466302363254814) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 1080973869248577608) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1153012773199069192) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876933) (lf 900827139132686376) (lf 1153052357631524902) (lf 10268876933)) (node (lf 31339638464533) (lf 7896071247040891846696) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079625) (lf 140754333827084) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 140746883989516) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 109964249645128) (lf 1062968272469459012) (lf 828746454143238280)) (node (lf 35737953542169) (lf 131952938975276) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1130538757407031332) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 8707538824106122330132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 118759604289568) (lf 13221601413)) (node (lf 26940786663461) (lf 864774696976515096) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779502624) (lf 8265006136212335362102) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638241477) (lf 6124958618387998687240) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758472331) (lf 3383707) (lf 9002902910864219226148) (lf 13758472331)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 1080981565829988430) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 972885280778911752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517438318590189256710) (lf 1080958479508570156) (lf 1044943972181000240) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 11274977320) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 1130511268542185492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 9076861010750892507148) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664369572614550798358) (lf 1335380) (lf 1062968272603676742) (lf 86441664369572614550798358)) (node (lf 106115288703145) (lf 7527136368864564609070) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 16846094384) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 118757322391574) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 1107994367903711264) (lf 10134560903)) (node (lf 31339370061833) (lf 117657945423896) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 7305586267904576503816) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879698046982) (lf 107212584894488) (lf 9076897052742051069988) (lf 9961448981879698046982)) (node (lf 1071952929991475342) (lf 7527046293573482151976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 1130485978969063432) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 1153049057083326472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 11677319203) (lf 1108019656671526960) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 810742496161595436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1130533258909286422) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 738668407435853838) (lf 2056435) (lf 2056435))) (node (node (lf 10625756967207516225560) (lf 7084261376612771282968) (lf 1099005866923688040) (lf 10625756967207516225560)) (node (lf 417835) (lf 8265060175009817395246) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 891820483057057819) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 972878684648570902) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 747687700647411744) (lf 1597573)) (node (lf 125905692565637) (lf 94568200896536) (lf 9076870070726705397868) (lf 125905692565637)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 130856380121115) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004103) (lf 3178857) (lf 140753998102560) (lf 13490004103)) (node (lf 1044936279962452104) (lf 6715398556030482104350) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 98531217821732469624815622) (lf 12885590080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 8707601867903835865096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 1008895937332641822) (lf 1062968270456193062) (lf 12013723795)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (node (lf 61029271330887) (lf 137998104789004) (lf 61029271330887) (lf 61029271330887)) (node (lf 16175194345) (lf 1107962482066194444) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330428900450345598996) (lf 900827140743299136) (lf 1153049060304551992) (lf 10330428900450345598996)) (node (lf 1515577) (lf 918828887218683948) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 17180131355) (lf 123159866687688) (lf 123159866687688)) (node (lf 3449251) (lf 1153030365788028942) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1071947978161569824) (lf 1409392645)) (node (lf 100616656707719) (lf 7896017195049270280216) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 963869282075787316) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3457393) (lf 140748494602276) (lf 11476787339)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 8855446071655795523656) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 118756382998536) (lf 15906726059) (lf 15906726059))) (node (node (lf 810731505810817156) (lf 783720897659125804) (lf 118759604289584) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 900812289685913640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429390024) (lf 1130504671069667342) (lf 131956429390024) (lf 131956429390024)) (node (lf 7852433461) (lf 8707745985290935238668) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850651272) (lf 112155823800387) (lf 140751985475652) (lf 972878684850651272)) (node (lf 3825639449) (lf 810743596075876398) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 8707601874500905631764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1107986671322202144) (lf 1105927)) (node (lf 31339370061863) (lf 109961363914776) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728441) (lf 7896107283534492270646) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 8559928836122088685576) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988677) (lf 3506559) (lf 1071975469576732708) (lf 11610988677)) (node (lf 61026184060943) (lf 1080950779504394270) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638143177) (lf 16107044942) (lf 15638143177) (lf 15638143177)) (node (lf 1080994218401956012) (lf 1153029265873731592) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615582834835) (lf 878300895061114926) (lf 129756868476976) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 131952670539816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 1130533258775068692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1112522164304265398) (lf 972859992413749262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 104464276177038) (lf 14362001475) (lf 8707908146763358076998) (lf 104464276177038)) (node (lf 7084382990303170461848) (lf 8265006131814288850990) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338135) (lf 138005084799024) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 7231862349700968775702) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 130856380121120) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 6715371534432717832222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 42336097181701) (lf 900825483825446976) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 738665108095631368) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 10201096216) (lf 1044926379994775590) (lf 10671480971)) (node (lf 26941189365801) (lf 8264916056523206393896) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249052438445024641036) (lf 137997836484616) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957436268718) (lf 1153051256106614792) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7895918115861830975622) (lf 864790095440904244) (lf 972885284000137272) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 7527091331768779194412) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 140754333909014) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 8781388847497343172622) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1351843) (lf 8264852997332330070040) (lf 1099008065946943596) (lf 1351843)) (node (lf 1548459) (lf 1008901980485697582) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348640) (lf 1130531062973005892) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375405) (lf 9002893895968383074326) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 118758261948448) (lf 1597575)) (node (lf 8412526037914533249156) (lf 7527055291976643887128) (lf 1153056760375722092) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 138005219836022) (lf 1876163) (lf 1876163))) (node (node (lf 11342651529) (lf 3342697) (lf 8560036937906308562980) (lf 11342651529)) (node (lf 11745468587) (lf 783713202218582046) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 123158187999296) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474212521) (lf 747672308155727880) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801122323) (lf 13087522846) (lf 140751985229862) (lf 46732801122323)) (node (lf 12148170899) (lf 819747496393097256) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423038629232654) (lf 1130504670935449612) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248952557) (lf 9002749775282748817420) (lf 17248952557) (lf 17248952557))) (node (node (lf 119307280507029) (lf 963877535526600768) (lf 1153052358839484472) (lf 119307280507029)) (node (lf 3825655861) (lf 112161729380396) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 1130504672546062372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 8707908115977032499214) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 107756703318048) (lf 4630683653)) (node (lf 127005875364007) (lf 7379517368183718068248) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144030826654) (lf 12080283700) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 140754334629998) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3424633) (lf 1153022670682914852) (lf 42334217674763)) (node (lf 130304812884133) (lf 7896071241543333707806) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 13690847308) (lf 14564270279) (lf 14564270279)) (node (lf 62129722712141) (lf 1098953083654111240) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650343447) (lf 878301994438541356) (lf 1107986671322202160) (lf 30238650343447)) (node (lf 101716973740197) (lf 109962437656616) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 9002902897670079692812) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14832279693) (lf 13690830915) (lf 8781713136357328388164) (lf 14832279693)) (node (lf 3825541145) (lf 7379517380278345973806) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 3260687) (lf 1153029266679037972) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 1044942872669356064) (lf 4764803079)) (node (lf 57728185999399) (lf 112160387203096) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922748) (lf 7896125297933001785398) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 6051198663690790535176) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758734477) (lf 756694357796782104) (lf 8707908128071660404772) (lf 13758734477)) (node (lf 61026049777679) (lf 117658348077086) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 16107044948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211047) (lf 1153030365385375752) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171548823) (lf 900815593925050414) (lf 17181638704) (lf 118208171548823)) (node (lf 31339772796951) (lf 783720898799976492) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 137998775877654) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913337) (lf 747675606019473422) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552427150) (lf 15033983072) (lf 9076861042636729712710) (lf 999903581552427150)) (node (lf 864792845495894168) (lf 900815588220796974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6376054863) (lf 1130512370469748792) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 1062977062656868384) (lf 13356032135)) (node (lf 101716168335497) (lf 756691604454309918) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 918839882334961728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 882780298318970888) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 972878685722312742) (lf 11745353871)) (node (lf 62125695688745) (lf 7379481348182792060968) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758980293) (lf 891787497707888648) (lf 13758980293) (lf 13758980293)) (node (lf 62129856946281) (lf 1153055654153191432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 1153029269094957112) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 7379562415175108132908) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 107756703186971) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248944352) (lf 8560036925811680657422) (lf 17248944352) (lf 17248944352))) (node (node (lf 1351717) (lf 6641584554839210524696) (lf 140753462034542) (lf 1351717)) (node (lf 2056383) (lf 1008901980485746734) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 1130538759554515012) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408175) (lf 1044953870872936470) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155659) (lf 3244337) (lf 1153049058022850582) (lf 155659)) (node (lf 88255274414891845003001860) (lf 8264898033328603856920) (lf 9003074085033454960744) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 1130533262130511942) (lf 17248821465) (lf 17248821465))) (node (node (lf 9740205143286557491204) (lf 3473761) (lf 1099008059235991584) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 6420241643651337650206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 105558754050112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 140746615422984) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155209) (lf 864780749256523806) (lf 8781532975879558823974) (lf 1155209)) (node (lf 62126769446953) (lf 8855220874082240544808) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 1130533257969762312) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662171696) (lf 738667307118886924) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143619768329) (lf 107214598209590) (lf 1044953873154637880) (lf 18143619768329)) (node (lf 135801968320663) (lf 8855301941074556616748) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 16846094368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303352131776) (lf 1062927584633159694) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597587) (lf 3473723) (lf 140748494503968) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 8855220865286147522584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228309023) (lf 109963242962996) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130538761970434152) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3162479) (lf 882795691481890852) (lf 1138699)) (node (lf 8633859947400709554314) (lf 7896017198347805163550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 1008916274136858696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 8560036922513145774088) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876947) (lf 878301994170105896) (lf 9076861025044543668262) (lf 10268876947)) (node (lf 8929043885775664726162) (lf 7527136365566029725736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079629) (lf 1130534357749841932) (lf 16175079629) (lf 16175079629)) (node (lf 16443662515) (lf 891789696731316236) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280490633) (lf 12885450816) (lf 8781541999571487998020) (lf 119307280490633)) (node (lf 3825655849) (lf 11543412780) (lf 3825655849) (lf 3825655849)) (node (lf 778323) (lf 1130533259848810532) (lf 778323) (lf 778323)) (node (lf 3457291) (lf 9076870019049658892302) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 134148203610144) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 7379562404179991855128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35737953509409) (lf 7527136373262611120182) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778560549) (lf 8707493781512778776584) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006484530044932) (lf 3219847) (lf 972886382169604132) (lf 1207006484530044932)) (node (lf 1062952877763674252) (lf 900806792127774750) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 8560117987306438590472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832446984211) (lf 107213927120940) (lf 1062957271447273520) (lf 47832446984211)) (node (lf 134702591025317) (lf 1080956277062484008) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 1130494775867523092) (lf 64327672045637) (lf 64327672045637)) (node (lf 974903) (lf 8707908114877520871436) (lf 974903) (lf 974903))) (node (node (lf 120958896734348) (lf 117660831105108) (lf 1153052359644790852) (lf 120958896734348)) (node (lf 106115288719529) (lf 8855256906177794457646) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 138001057775664) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 1071975468502990868) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 118760543928352) (lf 4764917767)) (node (lf 31338833158153) (lf 10201235480) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 12214501430) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 8781316786604770230280) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750411) (lf 819744752580083736) (lf 9076861023945032040484) (lf 25840603750411)) (node (lf 131403384938639) (lf 6715389554328785485864) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 1130480481410842632) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 1108004264716713992) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 1108015258624950320) (lf 118208171532435)) (node (lf 34638307581975) (lf 6715425585324827770924) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1130512368188047382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 1071934784021987342) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1297071879269629976) (lf 6346391613663047041048) (lf 1153055658313941062) (lf 1297071879269629976)) (node (lf 499739) (lf 918829986730311726) (lf 499739) (lf 499739)) (node (lf 778271) (lf 1130537659237564472) (lf 778271) (lf 778271)) (node (lf 3162407) (lf 118757322522646) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 9076897045045469675542) (lf 1138821)) (node (lf 125905692598437) (lf 6715389545532692463640) (lf 1153052362060709992) (lf 125905692598437)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 140754334302278) (lf 827459) (lf 827459))) (node (node (lf 9740205152083657170948) (lf 3195235) (lf 140753461166112) (lf 9740205152083657170948)) (node (lf 1044928033423917192) (lf 8264916051025648255006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 56630151028807) (lf 12885540928) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584161833) (lf 7231862342004387381256) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 107212987547678) (lf 8781541983078813581350) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 7379508369780556333096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854107422429315212) (lf 140754333794312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363565) (lf 1044912086343483404) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31338296188949) (lf 12215148598) (lf 1108004267937939512) (lf 31338296188949)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 138005084799008) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 8707745986390446866446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 118758396182560) (lf 1409359877)) (node (lf 100617059377319) (lf 7527082313574408159256) (lf 100617059377319) (lf 100617059377319)) (node (lf 516127) (lf 8855355988668131672116) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 1108015258624950299) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3342703) (lf 1062939679261065252) (lf 9597722763)) (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477237857281687620) (lf 13422461000) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13355938164705535279146) (lf 828737101985349640) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12147957909) (lf 11275624488) (lf 9076897053841562697766) (lf 12147957909)) (node (lf 64325255864357) (lf 8265006128515753967656) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843401) (lf 1130485979371716622) (lf 1843401) (lf 1843401)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 963880284506996808) (lf 1071975471724216388) (lf 972861642219094152)) (node (lf 4362543157) (lf 6715425586424339398702) (lf 4362543157) (lf 4362543157)) (node (lf 12765570287955020955674) (lf 140754334023716) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195149) (lf 118757188173844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 1044936275599491104) (lf 11074183301)) (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238511067168) (lf 105565330604086) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241445) (lf 7231763262812585050120) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 3408255) (lf 1153030367264423972) (lf 11610988683)) (node (lf 26941189349415) (lf 86867056377886) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 14362001486) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152652) (lf 8707745983091911983112) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84023517546404981246148614) (lf 1080971124496269356) (lf 1062958370958917680) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 117659019165736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 1130512368053829652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805928259798) (lf 1153052355886694412) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572614550798350) (lf 688195) (lf 1071975471858434118) (lf 86441664369572614550798350)) (node (lf 106115288703129) (lf 864786791201767470) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 138004279394352) (lf 1843421) (lf 1843421)) (node (lf 3440927) (lf 1062931982679539734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 140750776483872) (lf 11208302727)) (node (lf 57728186064937) (lf 123155503644696) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 972859992011096072) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105863866925062) (lf 1008895936929988632) (lf 1153055656032239652) (lf 9961593105863866925062)) (node (lf 1071961176664260750) (lf 774711500119310376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132458639373) (lf 137997836353544) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957436268774) (lf 8781713103371979554824) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118209782210711) (lf 11678277678) (lf 140753863868464) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7896017206044386557996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1130534358420930582) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427))) (node (node (lf 1297089473536073752) (lf 7526983234382605828120) (lf 1108013066178445416) (lf 1297089473536073752)) (node (lf 11584834534455200006170) (lf 112161863598126) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 9076626829067826954262) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 90163174998048) (lf 1138823)) (node (lf 6641602578041397330052) (lf 6641611576436974796824) (lf 1153052362329145452) (lf 6641602578041397330052)) (node (lf 1548469) (lf 7379562419573154644020) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 138004682965102) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3211625) (lf 747687701318516772) (lf 10268778629)) (node (lf 1400875) (lf 7084333437505344225310) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 8855401031261475225664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 8781388844198808289288) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161207443) (lf 10603487262) (lf 1071975469710950438) (lf 14161207443)) (node (lf 3691421747) (lf 7084369471799921393704) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 1130493675819008012) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248952559) (lf 6789140486433576091660) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330428900450345582600) (lf 918841539252813888) (lf 8781713129760258621496) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 918828887621337132) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905540248) (lf 17181925408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 1044953870336065550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1107976775717404704) (lf 2483134469)) (node (lf 127005875314855) (lf 8264952076524132401176) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 1080962874132250676) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1108016358136594459) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3482023) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 7527136360068471586846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 123158724870216) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 1044909887320358920) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1044936275599491120) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 7896107275837910876200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1130511268139532302) (lf 1728595) (lf 1728595)) (node (lf 16443654372) (lf 1153029266142167052) (lf 16443654372) (lf 16443654372))) (node (node (lf 253979) (lf 112163272949836) (lf 8707908145663846449220) (lf 253979)) (node (lf 35737953443865) (lf 7896017207143898185774) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 8707610881700160389140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 140749836845088) (lf 1006706695)) (node (lf 26940786663433) (lf 918817892102406168) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304824) (lf 8265042165009354391606) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 8707502788712033533960) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472325) (lf 3539327) (lf 1098997067341004836) (lf 13758472325)) (node (lf 25841409253391) (lf 10603888670) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564270217) (lf 14362001492) (lf 14564270217) (lf 14564270217)) (node (lf 1067481769849749676) (lf 972886380290555912) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879251) (lf 819750800632234030) (lf 130856380121136) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 6715398563727063498796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 1130534358286712852) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805122822326) (lf 8707538820807587446798) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 122056462221454) (lf 14362894422) (lf 1153049061244076102) (lf 122056462221454)) (node (lf 864792845495992488) (lf 8855301942174068244526) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338127) (lf 138005219033136) (lf 6510338127) (lf 6510338127)) (node (lf 3244321) (lf 972867689532129302) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 134154915053600) (lf 13355835527)) (node (lf 101716168335525) (lf 7084306415907579953182) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042086981) (lf 8265042170506912530496) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 747672307484590088) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 13087473688) (lf 1098969576328527910) (lf 11745222795)) (node (lf 35737416622125) (lf 8855211866882985787432) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124496039062568972) (lf 1130504670667014152) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131957436235950) (lf 9003083039456151584776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7896026205551489900690) (lf 107214463942708) (lf 8560172056890246201400) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 819749695416352812) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 137999715434528) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014103650366) (lf 1153011674090078222) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1368227) (lf 8855148807692109463576) (lf 1108015265201700972) (lf 1368227)) (node (lf 2056381) (lf 1080959575597367342) (lf 2056381) (lf 2056381)) (node (lf 193520556818464) (lf 1130533261996294212) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391789) (lf 9076680872263355498518) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1044925280483049504) (lf 1204363)) (node (lf 8412526040113556504708) (lf 783709903281045528) (lf 9076897093423981297774) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 17181925592) (lf 1876131) (lf 1876131))) (node (node (lf 13490135177) (lf 3391851) (lf 8707610890496253411364) (lf 13490135177)) (node (lf 11611234443) (lf 7895990176750040891422) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 131954281152576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789159081) (lf 6789149491433807593480) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801155093) (lf 774711505823563816) (lf 8707908129171172032550) (lf 46732801155093)) (node (lf 16308936883) (lf 7896026211044618059816) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879339945998) (lf 1130512367516958732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 1153011673955860492) (lf 17248952553) (lf 17248952553))) (node (node (lf 101715094462601) (lf 1008911880586788928) (lf 1153055657374416952) (lf 101715094462601)) (node (lf 35737953558569) (lf 94563637772332) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866572952) (lf 1130511269615927332) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227913) (lf 1153049057485979662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 14495907872) (lf 4630814725)) (node (lf 127005875298439) (lf 7896026202248525037592) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130538762775740532) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217674757) (lf 3449251) (lf 7305793448880598712356) (lf 42334217674757)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 963882476215369804) (lf 15638012103) (lf 15638012103)) (node (lf 59930564993069) (lf 140746615554056) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47830836387863) (lf 864785697394393132) (lf 140749836845104) (lf 47830836387863)) (node (lf 134702322573477) (lf 918826688598081576) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1130534357884059662) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 1153030365653811212) (lf 16443539636) (lf 16443539636))) (node (node (lf 12617678988) (lf 13691805772) (lf 9003074065242245660740) (lf 12617678988)) (node (lf 94298575369917379513745432) (lf 7527091332868290822190) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 8707754996888236507156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3490127) (lf 1062957271447273504) (lf 1543626759)) (node (lf 57727112241161) (lf 963853888912998424) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441922744) (lf 112162400469046) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 878294296514854936) (lf 8781695104366632828964) (lf 11610988677)) (node (lf 91276186993368266130636814) (lf 123155906297886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 123159664394326) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1044953869933412360) (lf 7584211023) (lf 7584211023))) (node (node (lf 100615582834823) (lf 900815587818102830) (lf 1062977062656868400) (lf 100615582834823)) (node (lf 31339772698647) (lf 7895990184446622285868) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986815033) (lf 78068547059726) (lf 7986815033) (lf 7986815033))) (node (node (lf 35736342749209) (lf 16107462768) (lf 1153051260267364422) (lf 35736342749209)) (node (lf 864792845361676440) (lf 900815588623450158) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778327) (lf 138003206307896) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 972868789043773462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 1071984262045827104) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 7895963155152276619294) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 918839882737614912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 891787497707929608) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 62126769446959) (lf 7527055300772736909352) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980237) (lf 1130512367248523272) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946225) (lf 972855594232954892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 12080144436) (lf 972886383511781432) (lf 1253401)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 138001863180320) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248944320) (lf 8707610878401625505806) (lf 17248944320) (lf 17248944320))) (node (node (lf 29140078370853) (lf 6715371531134182948888) (lf 1108019663248212084) (lf 29140078370853)) (node (lf 1466539) (lf 1080959575597416494) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 140754334285892) (lf 17248821471) (lf 17248821471)) (node (lf 3457327) (lf 1062968269382451222) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a29d3c847274608a2926c00d003a4932420c841031623143cd808aa74b4a6c42153a390fe1fba9d0c67d0eb218a437c45718ae215b42e2539fa60222529cec2d304514c2e36885b98c521cda2c4c46d09764c2a2c3c5870b7216229cdc07d25654e6632b930ca72f11ac926539586d24df29c9c66f0ac212529c8c89b01164e3e43f87a2a71b068403680a487231a0c03884a0871f0e3c1fc8390a717017c0e5814ca713192c35352f183e24bc29bec1f326f94e1e0f982d1045203b49c2c7eb0f7722e43dd53838aea12829c0c011001a05ca9bfc1f304b608a4992808aa6fb199c032822a893711b424d47ed83e604340c2835f0456053e0a787ed115a1f221acc077093d0d561ac83f306a94a6603e9298a6f705742f68584a6f315cc24d5377899619343505375983e05ee204840b16e105de0bd801902ed413e9ba9377203e099c827537784d609cc80c53759d0639ec1348e74a6e707d40258216a6e310842ed85a48e7f0ec41cc83ab14751cee1de83b914591b6639f861b0e751b5636c86190da94dbe39a8c94a6db0a64171536b8cb6087a9b4c11900514d9e39293658cae1ce29b1c3f126c317ac0ed4249887210ec124535f886e0e229aec10f02e94d6e30b86190de12276415889c840b07c401b82b504094d6608781348eaf043c05780288ea71d4c3118756a6af07dc9aac68504914d4e1fd82c2a6a30fd41fd845ca69f235c414c3ef106a20a29a6c36f11a2206e45f881aa69711ac32d8488a6931d443a783870b054d1e1be8582a68b07e414f8028a62f017498b53438cea1bba9a0c36104554cfe2198456a67b0b34379533b803618ca99cc673266f1194249533588d6121400784e8a31f47fc3b0918ea66719fc377533188ca01a424a532f80b601a476d532d8eba461a995c1f70d0218ca994c1f3030e0da4042932784564c9637b879aa647045c2b68540a64309f4340806f04894c7e04487dd8fba4c76463879c900f22e4403531b8d2608a498cc6f71129200e4628802a62f1194249931581124c4e42088c50f35232e46588cd10c54c463ad8d8ea61f1d6c6eb4d599bce0cb46ac4867917e219a986c46b09a24c2e02384868e5318cc3b687290b894c2626786a0a60f19d4351530587520eec622420983e24a4410448bd883e11223cac79511794c0e231847aa603231442052ffa5fe4c04818824d203d4c06132825920294bfe80b904104a640a297ec00501894bee1b08b18a5f307c410252f785d21bca97ac6750d414bce3d887dea5e30cb431e803b040d4bbe26f85cb09e9494621c9250a5db06dc213813d03994bae0db842b01d6073a974c7450ee116962fa844d09f72224445883089ef13dc2d284faa5cf17242f847cf8ace4a5c3e7446183ea011432c83470506087222fc46107e2117a3c6c05109051e2e005878d0f151ade35b84e8894701ec25152e58bea1ddc971d23311011f2e45f87ca894711b42bf868309454b863268480a5bf193c13d86a4a5bb07dc1bc827f048d4b6e31e8204a57f11b495f52d98ae6128296bc32308094b563af911aa5a7014409a52d1821e05e240fc8ad103d1276236849c869711ac0fa805300510cfe19f834b08094b3e25c92c0a59b0a7416047c3918e1f0a453c8c5114d4b2e69f85c4a593196c0298484907b21fc41e52c7918e1f72962c39713f912762ba84bd09394b0e25f92c18cf24ada95fc575097a1282088c11108094af608787e5809e0d3409a47558ae61d523c9c7930fc94aee2e283f7038d4ae6236849ca56f11b424f52b388da4aca954c20d00511f3695487cca48b1b6c17747d18a3a1e5c3e8485da48a217295ac6b10ddd4ace343849ea5631a1412352af83ee0922956c10f02e54aae2e7845090b32164954c8cd11014a9e14e82eea54b11b425152a388da1a1c25152a183ee1a1c124529f882611723d8c8b90f614a7646688588f8b22b43e248a39172228a40ac7250e6d1e663cc8814a537231c41c52998d0e091a435c8cd10d51e5e3cb885c8fef23243fb4873911621ca94bc79510dd4a562e8929388260712948c83d10fe1f8a2fcc5d10bf14a3e41c88c7112d4a362098456a5171a3c0ff90ac8e0f22c43835289853a0baa943c6770d411aae30b87508d531aa430b86aaa50b188c31486eea507185c30c86eea503178c91e527f8cfa1d42458c8cb119a22c245ac797116949f62f186df0ee149ee2088456a4f30f4c22b5277879e48b293ac39307fe0bca939c1f903f61012938c3af24df178c21186df24d749ac225526d853a0b1a935d2270eed48ae36f922aa4d31d6c838526784161054160526588162e4a931c82f101f2324407526188de11c42e2525f8a72159a92ec31b053a1054202525b8236065292cc41724af04bc0e15255838a070420b8134a4a70c5c1b7525182b60762927c64b0d41493632b8486a4971f6c37bc8c50fcd1bd637a86210ded492646b844910671e6441952478dc21d1c3b95245916e234a921c77724830b8c46987ff916e1ffa91fc5e70eed48f636f87768ff723343fd523b821e00a291cc82d246f23343e6523591aa1f4e44587d2a467233446552318b4a147a917c3cd245b103c22b522b8846178c3bb9229889a489e46588cd105917e6071845188320712227c5d70be90f8622883e1089d17de17f86e30e1116862fc85a10bed) (ReplayFast.packedGroup 6 0x20ec3d880c2a7e34ea431d803d112e4a6ca0f53e58cca4cda9e2c06105a2199c11453a98c761a4a9d3d3a327594e4e031867305a24c9e9939338a70f194c2425385994e1aa29bfc43325194dc613790d0a69703bc06187af0f714d260648028a5eb4a0c97a5285a50a20e2653c77b08bd07be0548035018607bc3ec87b29843294c63a81e5075a329c61085cf082e0712996c5cf03814ca6077938504514c9e42487f10451427699390ad04aa4272993c25d04de425a98cc68104894c2634384a081cf039c3c552e98d0a4d2296dc059265122ae03088aaa5ab095c9f848cd80c24e1a464c05b26fd231e12d9326918b078c9b845498cce152245fc637263122e633593a6916f014c9a548ada5aa43f244fc46b2869224e02b941a91231bfc9ff488b80b64ea2444c069278921fe232939290fb01a49f2487b8eb64cb243cc1f125b521de2ef92e8906b193498441cf836e073a101c1f1040508060f88200840f07c4103447f88c611fa0e8c1b703a107360db81cc845b07cc116422583e6089224ac465092908a60f98228844f07cc113449788ca125a056c8350159208e44588228f4f222c3d348699116222242fc88b10d1215e445885e9057222c42b47c190561f023d2c82b0f491e4643f8790908f21fc42347bf90fe1efa3dac87f0f691e3e45b878e90ab22dc42a484d916e2132425c8bf1095204645f88108d5f2324357480b9192202a3d4c8c90f5121464648850904b23344124817919a205a3ecc8ad0fb11f5e45c87d68633231c18c47af918e1eba3c4c8c50f111abe44f86ae8c2b224c30a4875912218522d7c8790b5d209e43d85ae904b21d42d7482390fa16ba405c8770b5d0fbe41283ee8f57209c1f747a990460fba18cc80b063102b63d580ac8f4f1ea4056478f8f4e02b2005c78f00151e263c4800a8f231e44005530b8ca24c2aa1cc67f09354fb603193eca75b01a49d6435988da0d629b5c1f526d54c860fb9320840b1904102532388e24c8a99cc06926711ade23786b6a5d7179497552f184d24bc23c6c46b0f1950de219927a893b01ec24e52e188d64b8295fc07b257d4b7e33d92de8e5f1db439742a783f20a9a122c1f70489090e0fb824289d311bc274421f83ea087a10ec1f5043908660fa8218843707d410d424183ee0902241c46b090512262358488894311b4250432783f60c9a2a0c4710a81085e0fa8216890b11ac242448188d61202958c079256150163419404a5bb01e496e52a180fa4a82964c46b259150d62838484a8670ffc1fd838aa8630b9c37a542f82a600a2165c6fb0ddd0b1616283f50595152612c8548a85b1314a15c071285319fc95b4391898a11b42b98390a787194c9e1525d886e4972a07c80706214f2615480c0a7770ca409a531b80de09f49dd49e5839627923f8c82b0fe14c66137940ea5cb09749e4437586ea101241cc67d0e9d15260f982d30e024c6a2a2d3190d25124e02384d1271911f62ec92e488f700f423287e90fe2231c4158839109211ec23e8495092615242a285dd09be21be2d7886f0acd4ac60fb8387256109260fb824903a9509e3e38894a84b0d8c2b08c54a77707dc9dd53798d064de2a11c88310cb232443252a380f64a8aa10c54b283f118c23e422b83e608aa9e4c1f30cce4f229d3c1f327da0b749d3535580f207dc1c39354a53307dc94c539d83e64e72a0ec5af10df21bc45f8878a5330de494c541b8cce4ea2a0cc63b0cc21c043495417806602229ddc68527755056342874ea827226c3d1c87f0f46022244ec7a5113a1a4aa08c1a90b35503e3818692a81b06949fb540ba64a02129e0c57d278150263f886151056224aa03c4a5256d4e0e03d9382a80b11b403d857f09411fb603287eca80719e424fc46d00e2127a455c2d10ce607cc2328519280622ac45788b9105621143f587c1092e08b40a480f2a807146435686ff0dd1228646388a08f6f23143db5401917222aa9ffc2b30c7e13c49e3414f80ba060c086814ea7fb1f9c18653fb803e03fa0a7c3690ac2053c9d6480383e6200a9fcc1a727ef010c05253f58dd21fc441588aea75719349d553f3800e052a410c8cd10420fba3e4c7c9115a1e829dec67927794fc60f982d100024c9411253a983e6095c9d453ef8c921ac438686d2a7db19ac28c9336a7d710d40ea53e98a962c429f3c1cb088e079a9f2c35f27594f8e2368679098e127a9f0c1f725314f7e0cc80a4a7bb104416053db8c961c4c98353d98bda4f5e21a81da890f11ac24353d588724d829e9d33727a303bc3dd8844a79f104c0df480384520c443f3c8030fcd4f36219845727970fd417453bf8cf60a0426993be8f8f23143e353c986be08aa9e1c46b009a4f0a047c1f3011d4f1e35686c6a70719e423684c327054f16232836927264eb49d1d3a3108d4f0e2868484a77b19349de53c18af2171296cc46d0cee130c96c4385a62600021c0c381070a1012447c8c7111e1852123c1f7048d4efe32686a6a68307cc02d808f8ce24d02046c6b10da500060468001011d4ef625c86a0a7770dec12353b988c600cc23e53b783364b429dac70d276719d437953ab88d64eaa2dcc5b90d9d4c7698e8838a76307cc338836904554ebe392874ea75701449d553ad83e619cc11552dd8cf64b729d5c4cf090d4c9e0f9818b06be4c9c04653a985a2)) (q (ReplayFast.packedGroup 6 0xc3c7798fa305aa00248cc86dd0dee1edc078912725ba402ca2c851923ba01f496146dd80124664306830f1de6459c02b92b3242a1e6c3d68089010a1f147a680a90dba3f2ca54818323ba402c335851925ba4ca489346dd8f8a3d34252830f1de61fdc8e084a90dba47723fbc60d0c9a0144220848521ce13ac15780c48f8b4ffc8ee830f1de61b768fb9383285918361878ef3005600c401790e71f961106142864f06bb0d1410e4009861e3bcc004832b806600bc8e083199f960c469d591f6857301f496740098f8a3d341878ef3242a015c95994c70f364c0415c800923b90ae69ff93ec81e319b444540ab865e5302004d167242a38bc95982d5061e3bcc3e28057298e1e743cd879f100e53143db80f101de002400380ab0572526c37b86dd289e51f489342b9a58e0c34188840b088e11042f38775119e23543fb87a90fa60ae419581cd040e0d743068318a98b12fca6247c5861e3bcc8b3921505aa015c959802d0152531c3cd87b701de14643e294c4a98f0c3c7798089010a062c0c891f720163f2c9c193ab23ba12a48e054c5861e3bcc8b380572566485428c94c523ba402c960818b00fa0214893879b0cda1bdc44554c58a324774a61c07b258152be33c94aea983191410354bf894a1aa23e2c4bf23b904963e28124a7ff0c3c77993ff095201348e054bd83264222a5dc64d099e1a9aa5cc35f163152de32691c0a96b4c9411454b3831a4222a58c4d50d5152be25f8358a95b19e426186a6a9530c3c7798183290a402aa4dc4c323ed52169c191f6a843508490c54818cf61a9aa3ec07d258150b6989900aa81f1a1c12252b3861e3bcc95990e704c6459a9ffc30f1de61294254947c8f7f015c3df53e9861e3bcc989c18721114ace1878ef32566449c12b9166a567092c1878ef322ce09c4904864f0cf620269f486a28f7f4fb49898086892701bc05243558a0e120a187c107061e092c1aa919904fa449c8b384932016019414492090cce0a0c8738f4d006e0abc43c87db0dee513c959430f8926402c7a691f706aa46640d5916709ae04147d190890152017c0e593ff001a01c403791dd224e0b4433980ed119a1efc12682590fde20248739209045a193c354835b04361bec1ee82a9087e0c3a9ffd1f706aa46640d584d7211204147d1849320163d348b3940d014a3f2c02281810c1e439a249d1f709ae3d348fb93ff0926470401c9167271a01148739481055e191ca5387df0f6252129ffc3552332459c1258283051209f48739209224e18f4a5387db0dee4f14959c1051f450d5695993e9281e48548b393ff224e09548fb92b309b60d543548107020a024c7a68fa3258602a403091dd0a324ca2a07d16727fe449c12a91f72566136c1aa86750e2a1aa43508287020e041431a90e71e9a3e8ca5380612496513a9ffd1f72566136ca5452b3a3ee48243b092192732470495991dd094e4ffa959d42d224e01bc8fb84d725654ffe0828fa3241248748fb860709ae1d8490c93992382526c8b3826f06aa041c7a69089007202a4223940f0a6a13ac9ff9302a81f1bec38b8693242a226416a940ea9574c0c9478692a85b482490e91f70c0e135c3b0921927324704a4d916704de041c0828f4d1f46422401c93c5088e1fa4a3f929b0df61a3498184eb0a690d568fb8355241219843329215285a47721aac65f23ee459c26d835504960984353864f21cd52a6140948b8d524fa638f921c86ab47dc26d8355224e19cc33691dd285648521aad1f709b6197c1ca8e3100de4efc140948b23824fe49c490e71f960d5490c832d27d15166a2c9088a94f00dc15792f8a94b4ebc90e54a3807a0cb410354a189b60114143938ca93f01941af822aa93b15d4a1e549ba3ee18ec31c91c1273248622d7c8670b5d526632c821ca92f0c6c21b838ca92b16c42c254938c2e4adaa48c41524d9523e0ab8118a91b01b40cf80a4a9170a1c022806f28f15226327821a8fb310cc91747b3a58e225c349460f839602a4157803700be07c408680c10f5a1ecc3da87b70f121f643f180ed0c1e079c17d92f8a7e7017c3db87c727e603b2a43c7df0f620302a42c105018202a47d1548380d219cc9ce548184ca09341309209224e4b748cc547f80c20b443338802a8fb4704326889ea75f19d49d7547b87e206faa3cc67b0c9e51de1238245043a497410d54758cb60872a39c41108ae51c61fd82c6a8df196c10d53e3808a085a3f0c07127c51f163e287e0a8db1d8490c546b825e105c2e881c2a77700fc9dd8206a8d3199c12f8228a8cf0b9c34092aea6330b9c98c4185821a06140a546b58792115a058c6b5016151962188458a8c717cc4058882a7a3018c9f682d527a103ce152863281e303cc00280f0a8c342943af90b2a74b4e949f647bd8fb21ef2a2fc6210d9d1ae635c80b181620a9aa2cc05f28b1517621a845ca8b74a0c9835459839603caa2bc3f50389515603292e4a8a705143c554518c86507a9d1c22b27461252a27c2d104515136023864d09094ca61689328a89719dc353544983aa10e421d8240a88f104c0e15445863a04629d7c7130d4142e633b93aea13b427485c909904b24292a21c5d1038151069d28494a4570c14915543f8bd6075aa1ec071257150ee326848689cb139405c54359b42171293ac43724e9506e3c887eea7ff) (q (ReplayFast.packedGroup 6 0x1e8a18ccfa3010e449c1878ef304ae0a14327802f00ae02143cd86f7289e19cc8ee94ad23ed021e1878ef31f46015c0049167266a4ca490483192332183496e827f29fe402c90c80871f96060c4f294f521cd27961318645066602143ee8206810f4ca490483192332459c1878ef305ca439c131808685cb013c2204087a652482418c919904fe183499a830f1de63e8c02b80870fc64e3ca5f8088810f002499a932924120c648cc94ff2432191496e900b0c1a0c3c77992f926264ca49048319233209fc043933522ce002450482f913f60b9499492090632466496e900b04fe021c7d1908903aa279218cd32924120c3c7798fa322ce015c136831921ce00c4a63879f0fae4eec805818b27cd4eee1878ef3297a01e49949209061e3bcc8b3826d0632439c0188fa300ae531c3ce92c7015648643258087266a002434081f729ee0cb47e5810f0d424eec7a694a70c8e132c8e053bba9f201248e088098c8e4eea18cd32910124822043d32924124cd47d1916702fe021c8e094ef23320c6487392df099e47da18cd4f7065a0c62a77c64d29fa0022043c17f2652482499a830f1de63e8c8b38057001200cc04392190c8653cc8cc94fb21ce098c042879d258e081c19994eea9f709fca7ac64f260d53ce1878ef30066002413694c70f3a4b1c05594f2810f0c3c77980331f46015c8b3817f00121a0499a9329241253ec04394f529fe46643cf87d720164f9e9f39088a9ff192ca7ec27f260d53ee32584a50d4153e6024846b0052034424454f7861e3bcc136803100ae02143ce92c7040e080432382af238214547a654f5861e3bcc8b3932924124b748cc826d02fe4cd47d180090d0253d4a7b94f3a1ce193ca7954f7861e3bcc02b8031010a1e7496382070c6a191c8e084cb0d4153d6994920925ba466499a800929e23f2c198832d2432439c32594f384f64c1aa78c19d23ed4fce0e593f2a9df3f2ca76c1a923ed53ae32d805328ed53a694d830f1de600b4a1087af27920862a10c6350cb61964a1091c0a9cf01e41bc82468693013c1a48419042d53960278659069a0872994c0090d024ca48ee807d256e538e25e91f6a9c3013424154dd896e121a994d1f7265253748e054df9e9a141c45b54dd861e132499a921d0c0e14d42838108a65319941878ef30956459c1388fa300ae38bc0198089262e1e743cd85130a2e4a6c98084952652536e05d8108a9b3014c32d84c9090d535e31e94a6a9ab10c493b54d381661adaa68c7132439533e95294b78aea47da99ac0090e2e487290ac665095600c431e889c8fef0c3c77984a5095252dc35247c58066022a004d2152566002490487c51e9a4cd43fb90e722ce532e31e86610e021ecca5354c1805a4a8e02b80888fef485400492090fee4a8aa4dc10f068a04d2951d1f725464e3c44d94c0a53309dc94c52a3a936402c1878ef32996016c02e912725464772a66c575096e4c22a65d335061e3bcc3e28f4d005a4acc044549ba66a0c3c77987c51e9a00b49598059299247dc9c7889b2936439c0049209242a1fdca60d335242a0024904866125661a4c9d4863523821324a6054c9a626022a44ec89d0111526e00492090c7a0c3c7798059266a1f147a6802d256602243ce92c7294e459a99ac0092412526c80594c921ce18f499a54c9861e3bcc2528009241212b48e094c58cb653060298486a9370024904830f1de612ac8ee849d23ed4cd63e28f4d061e3bcc01692b300b24cd4a3cd31301094cd61878ef30012482425691c123ee12ac8ee84a50f8a3d3401692b31c621e743cd92c70dee081ca3c949b2982516427e92b70c2e188499a54c18a0612043c686571f960ccc90c54798012482490a830f1de601f403b9478a9370c3c7798009241212ac8ee84a5257151e689394791f4551662b7856b0b891f160049209061e3bcc3e284a5095a47041aac04d06a904960928206a54747dc2ba92a2a85b4acc18780891de51f16a2c92b3061e3bcc0818fa300ae02243e291dd242a0024904866125664e3c44d91670e024ea434991c10c6a50b2a3ec30f29663bcaa3cc2dd28d151663e291dd061e3bcc01991c10062439c32d942d896a227a9ffc34d273b122406e821e8f8b485400492090cc24acc1878ef3273a4c5c01587c4a73b14640818fa2a65318ec99447f78e02459a3e2c30f1de600c401990e72382196c28384888a2b1934265889e801300248b392b3242a0c3c7798e310f8a477402e8515094a4ffc2548f4d23ee470401693ab1f964e743ce879b258e1bdc07891270cf601d436e90e7055e529c1008645065a48643fb9198a73b4eac7e5830f1de63d3401694b30109145690a87c523ba19ac1878ef300ba459c9598515238219349ce912705a608a43f784cb271e227c044802d1e994e7628a91c10f8a47741878ef300ba00249598e3100ea4e7436ec0530db94e7632684cb113e3d348b3830f1de6439c01880890f3a4b1c16282af294e0804575864504fe48648cc832d1f964e5e0289396913f013444f4515a42a1f148ee866b061e3bcc02e9167256638bc01993170112144428a879d0f364a6c96386f7260203c424a91271012439c32394a72653507c98185cd0a72215627c8855104d202633d864f04f620223fbc27f27111f16a5780088dbb09eca3c40f18cda4e72004d167242a) (ReplayFast.packedGroup 6 0x62c0a09199275a09dc893434ba566021c03a8073224e402c0a093ac81cf482407391dd06963d341878ef325660174255916702a300c498f94d681cf07f4003808700120c3c33f8077254a039c7a680af052a0a3ca3382e702a20ddc07f85ed03b10546a3382e702de03fa073d209001219fc0438077280e0c3c779803103fa001c959916729ae0a5414787e328ce4e3c1bc808900b2402a003d16702a20c3c7798009010e030c893805b2566001c873803101121e7496380e706920d2c7a694a729ae191c90484b923810d2e081808681cf47dc8ee80e70696002404380c3224e19cc0a8830f1de6001c873803100b64acc07286db1c5e02243ce879b258e1bdc97c8207275a08a42068317084a0a643d487fd05c60be490a84d52411039e00390e70c7a4824004863501cd0d2e1a5948b24110d2e00390e70c7a05441878ef3000e439c0188009010e030c893805b25660224081879d22ce3d3496394a682a3021c004830f1de612941a491dd09560544904434980ee50a20a8c0090cea1c543fb400780120c3c7798151000e1294a1491dd0956482433a864f067f1c54352400782a2001c8ee800929c650a2003c009000e482432780e685af152ca2841d38ab20d6c9d14007861e3bcc00480870186449c02d92b30692074c0038fcb009e53941a29219043a18e432d91c10066022c3ce929b23ee507c0d4873513f9001e0e983490012021c06191270ce611941878ef300b64acc017808b0f3a1e6c9c786f72602226c1149339092a0b340038347243218e444940078bba0c3c779802f2536508400480870186449c07286db1c5e0874029804b23823d3431d941f29d214e400387f483a70d2400480870186449c3398151061e3bcc02d92b31c62466416b855f1f9600bc045879d0f364a6c3e186f7260250849d6849506b615643b09219118e18ec8e08053043a0ca41a5801f067e074c0be434b861e3bcc017834b0216048a463d2b30012021c06191270ce646641878ef30692016c2af8fcb005e022c9c7889b11920b34449c693104f1bec37a433f801e02d419f821c8abf5394a364349861e3bcc1a4855da97a46621a4c30f1de60d241a294b31f950d269f4900b06921106a3e8fca869305440fa8087009e043c1a4821d042e18740149345015e0b1a0a8c30f1de6021c039900b26260c3c779808700ee47740a892090956002406191270ce61194039900b00b64acc07286db1c5e11043f793ad00021e743cd9301267212548fb855f0aba051c0a487f52382132407c8a788feb4a6c02d81f3006618ec3c5941f2606138c2e6851f0c171e5c4134441a5660c3c779938f011600cc01691f723823d34188c65b0992227a16bc009010e030c893867320160c3c779805b118e46620a8c64f0012039ea689306818701d498c4087861e3bcc043912701ce030c1288311009e439a061c15101ce53b416b830f1de63e8c02b80c3238200cc044879b0dee021c89389fb02a20b5c1878ef31f46015c06191c1006602243ce92c701ce021c893860b0ce6199c8ee920905ca439c8b394a71e9a0124404801925850c6602481bb24e64d220a8d19905ae0c3c7798fa300ae021c893908903260544805835f0631054616b830f1de63e8c02b80c3238200cc044879b0dee021c893815123ba19cc4fd415182a21104073810f00f652dc0bc4441861e3bcc8cc908903260b5c7d18057010e449c1ad8319a5aa459a0a8d19905ae0c3c7798fa300ae030c8e0803301121e6c3e386f7010e449c18c900b10fa0d7c46392e523ba197c904908902fe072c0d981510986156424d4319a9e2039a16bc009061e3bcc06191c1095a482433a84a923ba129424d855923ee4e0c8058087224e3e8c02b82d70f361edc3e39089030e072c9c5800701da0b448b342d7818647041878ef3095247748fb84ad24124e0c80580331f46015ca3c40c381ce021c893830f1de63e8c02b8e2f00a2030c7a6831123ee4eac904831921ce00c416b8089094a0b6e283878c85af18f4018866700ae1e743cd92c70dee21e4103889328d208ac18b840d05ae0b6c41087f5056d0c6606194de8623039c0439127061e3bcc128825b04be439c8cc84412411030e188920901ce01445048087224e199c1878ef31f4602a424184eb01861fa418c40c3861e3bcc01680c29413021c893830f1de60c4490486671f46097c25294c10f361bdc18cc88b22cd0c4618880e681871ebc06140e7810e449c1878ef31f46015c7e5802f0632466412d8191010a039c8058a090ce6199c8ee9485241128267d1830f1de6015c04391271f9600bc18c919904b6064450440e78f361f1c37b879d03e6527c1af810d0c2608940738184941302143cd86f713f7513c8b3460d865a080218ccfcb063248248b38087224e0c3c779825f005e3e8c02b8009278a1fbc9c780850112060c255900b23ee477433f92be86330c3c779802f010e449c7d18057001219d418c90e704a21834a5491dd0ce6459ca2787ef271e02244f2c4a923821e8e38a93768c1b021c893830f1de60c648738251005e3e8c02b8085010e449c1878ef30632439c128802f1f46015c3cd86f722ce513c4f286732432477432591f70012130ca524319a2ce0a1432780090cea0c3c779802f010e449c7d1805704ae0c64a5491dd0ce6222c35387ef094a)))) (q (q (ReplayFast.packedGroup 6 0x1dc3a885870db232ca657c5e7085e104422b843125ca316c6138747073a1dd44688caf0f2a4c4e39a8766a5cb104496ac12f256703640df523b81b251ca807c3170e8e088c1b6881b11a2224a22ac53308a932ce62d8c27196632bc3a381490e6a403a916c5e90b1e18223b2c68f11a21e543a38765243b1cd4657521989be147a904c075005147de3708706a3bb1b8436f8bdc98ef31dc52a51c190d217c263bc1df03c2470463b47f585061fd28e0d199196d1e862e787a098ef459c2e78c76a37f01ec956519981b20d92383c7070eed459e20c87a0a24f17ac928480988762022873c42f0eea48d40e750898d06126a805c85d0a353f762f184df103d3f2e37387769f4718843504f4d968e1b9c583481f8eee217428f445588aa14a42978cd5198e32e463884df0bc610a43a38775119e214466e85cd08e6207a779c16100513a8e2af8778903f207c27a4e6d8ece39ae3ca88d09c6333543738c0a9c5f20ac46a482390462352504c43308b915a6246856893f7178c246874d0a72158a4f2c5cf288d238e39a8cdc918f1d343ba4893885221863a38774903f02ec1b2480981fa4d823fec3d308bd1fde33d824288ab10c422a8607253d1fd602280a488ab10c422a928c8f8f0274084455f90e62352271c683093d11563e184550c0a1e84297852909c61f0c22a83c70c0a1e3c36a81c5020e4dcc3e3855f19711f1e8a991e91dbe4344158826315ed1f0e218929e8f573e5c83881cb1ff91e9e27485c48f4303640e2478f88620f04916478b96760ecc612455f8d222d522aec04f042d138e218852f06ce4a3223dc13708831d041c643bf845e0ba21b3c3c70d510d962e79292869703ac583432b8b9e0712187c07b25710ab621883c908b5079e0f382ad00d2019c73542ad83ce3a8c0328e6c83cf016402d805d1fb906f632394a6828f06649ae41238c9e039e022821a814f192c32691be810f015c0424009837a1712003c009010e001c0538123069247740738673224e09fc1a540e78aba11041df832b0012021c091834923ba039c0538007256603941878ef31c5e079c805916702fa0d2c13f9127299207c4232879d0f364b1c37b930125f24eb499b8495055a0aac1b38365028e1eac3c584e30f1d0d2e043830f077e07f4053800700120a2ca68943083cf459c004808702460d248ee81e70f361bdc1a5879d258e11ec7e5810f00e6157422083bf03fa0cac07380a7000e4acc1878ef302fa3d34057804901fe157c8e088090336056c063828a8abf0124a1d41e788820cac0f3455da66a048c00480a70cea18d4350447b8012029ca688009010e048c1a491dd000e029c2ae919904fe449c339844101ce19d41878ef31c5e157c0c191f70d4220d431a861923821bcc23d834a8abf002404381230692477405384410656039c33a92b3061e3bcc045879b0dee0d2c37986190d41157622083bf0656002409180e7014e19d4959830f1de60644045879d258e02ac90c9335249d1106004808702460d248ee80a70cea0c3c4f28ef2877f439c0048123014e193ca52432b814e0c3c1958ef2869b01cc91d434b81ce4acc0438009059a0b9c893829b8ce608a20f3c0e7285905f698f94a6824747dc26a80a681cf029c1878ef300b20174805948523b9029e004830f1de6029c02a805900b60174805912723ba1a04a6740a7810e029c8ee800929c60d22056c7170ddd029e1878ef3014e00ac019802f005a47047e58f4d01ce439c32d80ad068a4e72056c0e721ce196c90491990ec24ffc90c40a7861e3bcc90484ab0cca119407390e7000e4acc0438009285a1e743cd879f0dee4c043e38807092a0d2c0918137015a51a4893807505ce09dc063916723320d6c3b092190cb2029c0d69089009e0d34223821f02970aa418440a7810e029c0e4818502963f2c08587e4814f238c07f89e9014e514a063c07528cd02b616680e721ce0c3c7799209095650b43cd93010cca47dc37b849506961e8440f879f0fae001c959808700124224056912700ea519c13b835b22ce46643b0844724320efc32c8329243a079c0e480ff001e02bc05a821f058e1c5c30384110f0d02b69048665061e3bcc255942d0f364c0424a81230dee0d2c99b85dd271e226c3cf87d70f3a1ebc23292b3010e039400486db1c5e07cc9d68149028e1e2414d9167018e138c05688610a3d048e8448087241219941878ef3095650b43cd9301092a156480592b30dee110489393ad06b651a4166817d039201cc3ce87af0f861e7c3eb938f11360d2c2ae919922ce031c0918179034647da091c30f1de61bdca3482cf201619942559301092a156495993ad06b6021c0399199276e3f2c21281f3266e11940728e2f02161e2427187a7103a0dbc18b812282fb01cc9fd817c818f0c3c77992090956199407390e72566079c17f82f72752031c8e084eb116d15761878007072a0a4a220c08700e6039c873830f1de64824255942d0f361bdc3329301092a0d2c3d0881f0f3e1f5c3ce87af000e0024a3382e704ee459c8cc80e721ce4acc9048761243219641ad808700e6422422383bf065211040818f4c8883111c0f381c901fe003c05393c9043d0d2e2ac80e721ce001c1878ef30696157c805844104ee1572220c30f000e4acc8938293275a0d6c9db84408abf001c959830f1de6) (ReplayFast.packedGroup 6 0x535e13294d6aaa719fc95a408d8a0a023299ed33d0451554602e8494aa9f1ac4995554d88d611b426e554b86f61d42aa4c6530992551e2828484aa8b1c6ca5855438c421b5aaa0c6490e361354350553f86c22c2aa40c64d099e5202a9ec7dd0109183e0c0860eaa7712f4a14553980b2060c042553781520312a9ac05d0e0618dc13884ab0cca2272a99c6070a691e8e33a87a2aa634c7404448a5914a20f49814805a58e2012a97c379270154b62ed88daaa570b5418655298cf60912a93c2d30cda016c18687e7045154962b9838ca5970b4c9655523a64a0222a90c4210895547e13287b310f153ae343807d29d554761a38218aa3708bc1e58292aa3307e40fb82e8aa2f0fdc0e2551582ce05b401455138b3e161a11bc237051d543e15182eea98f172ca6354e98bb251f497185f2a8f310e42f6816f03b150ce31186170e79508621c815b03a94c4e2f6815d03ad21c628e879710e148762f6815d03b144f621686e72485403e21c816b03a93bce32b9397090e03840e34e6b8b7e16ec2c248db839e1f363e685f2811b1c44046480d83c6236a1f7c22f07bd0bc61f78ac9101a508463d42ed85e20fec1764cb3882e53a2656c5e128f1329e29c8824981f0ebc1d18c0e98ef13c48be4c57a8660baa5c8c5cf0bd22e42611c7751cd6308a612c1070381308e1d7931297c31d1492f4b918c122956299877e90c3173c92c480d87de31dc63d878b0a522e4c65194c119551e2e2998cb88ecb036c0e043ef882631dc5648a550eca218477985cf0386046c097878b072a0f2429981b717222cec6568c2518b210bc2f3840d0e6a53b43a38317101a20441f79233102e0a5c14c877906da2f8c36d822108660baa3c5c5cf038604bc65384570d6a2cec3c58c25083610cc62c85e7196521862098b931de61ad489e845f08ba0e541e7841b0866218462b8b3917c2308c2f3900e90c32184613513d8d6a44f462d83a7167944f635a921d0866114c89e83f910c2309ca86c12f25ca06fc1a780d30cb2086a89ecc5716722f843a383a705ea088c89e90f104871a14121521d8d6a115c93b8395184e32dc430cc5b243a1034213831710c20cdc0ff8b3c90c321844064ef39de62e4a92bd1c111253bcea86925708260f4c22b83f9184e04bc97281bf069e07d410882130e6e18bc04e80c9036a06b42ca81571de5495e1e98ca724ae3092a86c1b72a1e1ff43bd842f0bce1034209950b0d6a2f94a868c58aa1f543c209950b0d6a10bc2ed840d036e316ca7b829917c9544629f8118aa1f06dc21785e708261034a8586b517c2315ca86c29929ed542e2199278aa131a3c59e550783fe0cd2a82c5cf0c11540e30485b30b0953ce2f3842f0e9a53ca3b2ca55159231dc3b28b92a4af103c92b550188261ad2a7ec07504814776347920e8ecb104c3b291dc8e171a3c181870a8ecb1d945f282f929f91d9635a8c5b171e4cfc613839507a61d9459e51dda3ba0f242f3923d1126314a8eec413267e477491f54ffa00a072c7ce523f885e48faa7ec5e7085e0a64370877711a61ffc17180eb195553ee3be845e90c348cc43054f98df61df2a76c40d03fe0ecc19d54e9825e06fa650c65504352e3e219927694ab2b2463b94ed14aa07845c78365194253a45c94ca1882631dc56494ed14aa07845c794cf1942181ca678c7729da1bec5648a5503c22e3c20985cf06ca070c65086d5019253e4709843324e61bec8aa845729f647cc38091e90d5209fc08182f0a9f7384c02486fb2506534c9d7848523d246b434785ff0206041c93085c51f323b8408981cb00ae00cc0148fff011201e43cd91150dee4f12a7cc6fb23ba1bd48f94ca18df628248ee86f50daa485a5c7c6fb171e533c65086c10efa1b542cf91f8a5170c0c94554f78e8e0c5c9a78774a3ef0be48fb54f58ece39ac3ba54f3829253c63bc923503a153b6564845529d953be3a39012a9db32dc0f08a54a48b039492254e98d82036c65154e580f2090216fc22305bd538e218928ca9bf13e42d485f0a9a30f3c22f54cf81b64a52a64c5cb0bb217c2430c5d910c10ade14c82f9056d0aae1f682ab066d531e26f84f8a9830c1436094bf88461b7c2f187068f331e6446154bd84764d7aa5bc6d9240131de63b8ac88d931b2c3648632a717177c9c554b38e8a52a621187748d6b10c435a51c1a3822352a52c55f0acd522e1e38456a90b48cca3ec5d91125232e20c80d9037e049c0968091013a4d149bb45518a721d142a888cb0ee951e6217938aa8770354a1d546da46648f62f2842f2479519e1d583070891514e33d86a0a8a31b843bb543b819600a2a18c20b051550b63298486a843078c65b5407846a0e2263bcc7703c61e8465b53ff8bce224a92bc5cf24ad4fee26f84f2a5ab105496a53e78b9e4f9a9f4c74924bd4f9e95581c30092033c0938028a56710649594c7798ee31ea9e4c22106d94eee06c81088f4310643d053a384a243d29cec107058d4e2e3a28774a6ef03640df82c7058204b498c53358bca03ac0e8532985824c6632a821ca5cb04bc1a9519984160d42657c411141131de63b8411195e0ab422e845f08660f3c1e983950bce10bc62d8c27167a32ce8078be4995f466463b84110efa32bc1e483cf07a603640df819b0352069409681090e3a0b1c93682c5053e087407f861b0c2e)) (q (ReplayFast.packedGroup 6 0xd3a3dcc40f267d0a8e96387b881a30a8c06884e4aca7142c36a4ad9828204f456c56518db60394176564f80f20bb2b26c1f903ee0baa792d139214a0ad4792564b869e501c10d56498caa1b42b23c74d0ef105ae0b5816500510c7e3b6831eac8b0bbc17496438d02091a392c7250d561cdab20c55f0ac5580e29f85c4abcb105c0999602889b102c22654a58bbe1d3446385390282529223dc5e7085e48dc919847aa80f0d3c32c83529f0f10e4a034f6d86365792410cf87056a3db240bc8cf248d0b662129233102e0b6441045678b5a159ab1fc6e1085a4904a2842e3885a1b84171416f8bda05bc0ee563d8d061d42b1dc6850ea158de21a9276a74709a487a47cf8e9214e42f087ce9483290485693a31d6d2906b1b825f04d6425a40fc5e3103d281e5038a41165d52f60af94bca6a74d4c22c5247884a491ab1ccebf21f6094485a56379d16094c74e56358c4a18ac3774a41874e0ef452055ff8e8204dcaff563384da09c412b90feabfb10bc2f395fd247d58c636f908eac5f3bb41328e9aac5b16dcaee4c698e8a31a2b15cead1d7e0964776562983b201cc0ed5627882a04cc06f81beac4b40a47af82dd2089588eb108cf704de3412b10ccf51b8e09cc6e7561f8e6e0d42b0ec6950c65586e373908cac331cdc1ab56178b32480ab0ac68500ea0912b09c6770ea14056b09826704b64052b09ce77049e39d2b08c42d271533463738cd082f301b40bc560f80de091ab06d15722a61bf48aa540782d6501ab05cebf2bd643eab04c5df28a1581e09e836e81c7038cb02424384864a8412080790b0d05b60b681d6940f281c1db83a11641281e520839f140d1dce2d5877485b30b643b9560584160b12b01c211069d3f2e2f18fcaac031e0482555ffaba657f691a81cc88f7574c23d81ccabcf08f49445245a47e4914ac255d18b8e4962150c76f05421012a17d5d12bcd0fb60ac942e85b30fb416c836cabf71cdc1a955f9825604cc014489991321a4a91cd239039d57dea8a81d894d329a40a489f4abeb04a40144ab3948231a409f8ab2abe70c7401455ef85d657bc17740f3a4e603cc20255f180965222af7c075048d57b6105828e863f0c7c2024489809a1222af5c06f04810cf619e8404abd30d1416255e79066112aaf2c4390809578e0a485e10399578615183beabbf0edc1f055dd882e070a376c29d05851bae37586ed0c6547de21691f682fb098c0be48cba5aa232aa05c2572815563602d958cab03199cac042ab881a0aaa0a8c26502a151fe12c947e9de7195c7795451885a5142ad7c5d524bd191632295aea66f017499b5539805e54e2873c5e721cd4b9620b92e4a33310548cc54cb84ca532a90ac26b2429513e030944eaba7179cae948c78852231aacec67d2b390a6e034829aaa3b1964a8e40a78c92029a16bc03d05ad051e0368146a9bb0144a6e54cd80f653329e2c25927894de6236937890ff019c43f55db886a4d82addc5190dfe19ac16a86ad0dd1463e8c7875b0ebe4632a37c6552b755136029946e82470a1c09144d389a65132984c07d26114dae029936aabb310d490e55d78b9617d2aead2c927860b02ae9c42f0ee94d7e117935e918f177c4634ef38902174477955d18bce48dc91981cd06c61dd2ae7c5d90be54f9e20c93e6846708cc3769288ab9b22042f955cb9a4217123e7c7cf039957262f0813f0399571e17f88bcab8b17cc9718774877f10dc1df55c383b60bc2ae0c3ff07e6082c161520985d60bbc0579208ab7f17440e255bd8ab6202aaddc04b057e087a1b9c6512a9d0dc61b983e906e121c62ee853910e21592a34c05b28d156e632a82bd0435500e2699402ab6f00fc323941eab6b01b4087819902f156ce2b987528b7319442dc55b18c0e1df2ad7c333040d55663299558ab5b152c1998b108a8b1514114532780d24c9a45cc06911714cf633980690dee4cf2ad5c03f0c8e4be299dc01d267556a6265942cab3719acacd53278ce64c9aad3c7192615528e32394a2897f19e4324871b097e1a82ad2c11f040d557e340955eab4713acad0c63b2605567e339888aab3b1ac438786f0ab37146498b5599896a5652acbc6b10cfe1c4437955958a0a4b22aadc6812ab556460259590aad71924ab555938d220bc2ac8c655057e086a092c6450666049296dc67125b5563e14294acab1b095c168818b06be021c9928224aacf195cab3558ba4964be299bc4a9266d4c7e323803f263e4be2ac4c27303160002309c2510111050e0f987b70dee08a411280ed0c26050c3c455878b26163c24d55858bce073aac1c00d01fd560631b825f0d2555fe03a80feaafb48e4225540f80fa503a9ffc5e727fe48d4976557ba9ae0c36402830caaf30b4c9fe80f0aaef0e2412a835f15f555d6159870306191a9632486a4aae71c5437a5291807e191c94881bcaa8f194c02384cd2a8d55c6315861d0a621494369556f89b21aa2948d29126051ecea6b863d0f6555b604f86a6aad71c6435153b58d624ed2306d53d0c1955a633d86a2a817016ca0580f0aacf13242405565850a52c2ab1c44f28da22027d1c6491f461b4a979d2f30189558692580f0aabf1c44377555d859a201c184555b8e224ad2046c6530119556626485050901555e1bc8294a42b017490a555580d215229e8c0a90a324f429e9c06327a5) (q (ReplayFast.packedGroup 6 0x4fb698086f7278a36fc9f68db6ae7b38146fa84a91a095cee31d86391bf51486a628521116d5ce6339824d289e492cad5573785624be2b9acf39094e3cca78dc2b11e355cce97c880506255cc63009458ae5f019c2b08496ae5b19e435345458cce1512ae7c5c92b9d5cae370847cae530764178565f8746597ab93c5eb086a0762a4cc0330c7e507a104c64704114f7e1a39498a72300cc139866527224ea2844c06d00864f7a3f3c7e723a515f62be9088ae4b513ca9b87b10fd55c8e1ad93aca5fb4bf404247e79dd212a48da430b80d20b4c07887e706155c7e016971e8c2700c4309572180b65c7e12b8088a66319cc99848a589e200e44528890a033406481582511cf55c7636f8a64ae37176c2fa92e32ba50826104847ea6a710449a9571981ba0b1257cc6c115f157de21a95f6ae2f04f42138340ace30c5cb385715860a1132b89c3cf29f55c4620886b4ae1f0c14224570d88965c2e27d85a0ae130e5c22457078cf2126ab82c5a109f6599ab81d2e30b415c061d79248a69f0a649a79450aa5301d4a945145a28a12b42559140adff085c10c800d0c2e091ab7ec83307c15bde38e95b0accb077cb7b562d879659927e5c42d1f95191601d8644a4135934904414380be050a2a8c5df0aa153de21494f6a6ef10649bb4c238846308a19ec3452c5a0cf2b63c42917755b16b6296c6adf715d425056f983c22422b53d1171ef63e6c1698f84a22f445cb5390f291b3079446c48e983c623a218ec12906395bde21095c8894301ec250514d8d0e18ca244c50d09113b0e76084a71d8545168a284a9229946068bb84a923015bd6b6e96df9d9a5b7c76f56d3ada63b7c12c8ea4ade73adc75884a71d655bc630b84a0addf0fe41f88350addb04bc0da56eb8b4213ec1f056e383ea5b8ab6cc2fb2491588e12f8db0ac43108c23e426d84da5882820d6c52db140a673c904104be40a2136d62304da09c46f056e988e218bc31287510b015b9eafc81c2a1eb58cc87a56d185a65b42b72c4710c5e18943a8858aadbb5b748d584a923955b8e0fc82c2adc35b7476696df894e3b5ab6ec4ab095a468ab6dc5cb0b922fa2b6cd1351d6a099c85547c98caa1b5a18ec53f063905363e4814cadaf380c6908d031c265a6470856d58c96193c1a856d384ae09c488956d18cda200ab64d6c909055b3e1e68780ad9b172464a56cb8e92400a4dbc5cb0b9226daae2c5d92b895b2620b8133009a06fab63d0ab21e6094475a5633ac665b1c12c826f1d3d5b1eb198ea704aa3b1ab62d6c51d4a093474956c584c6095c84d56c3a6aa1602b5fc1f52d7d035e06b8028ad83187c31686d6a91f1954073431d863a523aaa1c6172a8557d602495f4ad7f07dc14556bd85f62902b5dc6530901122632984889717010cafa80a4955b2ab41dc83a314e91f362788b8a8683176c3e681cc867b0d0419e56b98baa17cab5bc9ff07462802b5ac6570e6d43d6b5a90f121ea09cc74e56b5ad6a3adc12e8eaead6b097c12d9136ad67188c2a056b1916e0d5ab57c5cb15995ab62058950ad57172c64255f3882e49ccaf98404ad5315d42ca503585aa0b4481a511785aa0b4488b56a785ba455ab52c6232d47185c39b56a183ea5a7e0fd961eab7f036cadf561f8c62187cb0f48e983c223a2b4ecf29056a42aab4dc25905355a660169534955b29dc1d38aacad2f0e8c54450fda26a43f4169918aabf7172c2e48cc091b7176c21088daa80f501cafd56958baa158a922d233246e0a7421b9244a493108c924938a8e7b18bc30e873c85c30bd41705319858e013c98c42e185320b823d4c3170f515a4e36c8ad922dd2ace9b9855d037d29a65348ab2acff196439c4ad9acfe3102534cad914d159ceb398c40ad23037c09681be84230f44108809b05151cae395832681c3174409680e0accb0554b32568f82924d32afbc5ed2bed5a3612f90faac8f10a4b235663886e598ab37c0190269224e16e90fa81c303840e0477383e6502411342d9a4661dcc16c45aba46659bc2d588928e531a0c39447a9853210343d45607862e0e6cb034297881a0a5aaffc00f003e04d29afc437045e10bc2f3935f2bfe0e2ab45c41328b95a266628bab0d82338a107c20f0589587634d961cad0f0b04b42c6b12d071954367568187360dbab3fc73519b51c9e39387388e5b1cb429f8326acfb0c5c19b567b845e10dc944526b884649aa192c76d064a1012b3cc6270c5a1bbab3bd23724664912b3ac4092ccd522e218948aac8f177cb23566f862e59bab39c39718dd33460fa81f705192fd66688c070dbe2fd2668c6e119a149e621a9278ace305049a6566f8e8e0b62b33c4232ccd506e41693c9a4664e2a14bc747052d439e232941a852f10a41ce8317036e179cae990e729ee2344072829710364f24174566d8cf218ca0b7c43902dd49d61179274a83701a4a0d829a98af10dc11783c72cda1f4c46a95d3247e1d0436d8c56acdb0f1c21785e72b0a073407281372cd359a41df566b85d60f2cb34c3ff26bd599e1d7844aaccb0c849af534d88521d349a688c6acc748dc919847b07fe4912b30c64f0589597e20e844aa48b10bc92255e3884e578a931d263066d59763258738a933012ca4c4c698e8e31a2b2dc4232501596631e8206acaf179c21781ccab0b10bcac25655882e5432b25d64b008a) (ReplayFast.packedGroup 6 0x36ec702867300d20ff4200838b115a19f47118dcf1bc20fdc1fe84571b12111c2bf48ad8eda1d3c40ac5771c2115fe16988030df61dfc71444a3850e09e46dd82831bc20ff420083891ad60d7c6e78de107ee0ff422b8d89088e313a113c2871b9e09e46dd80a3094a0a0c11384a305a60b4471183491a79128e6dd8de11ad60d7c20083fd0712129420184a306920bac16544a39b7637846b5835f08020ff41c484030afd089e14382791b760a0c6f080a3094a100c1fe8401280a389c1c58361044e128c2bfc2e90597373c6f083f707fa0b2a251c227050e09e46dd82831bc2028c25294051c4e0d8420083fd0716373c20183f72eca0bac165c4571b12111c5dd4227850e373c13c8dbb05a60b4471197651a79028e1418279050e092c1fe8401102a1bdc0518de11b76373c1138d6b094638141658391098a389c1c58bbd2df5128e05182870496205437b82831bc209e46dd8dcf044e35ac98080690ce60a6c9d6933101e2513c166835b132a15649d08e2285970a1c0518e10844f1dbc032949f06be03c432f82252e7e388a051c81526021bdc141827904961dbc1fe84012e46028c1c482cb0cce089c2518d68844f4f14333857f1ac634bc4568d7306c24eb41138d6705a613141a48d6e915b0e446b3806905364cc407882cd0ab24e846b7457f8cce1dbc251c065293e4e5411480f11bca37a41669752859709e420083fd0506028c1c4824b102a5c8c980876d1abe0b2cba88db700ce21fc24a8dc30ab21d6433e93ec8597028c13c8db90b7a0ff426297291af1028e125828704f20a0c40a97230596225c94d80a30cbe199c45697508147092c13c8283102a5c8c37b876d0146128c9e2822b06b6265469a86830afe1d6269ad30104961bdc078822b06b608a416687530ede156424a9754932b0d6c12588150dee03c49808283132a37a469a8de52eca37746a0c74d2661265612588150dee03c498083f70b6e023c6a08e392eca383499885592b6a070a251c0a3049609e414188152e464c042518db7092a15649f6975913294fb69f681051a65265613c82832e95128e13c82831b66128cba448ad84f211b4022876f0eda07d4ba786331b6a19641098dc105ae351c0cc935889470e446dc40a3915a128c456824b04f20a0c40a97230dee1dbc4ca80692ed6028c1699755aea63822051c0692eaa092c1fb83fd044e0d6c22b9763088e028c0c78e031a9e15dcada576b88061db41fe82cd05d6089c33e835b0eb25da62bb8e02932b09e4141824b102a5c8c02281f52ed236dc0318d332eaa0fdc1fe84572ec6111c05082f1132a03d40b557699b6e018c699975507ee0ff422b9763088e5dac04e80a1148d028e5e580a3143522b613c8283115a5d54bb49748aed701b40bf818f1a8e56d495680a1132a03d4a8a576980d25d9e3af8e0caec7360c0348d78aeab37740348db2915b09e41419755293a5d8c456576589820d22bb1d49d2ec65d146f45763a93a0d8470e575fab8635e2baac2790496205437b975f044e5d52bafc24b04f20a0c40a97230ede0b34baf8dc305a638e4bb0c67f0df15d7e141949d2e895d56a4e8db8ae8b1d7c6ef57238dee5c8c6d8549d898a5272b91cdc728aa35843af8dd71b9a0e442bb8dcb2e461d4a40ac283050e5d146e78dc70ec2375432c875f102a375aba2c895050609e4143824b07fa10041658de11b765d1470280692eaa1d044448361011e0e2c7088d6b0fde068442393310ab256d46a98de107ee0ff422b8d892ebb111c0c78a3aaeab0a1c13c824b050622541658dbb2e8a381433980691c4e5d5411487ef108e4cc42ac975d2eb319f4bac575d9b76388c45c975b820a34f2bacc76d0e9d5d5e30b874eaeab0a1c71382791b761dbc16682d31c465d4e33e86f8ae9f1dbc3b681f508d6196c3195745850e5d1471383911c215d161438279050611b46f0876f0eda0ff420081f50e820e2c5de86330cb21d74712573f859a1be25decdbb06c2100c1fe867f05d6388c1698bbd098a3842165c76f0b8616f42db81f5059611b4413865b0e525d12413c76f104e36cc6ed866728324ea46f286fb2665209e236876f0b861db42de85b703ea209c39486330cfe5cfcba6c75f1bf95cfea0c969b8ebe38e2acece2b283237da413c6550cb2209c33387611b81209e45f87611c590b2e022876f03ea5cfcba69751104e0b34ace969b1b6a5d249d4867d05955a6e45f969b1c0e380cb7b8e0ead371db4b4d87ef108e4cc42ac974f0ebe20e46fe574f917e4ea43af86fb250a5d3aaced7510ede376c9d486fb0e064a0c6f58de30efa14a43674827aea256746ed882727515d4633286671b6d56763b788bf2ea219f437886fb275237dcace8dfeaea322fc3af974f800e3874b7b8e42ae9b1dbc3b681f508d6196c319867d2e895d2e6d997498ebe370aba2d7451bbe37a49cc875b1bcd5d163b097452e8f1d7c70e5745a7321d7c71f573f88060ff4175973f1bba3824a0c87611bde382c9cc8e02ae7f1994b9f8de5117e38ac70b96f71c795cfe332870128321a4c31a86370c725cfcba1cdf71be65bdc6ff573f8e021dbc3b683fd080211ac31986892e7e01a416980f10fde211c99885590ea60e24ba084d1034212145f185270b395d06aa38e12ae7f37049cc8db8a64f0b4c9934d3fa7da34e469995551a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x5d3c32f867f0cfa381471388891ad625643f7888b1a7a1d5c523495980b6256260bc1d3050a028c6828df5006625843368dbb1b9e092c52387ef271e5c82523c05b0ede291c7138671045208ac16686f90cfe38146a08c0f90921e94b904a478ede1db433e927f0df20d6c166822492c319b40e98285014634146dd805b1b9e092c71180f10fde4e3c4b08df5147b00ccb9049619b76016c6e78e2301e21fbc4acd38f2e3e348c1888e108eaf01cc016802f1a461d5c6a9466d83a60a140518dbb1b9e092c20183fd094a1a7c6fa973d1c2223241758e2305a636ec336846307fa100424e93791ad60e4c713836917821d0c37286df1c521dcc5e3863f0e3a3882464c76f08060ff433f834905d21be234fc4a529891a5e1889549058d1166154974f00b6373c33f8e2308b2348c15f8e210d2b1bfcabc445988060fdc05d9599058d0d8604581931b11079e3b6874f0ea215641ad93a683a7074c051829283a725840f380a307ee16f41fe84010b8207d4327966d03a61a5433b869707160d844ac85811ae6116434f88c90eda0fdc200819d280d25666b9895918aa26163a28e4292b31d1c72148c9a60a28f41d18a468d3f303c622839d182d0d860fa864f2cda53149d041d383ea193cb3681d312c2079c3b7876d2e9e18cc1b08def00661a7c25286a10e3e383a34fc24b0eda1a7cbb4874e8d3f36dc02d8e0d2a464d021b0c3fd0802256401984a92d460e2c464840107fa0e2c12583612eca1a7c3a38984aecb35cc6e2436186c25d8e3a293a69193092c20183fd1bae370c33988c90d3e58d41758e3905a64c9c36f896a91931a844c283a91192390c16987131c715a8e4ac84a904961db43a787510ab215dc1ad8db9274f4e9c99849599bfe125e38f8d7283a75a8c4b081e7014607d4682864f2cda33fc24b974f03a5125e679867300d233d4125840307fa100434a86770cea0e2c68682eb1a12023c1b082d30fde2f1c9f688470ab21b7c24b41d3acda33fc679876f0eda18cc4ac8d0d03a615fc69ac5770e9d074e339806904961db43a781d30ea1256667a8cf30ede0ff4200874106c20e2cbb1898512b21a7c69a5763894a1a8438f8d0eacdb1dbc3b6846d2cd95d763b785c30b7a16dc6fe8def08da1ca2badc7611c315d6632d97558eda1cdaba5c7611a155d2633e8d08ae8f1d6cb528de692c325846ed974f2d46378434a973f9ae637aab91d5b12e8925860518293014633dcb918ddd095236cc125840307fa07d43278dc712c21a5434b867505d6379416993272e5f1b7c5f149619b8e36cc125876f08061db41fe86332e5e0bac6f282d3264e258436f869f12d55cbeb1a87131bd5256620183fd0db60b4c175874712b15c8e3b7876d03ea11b4b518de10c9e59b2b51c0a30d160a4ab09c4f1260550963ae87371c49353e7018df31c2e19fcba74d358dde34223e2c4ad0f893166236876f0eda07d4319865918b2353c3ac85730eda16f42e087510b0931663b68e270eb215cc70849af895612b46f747ed9c2212ac68141e788020ff41c480a3049616f42e08293044e26bc32f86950d2e19d433c858b03ce35cc72141e783ce100c1fe82eb08020e2469a96130fda4e8462c94251abd31661b0888918b24fb43708d6eac27100c1fe82eb1b9636dc704836105a64fb23f6c40307fa0bac3f68d5f1b7e0d8c2b093ed0dc231aa3f6c08f06c21fbc42387ed1ade4fb41698d60a7db1d145e247ed86c21584b978c6b0fda1b7c6ab93ab1c2d34d620183fd05d610041c48dc71b66358c6ee8de506d2158469a53a19ae6383c697cdff0952343a4d7c1f508020ff41c480a30526193c113876f0eda5d3c31982930b7a1704236858b08020ff41c48d2f135e4e849f68d0d1c1a12a46fe53ed93160d841b48d62a74333cc6db84a91b6934be236840107fa0e2412584a50d3e34bc6b98dc50b7a1704236858b1c860d844c5c745131535ce1fb83fd1acf115c3bf4d2f9b66358c6ee88891bd126be2de85c108da162c20083fd071226144d7874d1bd2370c1af8d728aff340c70184a91be5089e3b69612814709e414180a3094a089c2bf8d2f09c6359c20083fd071216f42e085830ea5359e2528391298a10041fe83891ace129c6ed876d0ec21d44b518dfa9acf10041fe83890eda37743b087512d46382a6a7c7611c7d34d61698bc49a5f0a0c11383f707fa115c69785330f022ef2697c3f707fa115c3bf8bbd9bd61d7c721457f814612942bf8bbd0aea0c3a5dec283014612942bf9405102a089a2bfc22701460a0c13c84a50afe531403683f707fa10044ca81a10aee2ef41c58457255a34d42538ddd1b9636dc7068d4f1a5e360a69ac3f707fa115c200838b1bfa36d46ed8dc91a9a35fc697c3612eb915fe1fe84010afe0e2c40a81a102ee2ef62de83fd020a076a40ad7471bbd15fe2bf89952e9e20546e649959c06129c6f948158c2e19f4701840307fa0bac25283f7094e36e46ef8e171be60b4caa3889f2e82115c6c382c71a42111c1598b588aff12940d0859a8947111ca3f4227850609e4143824b1bc236ec6e782271c0a01a433984a30afe0d6c1b08e27102a19f471180f10fde211c3a98559092e1464bad48158eda20543ac457f9bc21db42bf82cb24fe389c3ae8e25115b196439b42cb9b9e36ec20183fd05d6388c16982ca8aff) (ReplayFast.packedGroup 6 0x37d48a686591bd14c160e9808d04ee09ec0fa865b2e9e45343428ddd2ece381295ec89b271e00040c98d82a29b1dbc3b6846d229937a63b08dfa870b074c046827704f6028c3b7876d03ea341467b8cff08da1a1c1c286329acb1dbcb2486cf057e13ac67380392b41074e0e980a3011a09ec682827719ee1db46b287610e6e342a6b2c08d04f6028c0e98d0504ee33dc1c2c6592e95074e245808d04f6028c0e983851a9b1294a62973c9a830fdc1fe8d378c0e115c3c04c458ede1a04420c6ef0e2e38a21c2c08d04f6074c3b7876d070a197c337866b1c4e388c3a8822f0df10e16046827b04ee074c6f0805d04960e1432c865b1c4a37d43ae80331c4e384434485590aee55444208d6a870b023413d827703a6378402e848b04961db42de85c1070a37d401997551c4a1d7471386890ab2554442487a501164ba42bb818b1ad50e16046827b04ee37843b6974f0d0a509471341d3811a074cba78685070a1d843af97591c7d0e1604681d32e9e1a1413b97471bd1074e255866500ba023413b824b070a376c33681d3275119b60199412870b19b40468277070a291c70c8c45031635c43af8e3f1a5715dc3444c45895601749c886fb1ae63902523c76d11590e163368dfb070a05fc0c8818b1a9a4af46b243858956199412583852aa2156404684ab148e3594ba6876d0d0a0e1c3ac4a478ab21db443f94151bf919b604682770cda1d846ed466d8496023413b84ab00ba00cca09866c8d131db4a0a466d8cca4ea43b081d38df65cfa046c0a30496074c336808d19e61a246da84ad102e5d446dc8c45112e4a6c5234c45a7521becad88dc4948f023433680a319e61a246da84ad03a6092c40b8db71b72305c6e082d71a8e013c0d48345026a043c6af805d11364e3c3e281871af12566027949a902f36e460b8dc10eae1d6c6e147578eda1382344c08d03a619b43448db70b7a11ac0fa865b0b6e1dbc2e187291b86305c399c75b1b811a26051808d19e636c43368db90cb6132444f95951a325a646de43118eda58f2109c4a705ad023610988950dee028c0e9808d19ea19b41258c171a161d6c6868d0306220d6c1be937d19d90c463b695b324fe33fca418d088427028c0e9808d042633ec6818d0f0c0e5b3c39942138146074c0468cf50cda199c1098d0b1a061db43ad8d0d1a1e0c442538cff09c31a0c2b9874e8623092c3b693a928321bec684877f078e49fa109cc1703a502360e98c170cda084c37b8895062212ac12581d3011a138444587ef271e016cb8f86670ede5cec34986fb0d121d6c69487571c591a2633682130dee225412583110956199c34986fb00b6074c04684e10a92222c3f7938f2e3e211c99885590d12205c3a9867d07865674a378d26902f1dbc0038d2b0eaf0afcb2446898ede1bbc0f38e3889c312ac6a0408d8cda0c4425582130dee225433381d30496305c0468c451ba9023633682130fde4e3c37b8895062212ac42393310ab2016cb8f888b0b8616f42db85c1011a1ccc709946f2b950236ba7848b0cda074c14283c30416291c3a9875b0d120234003431184261bdc44a866d04960c442708dcd0cce37cc25693a92832222c37d8e171c06554c70946af8c7612b49dc44e18d5e531427084b51b951abeacc8e0289c3531425284b51116381a188c1d307ee16dc270873306220d140e344e183a6305c10987ef271e016c336824b09c200cc256808889c337bc6fd875b1bfe37f430395b3078e1e02109c05b0cda074c12584e1094a12b425586af182e205c10989591b9237bc078875692b311ac333805b04560d6c3b681f512b203c469b88c924fe353e705875b1c1934de3b785c30b7a16dc71a8e090e5228f63ad8e3892b31dbc2e185bd0b6e372c6ea8729261d205e40b87331b91205e07887331bde1d5e4648df88e674dac34bc05308060fdc34b46af9b9a03c46a744e183a61db44ac824b03a619b43ab92d109c2226c9c78a3d00b6092c0e9866d0eae4b4444d938f112a4c0407893c50cce08ac1ad9469059a37e469b86af272a359403987331bde4cc42ac93b7011200bc6a647338ede5d82357cdf90ede5d4c6fe44e1ae76092c02d80f10cce08ac1ad9469059a222c34986fb0d5e1d6c399803308c651a4167824b00b603c4333822b03e65c843ce938f2536568427093b88e671db46fe927f1bf11abe37a8e3489c31ccc43a84e10d5e205a968c66700b6372460b8dd5188a225c44d929b271e0b5c3e28d4902fe013c1a28135021e35840c38d7a982f1db44ac47578cda074c1258757182e3506333876d188a25646ea4c458c721a4c6e686fb2b62376260bc89b271e016c044802d1a360c446e64a478cb61dbc1a3820b1c5a34a428686d692c301cc9684959868e59fa3abc24b00b603c433693c52e9e1d5c44d938f2e3e256433f89611a72040c68f4961ae9e092c336866700b603c43ab889511364e3cb8f89590cfa19fc980822b28d20b340e9828501464cc437a871112c20c443a48d2a92c34f14b6b81031a75256669383111c2d1d5e125805b01e25d3c029866d03a60a1444587570cfa38acaa48e168eaf222c02d80f12e9e256433f875692b35d3c34495991c55222e38195808eaf5d3ca3482cd0d121bd437d87170e225604719466d83a60a14051824b03ea373c6828dbb0cda258460b846b00a6)) (q (ReplayFast.packedGroup 6 0x16f42e08e111be638743328c171c321a5c67b8d5106ba185c3a793470ea133de245876d0b8216f49748db900d20b5c41b86f726024ce49988559250a1d4c70b887f86b61b9c11646979c2214c434b8d0305960234b518b3c8d2f37cc165808d008a118498d8e191b721a5c6a8940d068a0694b3746978df6152c9f882591b9914b6698848b19ee4c442968e1129061372296d31119ee34c460b84d70a5a19b4682452daa4a33dc988966d182e14b43378d3105960234019869706ba06a431a86552a765b3c44a930110fe25646b695351ac154ee0d48741091616f42e0953b0b161662a9dcc171c4a02341ae8617068a06a4a7396d71b7620dc1ed86f706b6373c12b93aca62333dca928d312a7656cc60b866f1a620b2c04693112c7a068cb9e863b0eb6342cb67889526025cfab67c6fb05961a4c13896ceae7f19bcaa885590b2e181c720573d9a624c440d1808d2c7a305c33782cb1c4a3414b6b8837260255442ac97238a66165ab6bc2cb05ae25646a95311859616f41fe97291b1216f41fe82cb2e52305c98856cf8eb63752a9dccf70e8234c424582cb011a16f42e08e110b02520c681953b1ad2158459b96a384e23732a9dcdf32a4a1bec6988e1119ee520c68182cb011a5a8c12f8db929ce185ca9d56a38b7a122c3a085c10b0219bc9d48b37112a1d3437b93ad16320de46dc4cf79a6233dcba28e10ad33291c70c5589914a348a67bccf71a6235047144d63859602342de83fd04da135cb1e8d7099ef59b4a928d3119ee1d7cac4863b05961c7438b8de31b8e09b46f288a5020e347267bc6fb0cde0b2c04693a9112a226c980938f10fe1d7c6b1963d19ee505e02e9416acff15642cc566d9a6256ce6ed8df4aa4b5494ad9966d2aa71d6cad89552acdb548ca92548388c2520ab1ec04509ae4e32ad9cd312b1238a2acccd0f04be3712ac4c7412936305c5de55779c8237fc1098d5a86bb013c1ae5553982e3862a9dc75b2eaa3862a92cd311c2256c471455238e825c8c5de551789ae069c052549b9c521d6c72054838eb63862698cd3109aa14c4297939d8efa387a698c3f70b6e34c408181c499531b9c3708ca89a6316f4046864f067e0ff416595c308060bbc6c68d311af60b5428c8bdc9a9b0b4c57e457f8246149e20183f727390b2e25282cb2722353429392c90afe520ca038d2ea9271dbc38d86cea9074e44252852725920b2c6a6857f284b501c7074527894a53146a6939105960fdc1fe857f0a4e509422e94078c0e501aa12ce0f0e3e1dfa293c08d1a9a4e44165857f284a149ca585425a7223534a038d2e867f19d419f541599fe38246e58e072813016c37f82572af1501e38f877c9a9b501c9c882cb1a99501e9c882cb094a53144d7c9af19fe129c67d5391820e16dca8b50e79ad636ec1fe84012aee3782674c21b25aa087234bc3f70b6e070a270c107272111660f990e6859712941658ce9011a011403880a508da100c2e181f5020e041405c802908b20c74a1e4459811a100c1fb8217043a195416342cb85962bec2708df515f607d432d914d1b760234a268dcf04ae1162270c2cb011a1384a26974f280e1d7c3ad9747182e1a5c70c54078b7a11b40fa85b70ede170c32d8729011a513434b8e1c89c31db46f98ddb09c237f26edc75f0eb6376c60b8dfaa7431d6c71a52bd8d5a1bf43634ce985961a7c67d466d8eb6342a165c46d0ede100c2e1876d0b7a0ff42db840103ea118c165863b095a4af48a687290c66197c33f866d00aa01ec03b8071093233b41c982f319d233cc6868d0906d20b740f98bc5178208b4372874b281119b616584ad03ea4af48a684a5274233cc3b6876f08da18cc33f85bd0b6e170c3948d0d1a0602341fe8401093a33b41c983691a1233cc20183fd05d633d412c866ca74307d43b6876f08da18cc33f914d011a100c2e184010b82011410d82a91a764e349fc8119005250ec9c8c105017134ee70b81051a7637346dc937d8e0209640309578a57b0b2c25684a51bd3196432a86170c76118c1ac949300aa01ec03e807119da33cc6818d071a1633a433388c91a121ab416e8de90eae34326f4c1f30e460da430a87f18fe208b21c2c46d011a100c2e183f703ea041c05280b9058e00a418e821685972bec25283851a0a01c4a49808d15f60e1468284a500e20114052846d0ede170c3b685bd07fa16dc20081f5229a1ca43198e270cfe38449c681ab1ad60e346f0836305952e2e20185c3080217040828107017200a45c58119271a384257dc1f50c9e59b21c2c4a5011a100c1fe8e110eae389c24e8d6b070a4f846dd83691192388c6e782eb04ae19b61698afa870b1d5c1fe840103a74e6c1c940a3a7c25494984408d811a0e14252939b070a074c046827b014633fc70284ad1c0653646f743859bd2023413d81d30cda38146e582771bba0e14125937d1c124af4a0c537d8ede1a0437793418e2e383a987c05903161f12336c1f5011a453432c827704f619b46e78dc70ec23752336c1f5011a453432c86871bd20e1413b827b04964c3c336808d04f609dc0fa914d0cb21a1c98785bd07fa384425e8d71ae523622336c07d1ae2358c02c866d28323794a9d8dde9ae31d846b89589271e226ca0c8e352a763862987d2bf1c224c16bad8dde9bd34c140e9808d04ee09ec0fa8def1bb6) (q (ReplayFast.packedGroup 6 0x564468f8dcb00722c44702802b19fe20ec13782591bba36dc59dd31b08c2353a4b0c75b1c1520ee04695911a3e00e45888e051b9620ec70482cb2832225c94d95a109d6258438e8e0e907702340158cff291e0aa4ac88d1f00722c4470282cb0e22258427595a110761ec4a9b81051a7100ae04695911a3e00e45888e051b960b2c3b7827100565064704871112c2557c2758db72b424c74b90402b811a564468f80390596225c44d929b0f5e4e3c0158089055200140604b119b96195416594930e362c4467f8b3b1b6e149496f4b3b8ede095c02d97210f361bdc07893431c112c46046956e842b0b2c046876f0eda07d42368afb042a37d471095910caa348c8a686331b9e00e46dd865f0cfe388c16988c91a0a011403884c117160872464c25700b652d4b90421588da1dbc3b681f5042a19fc31986ef0caa1c5c7194685a736232210ac1f5042a2c448a68655273613043424b11859616f41fe87c91b62097c67a882789820414ae18d7a8f930b2c2de83fd04b209c467984c10e530414baf42158e5208543e48dd116224a3c01547c98ede209c71596490a561f22413c2cb2832225c44d929b271e00ac165808d104e086c10b86170cb238b416b8d551c260d1425e92bf1bc637a49878d6c904f0fdc2db804f0096071a015c2cb011a32843e4802b2b451ca610981f51bee19546ed975c842b11b4165876f0b8616f42db81f5042a2c44ace94190caa453439488271c72305c9d04b1188da0b2c3b785c30b7a16dc0fa8dd31ba2198432a93a90e521bec6eb95232aa6376210ac2cb011a225c94d82151ba2564468d80392b4213ac4b0871d1bb1085644a86f708da1dbc2e185bd0b6e07d410a8e2b0caa45343948dbf1c724e546b7849d1c2d085644b929b0c760b2c0468701042a2cec25e84c11c2619544b08d6509d600cc981421588da0b2c046876d03ea085434186c91c26291e25e8b3c842b225437b8a4708da0234201876d07ee16f41fe85c103ea503c34393e100fa4534364821527364a941639209097a05a42c24a4788060fdc1fe82eb148e1c741638dbd020e0b4ca348d06948f0b2c0468dc505a651a457e84c11a1d1f263b787c892c31dbcb4146978072584a342cd0704e23742296c10703890d860378379020a08b6b2295ea8427084c11683610a5a1d846ef452d86c208b410986850a59144628888248d0b084c6a0452d8ec237aa1b0c52d1a62389c7088df504260b2c3b685bd07fa10041b086170e9e1d442ac85771ad60e243428d0509ae35c2342c0671bc20b2c019818b1ac6022c3cd9301092a19ac6228e2286c314b46988e27042637847088df5045a0b2c046876f0eda07d434b804f06c21a1469586890c664cec6b595171a0a062c6b1892d925a164446f43619bc20b2c04683fd080236ec1b08d0509ae58f46b583891ac652e21b0c0690066096c0f3867d1c4622e469e89610f360d824b0c6f7260221f49d693311ad60d6c2ac819d12c11a5e6f08df50e6202343b7876d07ee10040fa83531aa60874198854b002a011458886331a0a1a1412d8dba845b08b46988a471c4908b6116863b0c6e5d0a116c2130a5a0b2c04685bd07fa1a5c44b889511364a6c980938f2d32291c6f38ce51bf608b467b8d0b09ae58f4b948d8e99ef199401993b9261e554499b93030a721774456c4df0b9a21ba43fc05d005e06440454697ad321994109876d115a1a5a424d7291b2d1a5e1658de710fe08b61378dd4842714b469882cb0d2e305c1098e251c7e1994b9d86f11b8208b444a884910ff1a4c37d95b11c81212612c8dd4845b1bc46e080690cca1db498084950ab21d3c33e8e352aaa3752109c6970a5a34c41098e271bfa08b468680331c8656c438e8dd70fe354d4003422d859602342de83fd09ae58f4b948d9284271a5c69882cb011a08b437882131b761fc46a9835d068a157430b86550a4e079c9f88d048fe321fc6fa42138de2305c24582cb2e76084c6da87f11a8e0b5c41b8dc50e3a1c5c6de8db11b7e229469f81031a311fc610986f11b6a02341ae83450aba19542938dbd19e636c401995348de31db4342954a8427305cb9d86fb05960234378871d0e2e1fc442482592aaa079c6fc861704260d746ab4849859602346e482131a920d741a2855d0c2e149c9428cf48fe319942de83fd106e4a6c980889726621a4c2ac825f04b21d4c67a8d7b06fa135cb9446f18442305cb9d866505964c44a9d93310ab21d4c1ad9525275a09646a48dc904264a6c44b8cf709ae06ac2cd422d8d2e34c4165876f0eda56c498894830cca55dc3a787510ab215dc1ad837b1abe01a411693310de2212416687f09abf36d46a38d5f05ae019ca2055778d2e56c43428dc50cfa1a1434b8c17059634c4ad89311290608b41ad87530ab254ec998422d8d2e305cad8952500d20b2c11693e52a7755dc4215525aaee1fa2116c0690d2e305cb9d86652b620b2c116953b2a4a225cabbd29b2aed54ee3718e3caa4b33dc26b8ca91c79520e6fa8d5310ff0b5c41b86f72602520c32f86850cfa36ec711806926624ce42ac887f0ea5520e3b6874f0ea215641bd93311b754c4669882cb011a0d741a281a90aba185c32a83db06f6149c9888d051b76079c9f8c2571b9d4c466878dc5250b097c0f34cf7ab321a4a34bc52d1a62122c165808d0eda) (ReplayFast.packedGroup 6 0xac48f44cb5855e3d0a650c4a704ca430262cc2b10dfe253a5c5c4a50c4a18743534b11a28612a48a549ada846153a3f3c46b08da26b4b6e84a50c4a1874350846b08da26b4b6e871f0fcd26b658889ad0e3e2e2a104c03f041127464e8873513012e2e236846b2dbd2c46235846d094a189430e96e10d423b7a4d8c54b066625e24d6c46d08d61f9a495c43b03b517f6299852f0bfa18ac31289b112562e2c4d686ef2c6124ae29785fd136226b431586250dde1b7c6c645fd8bfa24ac2368d83094e2c446c4492b92562e2e23784710bfe18142e2492b925641ea2fec46b1afe41942fe905a96770abcb9c4b11894a189430e846d16762c448374b3b967612942548c1720f62e2c7434c45a49602aa5c5c61d0c4a412c35386a12a82092c144828705021c548459057204e40e4847863f1715305e25286250c3a2c425c5c03f00d255841c24b3b894a189430e846b20ca2c4638f86a095f701a416993f501e129fe25286250c3a1a82301c71d0ef917f630185fd24c1291e211844a9257181c2fd86011b2e498244cc54b08fd0dde380957886eb0ddc1ba48178c2e1884369414b80de50320a3c059125502563328045028e02542528107020a3ccc8a1905b1f1a052c881881722ea111c44c948f042e086c8d686170566583c3c78ae8902f01bc7c6905b0916523498d8ff1289246cc2c381cb102d2266022806f014a3e3482d9143072a111c44c8ff12892072c53b8411286e1ad4af54899a5621d7c8d9414b8152011416893c5119a1fac0e588071fe255d4a4691ad22ea3284223814a828f450c141917504f2440c04a810520b63e34223868d28fd02563328107020a3ccc8a1905b1f1a02a404a82790142440c17881c9119902568a181071e6604147c693d1235e02a4031905b0cca011452380950a6229fc44c910305a24f1446687eb0fde072c40388471fe255d424a91ad0ab256e40a381be913337cc3409477048a18d432a82cd235a55d43818807113129fe7c68df30392233494191030d0251da523cf8d20b60bc40e488cd22061a04037960f014a056c1244a3d8c7a1a4a495c0310316099c04548b786521ce2447c413141121068a296f28d2f18fc34b483b85661a52413d071207e09bc82648178ac229fa3e4c64107091d2e96480dd289915fe28286510901149e0378f97049615fc052804328f6149a2bfcf4120e2092c8a98cb3012e15fc9bb821721a209848c3940d033e3f0c3078ffc8aff092c1fa829d037e2acc0d290d104c2461a293c06f1e823e5c838824b22a6011402190d11f8606fc130860f07ea461c7fe83792c89148e2918b510d1a2ce2291c68f0d2232d2290c03f283d0e16158826125f10b2ea75802b859600aca628521116e148c9ce42cba9b200aa136c4cf298909761368db104ba371a136c25904de36ca10ac5ef0ef9084e5de8e2881470b4c464408d83560292015c213059600ac35d80a3011a08547028df51a0a18fc1c281072b121d2a10acafb0afe33fa046c0a3042602347028213284a380a046cafb01460854046826d0f921a1c03e8527256d1f266e78e2308060ff46dd82eb05a6439c24e8e1084db028c1368afb1b9e085471182cb011a100c1fe883b1b760bac1698afd0a4f12f4708426d95f6373c040826d04ae20ec6dd421581462bec3b7867f1081028e10a80a30ede149c3a58d090cfe1bbc38b8d0e8e970b2c2de83fd098250ac2a2c1052b863632293c21319fe380c165808d0b7a0ff4b1e84d72e52360a051c2150426028c7048e03268256c470740a3842a00ac31b82cb011a028c60b85271c6a15146df825f148e385a2a2d3e106f628f2293c76f0cfe1be437782cd0df620ec29382712c45149e165881700b61512051c2150a4e12f434284bd0d160b2c04683fd08023794139874b257e028c1c48d6f16320d8c62c474b8d065a6a293c2150ede385c33f86ef0e2e387a10ac02b0c6e1a2c165808d0d5a1bf433082150a4e1f244138dc919ea371c136846316221a4c44d938f261e35846e684bd0aea24aca028b37111e1d2c6eb4b118cc21bf431b82cb112e1a4cac082731b664e6c25e8dde904f1f2429382cb19ea20ec6d8825f25a11f261098dca8a4f084c6e58385859616f41fe8826842b00ac35d808d042a1f2402280710982041429383852de2086a3e4c2150cc200ac37e863705961f2467d82710d26225437b8b111b6a1a1c03e92b7097a37ca588c2d328d120ee04685bd0b821a1c9f0807d25320dec95b92a5097a16123e4c215005618dc165808d114a2c4441d8ce727be342c59d929b112e50643e4875b0de2343259dc2cb011a0b5c675835d1a0612f46f4483b859618dc45286db0d76023401982712832225c44d929b271e20ec165808d08060fdc163951d1a520b5c68883450ab92c4601582cb0c6e229410a868b04da506444d938f1622339c68e930f1a2612746904b1185961a2c1369419112a229c10a866100561bf4356808d08060ff459d8b8b0dd22c4425e8d0297170b34169940f19e52cee04682cb283200cc36d821511364e3c41d4b118db61b9c9cd82eb15f920ee20183fd02065c8404482ef00ae503c6994215805618dc10982cb1bde229468f82152832226c9c7810719fe00cc081808900ae34e210ac21304de09641388ddd1b6e2cec67f402b8426023410a8def1c0e)))) (q (q (ReplayFast.packedGroup 6 0x47248f39225226243bc253898b04a624b49004dd3ac6a374c6edc5311365374e2f784a5012a16546988d569ba307946bf86db1b9326dcb104dc7a3821dda6b2ced51aca3b726d9c63b007e0994a55492b81fa24aa6c7c0fd03b535fe29596349ae303f4b224d6b88425c523afc75f1ad6484c3ae91949ad71d6c3b091a08ebf467c912875f242135962538eec937f278c4a986c1137d262e3a3898a9ac700ac1614d5f8056100c1fb82c2927b027c29a480d927a2034475493d83ca5be2493c973124e07fc49e4d57923a078c4d44d55891a146a6a9c59920f5348e2528d229a9f0c0422644fb89f6112a6a4c8810b41351e2eb85db121d116e1e0845a9a7f036468e81be9a7b187431787369a731d1c0034d33805651da698c46d0bda0574a3c96e49a5703649364d238b3e0252650cca123023b1a013c027002a106406c8d21826a06fa68ed5e928e511be315861d08de11ac2e880db0a1e459c3684d1b886a344e3be845c9a23041c0df4ceb879a117a53fc42314fd33961e094648ecb17443b24ca19d8612ac256917295f712a47414a7f8812506cb3349d7a162428412b8e98936357048cc452d86360f14972419da4c210041fb802b1c3e14b44c9819d005636bc2358dff1362356a0cec02b1b5e11b470783fd08d6069c0ce81a91a5e37ac6cb832f2e52164457d499386ae06a41a8452d8c4a18bc296874f1c86151e3a289d68a5b29fc70f852d0b1a0fdc0158401004e00542358dff0a96356c09a83510a8e189431789dd11ee264c3a08751078226a421181e52b89264e1fb802b08020d446d7846d08e2162c72187472936264c96e84db078637146878251126114b629689b294ff11ac6ff864300560fdc2008a7f12f20d44650852d0ab211ac6ff802b1b5e00fc2368e0f0c4a11c42908837107e4c043c9820704964cc46e286f129ce162a650c6250c5e271c60bc74f13092bee312862f0e9e26144bd452d88da383c23583f70a5a34ba53fc02b1b5e009c00a8329066604d46ad49c388de11c472085c492d7405480c496387725b624a7c6250c3a1a8a457c52f0d4122a62978805812a26ca3f3c3172d1d1f062f485828ddf453c85482b51e4d1b4e28586d28a4f0abc40281bc81df02a445787c101dd0a8e2f5950481831904b9b40958dde149c3f38095050e436c060894f00d222a43778527012a0a8c125846b236a47e437487db0dee03c48fe87152c69253e37787e70a4e0254140911c91534574377cc1701291ba615895aa870b0ac4b9c409585460304293824b0fce11ac4b580950df6253c8d58f9723d218fc4b1871723d6454c33586ad0a320b54add86ef0dd222a48898475258e09f413c9187070a43424b1d1f1129f02544b582a3018211ac2538f8d235a450c4a7846b0182129c29387e7012a19944b58f8d054646b431b89632182270c53f910304fa45d412587df04060ca4197873d236129fe37d8527049611ac8a182d127fa513a4e1c0c1094e11ac3f38527012a25ac7c682a3235a258c86082b12285258e332824b04f2450c881944f0fd6253ea0095bb12c646ba04ac46b05460304293824b0fce270c25391ad020e328404a870319d60b144a749c392d611ac15180c11f2e47a4b1a91eb0a32270c37f8ca092d704143f349638e2e46d2374d1e90d5a092c37786e9222622a413c88a119ca4f1a377c66b15f50a8e3f3810712d60a8c38d871d23e10a8e151896b0c56189453f86ef23d50a8e4b582a309d60304293824b0fce11ac36d81051a220a1c14082ed12c63e347c28eff1ee23dec0de80692ac1258e36d8519222e258a688c0c108d63d048d58f97194200e403180a90a320b549a5496b818211ac25391430182129c3f3862b0c4a11ac4b58d110dde46ba688c46b0e0204147c68ce98a32270a4b5c0c1094e11ac38e91b485470304293824b0fce11b4235810512d61c6c388871d194247c42539735012a46bc7c690c100c602a428c82d529ae0a8c077496b8c56187436740c18a4e1f9c236846b234625ac88582790502452c86391cb007e33a43ef87b1020a041c7c88f3901520abc0604ce988da34424b5c46d0a4e092c3f38ce9218e25ac8bf82892296472c3338105020e3e4479c8cf7289d25ae4b5846d19d2149c8a5839508da431c110824b051a11b423591a30c8e00fc8e986fb0e261c648e791cd05a60ac4186838492d71f9c082846d19d2431c29387e71f2225ac8bf82892296472c9e287e9258e3446a6b81071e7125ae236914b08da3e446888ce9218e1f9c168896b072a11b408390671e72111c15789a3286e253a402c80506113446236868d14fe472a67bd24b29ad33a623685270fce18ac3128283050e45fc8e5914b19ee33a438086ef239d33de23685270fce0a1c8e5914b050645fc37d8ce9820a419c2518f9097171eac0cc8fc28a4f0054293801d0c3a1f9c2528ce90149149e25286250c3a11b42938b8b0d4e472a5c5c46d0a4e431c23591a3007e1f9c08381051e72452c67b8f908a4f11ac2938b8b1943454c25391428a4f1294312861d0d4e1f9c236846b020e04142938ca1094e5cd48608f8d006e33de05482af290e535a650c46b235643447a08f97007e02a415794870379149e3f3801d094a11ac08281070c4a3284868824d2226149c1224ceb88da11ac67284a72e6a0acc8d64ce5a1a2) (q (ReplayFast.packedGroup 6 0x10241d78947060a4922235c8f111d6189430e86a105e20054430873d1152163c235891312f6274c23787350d1a26e423991b89227244c2f388ed084223c447582f1002a218429c87452716308c46892970ac612344bb491391e222a400a88610b1e23b4488891313862402493c745184523c64ee88f1003a355a478c0151a62176423789b711da23c44e085f1110248cca548fcb12ca03f4a10898a91e323c42ec94b311d923c646a88690bb211bc4db85f091d723ac00a48ed803a26a2237c52b08dd219e433885291d7164c45447758e8a14462ef85390b9217c4440923310d61dd43b8856307d6144246fc0fd08764a9a406c409075a112a315c6e708f9067646d88c505aa11f204ad1c128a100b62f6892a802b00b400a861d012a27744a788a90c5e166c39b85e90b9e067204ac5ef1a4600544d9402d802a26cc2998d22802b14bc00e80270a62277400a80a1005a135c83d402d8c4a1874351801d02de00b40f289a30c564774494402d82de23c447688df0dbe477200ac16f002a14bc4ee802d12a614c42928095233a18ac0f288f10dbe23b2315c01d13461b7c4cc40958bb200740b789b70be22204919809503ca064c4d189990dbe3bea04ac01d11d623c4b2d88ec805b254c236846b012a00b426e409589aa41ea016c01d0a5e0054252816f08da11ac29884d50f0a420c847906520de3a1c82b82730066264a013c5310f090056298801d002a0f74312861d08da11ac35184dd0a5e009ca3c8598804f0054236846b0c4a187435184dd0a5e249c00e89dd101a2604743908304e2412a00ac01d0a621dfc04a8531094a11b4297852509aa005401380d92ae226fc8ef40278c56187423686cf004e477a00ac24b13c618ac30e80151dda00b43678ef5004f26fcb028026805b040c75f8e5b0e0233a200ac61d002a11ac4c98033005a00bc0188f371f7a431406c8345043d264e02e866b1325278e0b7846d08d6483c77d91e3238e199402e8033132702243cd93012cfe12524c0c4a5003a05bc236846b101a423c832906f1d0e00cc02e8089271e226c26a90832832412a4a9c531129f00743bf40958a62092c252954d04fe0a1445489dd02de11b42358927012a253c0f288f111da1b7c8968efb21d6478c8e3916b00d20c1498f494f803a05bc4d189990dbe47f2493c01d0f09025600e88a90f0a41ea00ec927003a0254315861d01b2533c367894e92630394498494f812a187400a9473058a0f4c1e7821c924f025400e84110c56187406c94cf0d9e51c404a801d0c56187406c94cf251a009c9e786cf2bd122962ec9450912710b4b9546b59f12224c8b5402388664a2200ec8a5012a10440b786250d6a0074219829d2a1657ba00ec6250c5e025420888a50d6a1d4430e801d002a4abc01184352bb249e493b898b043a1cf44e880950df60aa421f816f08da479490f912f21da45b4126830a8047249c4528095003a008c07f80d9279e042438e81a528e524c681a9624924f229404a891d88221ff4a68845d07f64dda47bc0d905812296672809502de1894236862f08d603649498d3d004e1e3c2d887511a4623dcb74898b23f646cc8ad91ff24063d1432188a50e3a001a47bcce5043714c42cf4095812a33946918ddb19ca18ac30e86d10826189400e8015299e26fc3be8a09123a23dc22f9169255e0f34894821b12620934874491d8c3a18bc39b862b0da205bc00a821f13a248848b790ef18b2486a484c77d2d1521de84e887704c2099412690fe90ef242412793a2900b4b8c9734441a126408c38e90470562421a1f9c42d269d025630e8015012a02743fe83d307e61c7c14a8441171e087a220c09507a60274312861d003a005414a8293043e535495743f3812a35fc3fe4095812a0fcc292809f13c626fc315861d0da2005410d862f129e5534498873710ee254c18190af03fe26021f9d4cf012a339429a40958c3a33944ee862f0a5614c42ec89b7100a57642f8891d110248cc4d980950e6e249c21886b50792058c1f984412ba5249e30e86250d4e005410d8ce513ba21dc49889b3002a187410d869113a251f449390e0900b33942988595100921de2078877132537261e394e29b8f1b048fb4d7f8efa3396454860719c9358e2018d6299cb173c4548ce50bf649820b7c16f13ba14ccb1a49c38e8a177c611419d833a270a672c3fd07ee11724cec263049a09947534997a83a497a4c1d099214a095c7464909a1e2094c89b487787f249da0b7cd7f136e1b6c2ec816f238248fa0b7c5d910ee35fc4db86db02de24246ab94791b8e108c21489829213176443b8d7f136e17c436d8881110648cc94e87770ee20fac2118997133a266426f95bd0a3505be2ec88771afe26dc36d962108fa17d44cb890907d610a44408883130648cc94e87711332137c28f851b101603942ad816f133924b62d8858a90ef21dc2078dd291ef103c67248778db635fc43b96350e2e24b44db847d08364a7a43bc92d1afe26dc36d8dd111ee37242ec847d0bea10bc4408909246621dc698899c9b931b6c6bf892d1b9137466e889a8925b24b46f088f703ca26a26f0c4131ba758d438b862b0c4a282437c492dac6a1c5438b892d1ba5377685a90e304b2428a496c61d0c5e1ce400a845f07a608741e4817f13a2189400e82470c5e1d44236846b2422) (ReplayFast.packedGroup 6 0x5c470784ab0e8e316a11fc74716e508e60b88e0f1bb200542558665005636bc345876d047228f4a4d87010e0638f41b98e32847312ac0158daf00ba00c4a0942358956084e3a38b1883bb390c0e9808f08060ff40d581dd00da084c13e8379271a57ac6b89380842705c47078dc500d2074c0158daf0c7a1dbc20183f71bb2084c2a48e3d046a37fc0838d2d0582143c94881bd0e2213ac3ed8817267908d63458238842705c4707868b094e08e46ff41dd9c8605c4707802b1b5e100c1fb85bd07fa10042e08d750b1615840ee8dc5072622241b484a71bfe551c6ec82c31c660ac45bc41dd82e2383c047827d00de2cdc05284a7008e37fa0e9c02b1b5e09946ec4171805636bc10981d31c52094c0b841d38426151c6ad824b03ba390c0158daf07ee0ff42008679271239041ab8333046a37fc2a58e1f27061d1c0e98c12846b52ec70f4213802a1dbc3b68213046a38a433c864d0c66004c2434239a732526a11ace1f042600ac6d7863d0472356c11a87df1146077472186851c7a0b6c283823f1a590b6e3459567293508fe0158daf0c7a13ac2828e33056a4af211cc02b1b5e084c70f94dd0c2e194c3c68e3309d608e46968037056a08141ac87df1a861ec4a9b423985b6084a11ac02b1b5e00ec3b682070c8a0ca49b28e408427387c1098235093a35d211ac5bd07fa04dc42442139bfe00ac6d782131c5212b4687942b1c7a041c696849f0d0e37146ec870105a6035a109c02b1b5e37fc01f8e1f0cf24e0c6ba82131a1e52bcaa08d431c66376437487e3271e021c0c38d96842719e46ff8e1f011e00ac6d783f7080201c414493f92712356c1ab95ad1c8107763ab8e1e82e34e6c6e2408f811e37ac0b882271c861d7445f8e4082e337ac7148761177a1c94720408f82e207747079309011e38a45de85731c3d023e0b881dd1c1e1a1c04783fd0802387c96c96fb0719077600a817103ee084c6f5802b1b5e1dbc201876d07ee10040ee8e290cf618cc325864d0c925b547208d2f1c663764161832f05622da20eecdeb005636bc1098d0f04ce00c4255863d03ba35d40a3879d258e189410341dd82e20e1c5de417186b637ac0158daf0426343c133803107fa10046e2838b0712501470793ad0fd24b1c0558e411c3e18942bb8207217218f4714408f9bd600ac6d782131a1e099c01883fd0802023c1ad823903ba37141c4817100f6383c9d687e9258e02ac72090b90c4a596471441dd811e37ac0158daf0426343c13380310ede1db42de83fd00ea08d403e8079047e08ec0ee8e0f26760c4471484ab0cca570c57e8a7911d64c5a188cdeb005636bc1098d0f04ce0fdc200864b0c9a5b547208d2f065e2c3a11cc3fd08020e2c03c838c811f37ac0158daf0426343c133876f0eda16f42e0808f00fa01e47078d750622390c2c583630ac22c7c62a82391a5e12ac99d864d1c510c463b6963a811f023c72185fd0622383a2fecdc50ce6023c7218deb005636bc1098d0f04ce00c43b68e1f0e4a390405587db0dee0a6ca4f8d7500e615dc6a1875905ba19f471e408f9b8a01546f5802b1b5e084c687826700621dbc04787e9258e02ac72088ed00e601ec6a18e0f0f9a22e42fe8e3d05221c549a148ed9bd600ac6d782131a1e099c0188dc500aa023c3f7938f1aea062c04247cda49a34ba109cdeb1c3e084c47687cd005636bc6ec826107ee100445f835111e20a0458a48f18eda0ff4200838b071219dc69a48bf8eda22fa476c02b1b5e1db4194832f2cba39023e6c2130eda1f3445fc64b0e6d1f361138e431bd61d7472042139bd6084c312c02b1b5e0ca419786d91c81084e7148e1f04260e447078665005636bc31e8deb1bb2098431293991bfe00fc25382070fc64b1c41e889726061a4c45f84eb0df616e471946259c5237ac3b08e408bfb0ff4200874107164bea2a3c02b1b5e151c6f582611bb1151e6ec824b005636bc131824d1a1e052c6e2450f9bfe38cc0158daf0806170c1fb85b71a5a0b2428782b50f9914b600a82c7058602bc954447180a65134a48947481af0994157957a819b005406680d688df0054069934888db11b450083af13f911b61da83bb161911ae00a86552a9d000e9e98003262d05be814816f1d06095c818416f84e2096473b401d87560c041f0401588de00742a388ed084617f44ee846b002a1d1c0b7813702c60d042e4898682df0054237816f08e211b43a08547125a4962237c8ed084617f44ee846b08de57120b7c74102de1d1c296897282df0074235816f0c4a23ac296897691d73f2c91a92ea8c4b14b44aa416f8a8e00540b1801d11da108c2fe89dd08d605bc29689790b92573c46d8881111a0394922883324ea24e46a789228a5b17f429689dc803b151c47684230bfa277400e846b002a24442e495cf2b8a22043a086252466058c4878fcb11fe1cf448088a988125c1239ec3c5292d151e47685fd13ba00746a3846b0a8e5c0ca54462f872a598a312c01d0e8e2412237c5fd13ba11bc4db461d8812519a296c8ed081211acb82401d802a17f4698801d08d60054312861d0c5e1d3c3c08737212a424c4c5852d13a117f62fe846b802a189431788f11152163c2e788610e7a1d3c23591270bd6262c93089d11c7d11ae235853311e111ae47688f1002a2184454858f08d6271c4bc89cb0f42))) (q (ReplayFast.packedGroup 6 0xfdc1618547047d084e04787592736053c05686f109c2084c04783f7045a0bc411a92790ac329543c04235811e1bc411683fd0b7a5ca41bc82350ac2181c2cf45618b7a17042c08c550e8e387211ac22d07ee16dc1fe85bd2e520de403c8559276e070a116c08f0de208b42ac8d931b06361c2b086071aba068c2ce422d8eb2023c0a780ad046a1bc46c3802b2b6235dc6c98d830df6198c51e939f2aa1084e3ac808f029e02b411a86f10b7a17049cd821319de13846c9822d06f21d142c58b3684274e6c11a86f10b7a0ff42e0821306f25ca42c589af09c2143c6868cff19da15846818af32b621c742a342138de216f41fe93e104261384ae182f101fa53f2270c4ab135e3834344896084274f8411a86f11a1a084c1b0c9af0d1219b211ac02b04ca09c4678422d805635dc6c98cef1b06099411a40ad802a100413e814b0b82205c08c806f020e0d8437881f70ede100c2e185bd07fa04142708029012e08b4056940f2642162c33b89950c0e167233bc5bd07fa570c33b40ad85de08f4056422d80de100c1fe822c902f01bc13e840307fa21223acc08f0eb236c440b883b19e921261bc819f291a54bc6b895ea907716dc2e085bd04fa041c2e1814b25750d8600a827d029601bc0fb84030b860ff420085c1008e0d842709368902f1bc46eb86630e4a3734ad886071af61bec41d84ab102d20ee13585bd07fa5ca451e81a3112a167498085590aea55446e54817a736372a3accdcd0e4a1d6467a803104a60fdc2db95b10c0e1bec90a8dcb0eae205c0d481c2902f375c6bd859d0aea4b6c6b047598eb237343e6c1ab0b3d1d663038dcc8e4b00ac6cd46898eda5ad233bc02b1aee36346c494cb1a2919be132824d1b75194647c88fd05ea23ea312c5c30b7a16dc2e082d1259517f63328a3c8a8f00ac67882b11a0d089e0158547044e369a2a3c2b1055e3492287c02b08060fdc16093c31ac50e36684802b19e2099401f863b0ede1984a0c8db3112e13ac94d92c70a4256ac10382a90dae194439a8d0a870f1c0c31f803f0562547a1b9c735040d053e047814f04fe0bce38f86a8844f0acc68b414f811e00ac3b7840307ee0ff40a7867906e61c7ca0394af0d521a84179824b051219241618dcd070e385c6d18db91c26016c1134387805633cc6788d091a0e0b4c37f82b116c50dce33c83490e264bda1b3c05b296a184a188c1872815089e158869482e309346b781711ad907761589408829f023ca03814e83a700ac6d88d9b04a233d20a7c08f0ede0774047814f03a6089c2de84031c2e0ff417585c10b020e5438f877f04720d8c1b383cd07a60c421b1c3630dce1b7c601436397e61b8466643119b9a123418882d31b710c4650f8bc12ce22eca11ccca92e5e2f72113c5c10b7a1604015840307ee0ff435487130e320bac1618dcd1b72089c11c831105a62bf4580848d16050c460158da9056238aa11cc02b0471089e0158227047309346d1422795de2bac2468af283a7053c015840307ee0ff46d08db71c1a19c40e9802b1b421dbc20183f704960a2467f8dcb0062016c1138e070c820ac497c87db0dee08a407882cd1c121c4c9d942278c921c6436886cf0a160b020eec7132685074e3548dcb0e261c6412682eb1c120b0c703817185a60ac4571414f8b7a1704113831106fa501c2c1408f9c3e053c0158daf011e343c1318dd8811f074c714808f029e05c40158daf035637641268dc50472166a0a7c1dd03a638a40b88e0f011e00ac6d785bd0b82053c33b86f1044e0c446e2835b06fa19cc9d685830fd20d8c963944b297619246978e33040a041c696414f83ba074c71481711c1e023c1fb85bd0b6e1704721866f029e08e42c0858b1b8a0d8c1b98d2f2112041c0e3437380d252ec33a8e3d2a8a14546ec8e33107634b21b1c1711c1e01a40ee81d31c52023c0158daf0512343c6978dd9006219349d5889f1ab634b415783630fb61bdc11480f1059a55cc71e4363805636bc3b68645040222dc720414f9c86074c71481711c1e023c1b98d751c3e0d8c13f82891b8a343c0a794111ab50d8e04781711c1e074c71481dd06c6390c1b98e1f07fa10043548747163e0e4c33d94bb1a5e06acb9143739c3e023c0d1859a86c7074c7148559130a0c463b686770e9d07760ee85590622371434489848623074c71481dd062238f433a85590eda305a188c3110db6088420183fd1bb20bac6a64311802a1b6c11081d31c5205c4707876f08061db41fe8dd905d60b4c993895d0dbe58745f142db8dce2cd211cc5bd0b8208e20eec1d31c5205c4707808f03ba2cf211cd2dd0de2162a0eec02b1b5e09fc1448dc51a1e37649988031181d074e70f81711c1e00ac6d7863d0d16023c201876d07ee074c0ee86f11b8a08e468782db094e37fc9cc95471c82376471982c30e060ac4188927f06b64eb43f492c704061cd45d34311805636bc6ec8e330562100c1fb82c31b8a0ff471e82eb0e420b4c5b142db811e07743788dc503a600ac6d7863d02e2383c0f3867d1c7a55546ec4239811e07743788dc503a605c47078665005636bc2de83fd006212ac0f386170cfa38f411c95510ab21d4c1be8848847300ac6d7876f1086211c963889b10f228f415486fb0dfa1b4471941dd82e2383c0ee8d0f0956390c0e982391b8a0b6c1ad976285b7) (q (ReplayFast.packedGroup 6 0x106436796e291970274b5f48bf85623c2245cc8b720420abc82148b7856a0acc80b488992fa1cd44e64849882649ca41dc3172d010bbe21b829d05de1064202832106460b24235409b81360834145483982920e743a4842724a5205eabe81cc902b09e4b0746f1802e0034378480389ea16b42a747ed8bae17c209fc13f06811f368e08fca8ee710ec07e81d48eb311cc2e685568eaf1024b80473385ee22f2394c7350aa11bc62f5838901f2075a364c4130b9e0cac36481c28dd7175427046c9ae4e1894aed446b853a0ba4936846b05811a263738fdc8d0b17ac9b0801503b119f691b92ea8cef108cae2422b8062094402d958b04550aee15d82bd080919b602b81930109195e12b80f08c6f00e4a0f463385660312312c0af00920052309c1db0b870fc40e2457f87be40ea290c03b25364b1cad28520846b060c11a454580ee4ae2287d3c5264a021a270c5c90be5125e29c85d50ac90d3635980b309d1005600a834c88070054afb4401802a5b9a1f6c0152be50e3600a95f487170054afc416b802a05aa1c4c01507d903ce00a80f286fb00549f34377802a1b221b0c0150dd50c6600a95148617005418c42c9802a50ea148c01511950a3600a934484bb0054995414f802a18ca014c015005102b695b862109d1023e04780ad1a82053a11fc047090508d601880590115053e11a814f015a08fc3b685bd0b824ba440a423fa73608d60a7868b015a00ac12e823f052208d46dc8ddf051a340c01584030b860fdc2de85b7080217042568da31c3237cc32b93970afe227c1a78d511c260b24ae5832d056a2b92146c02b0d160a44681802b08020fdc398835104ba12ac6d18e0300620d84055830b0fb6501437b94551ad108d60a780ad0056023c1fb83fd08022054982828d046a359a146d397069e4d9a11ac02b1b9a368c6dc8df30cce0e1c11a423f9b0e02b4015814f0d160a341bb837d21120ff41fb845704ba08fc6ef84471b9908fe015840107ee0d3c11f8b0c86fb0ff41fb845700561a2c146825d0b7a10041c481d91b0e0df46ef8db906be35a21becb1714ea078c2998b20847f1b6411f4377815a35cc04743619bbe0cbc70c430b88020ff41c58ddf1b720c2c70e433198622dc43608c428617093ca9f414f829e023c056849685b7010c9ac423f805608fc6ce8dab0662351211fcd59065e0ccc6a5422d8c9205c20f3c67b0502583a0b8c7190da1053e056808f07ee0ff469b8e10815b023c0a780ad02e24e4468241719b9e00ac6d2803104c63844ad886070df61c743c08e21087e0ac43209732815b053c047802b0eb202b40f38081051e05c411687172b6216f41fe86f51b1e0bc46c3422d8426100c1fe82eb15fa08b416d8dbe845b00ac02d862505a636a40a881031a4d05c6040802b08060fdc25584ad061656c430386fb0e2e1c743c082c3087e05c46db823f282905c620183fd05d6084c3ab8171045a370a0b8c02b08060fdc161866706c20b4c71c8da91b1a127401892db02e10d8602d8802861712ac109802b08060ff46d18db91c06016c34282eb1c2e1c041698377160e0ac411ac71d1c25089e02d861283cf079c047814f0eb202b4342939108060ff4175821300560fdc679828f1a121c041698b070e3a0b0c2a38ae283cf023c3ac81e70a1e02b4109802b044e0d841be82351a1a370c6d68e3909c201a41bb4235811e089c0f38759015a084c287836106fa053c11a8753061615dc3f6838d1a750c2e2de85c10b0656c430386fb0e3a1e0421f87cd061508d6047822703ce1d6405682130a1e0d841be814f046a56c430386fb0e3a1e0421f9391061733cc6848547061508d620183fd05d6084c6c387ed1b720e3470b82d3046a2b8a1bec76d0b7a170438b95b11c3a49fc9a3883886c31db42de85c119fe38341b0871724fe20e4ad8934686c308fc6c18db7080616f41fe85c105d638241698ae3046a1d4c1b08a0d033e06ac2c143619b0616f41fe8e030c0e15dc5b081d903c22a1a11ac5bd07fa0df41e383cb03b22d6450681df150d089e047875903ce143c0569751042600ac20183fd06c208d41138da10c7a08fc2a287170e3a0bac7048e070d5a0b4c49a87470e861dca2a2d5b11c0508fe0158da105620abc7038d1f0e3a594a113c759011e08fc113838d8056368c158838c8a1f0fdc6b1850f0e3a56c44ca44e185620e34113d5b10e3a041c113438dae82265211fc4a7011e1d64056823504261a343ad823f2b62181c38b8781087e0c2c71a86891bf108fe1fb85b7132a38649cb81c2846b36dc253822d9b6a1a2439941e78eb202b410985bd07fa079c11a822d047e1ca2116c5bd07fa08b46c1423f8e8e1d6405682132ec508d66798cff0e8a1d1c9d341e7842600ac11a8cf319e2343467f863d03ce5554ba44235842600ac11a838d047e18f431d86371b3e551c6d3438d80561db42de83fd1b3235e4b94837d020e49fc68c94cb1b7d08fe01585c30b7a16dc2e0823f286a079caaa867d1b5108fe3b685bd07fa08fc6c1972906fa041c93f8d1f2996382211fc5bd07fa079caaa867d0a8908d62de83fd1b2608b608295c2842700ac13282591b3102b63ac814f011e1bc4056939b042634341b086f11a1a00ac67885bd07fa33bcb9495c306f2031c68487012996339c116838d278633ea116c02b0806) (ReplayFast.packedGroup 6 0xc4177824d06aa1e6c951893686ab19cc03486f701e208a484682cd2ae50bbe03490810c7a24ec1778e8502fa24c2177d0810c7a24ecaaa8673049a36441aa94d705de1f6c3f187030dee4c0441e8007278a4ce499895470bba418c94895b709de13b490c85390c1524ee84084ab127300dc7424355a1023c5449884a5094e0d5483149319e2a01a412689311d0a24cc37b959f126f040c7b4493380621e6c04449318c7a19cc12688790fb620dc44a86930df61c0c003954720c600fcad595b7040e0aa439a930b212121e637b8101278a3da201bc673049a041c0828f151ed20abc01b944f2e4a5ce43f484eb20c64b1c26988792101089e11393250cad24b605984ff0d6d170e0eb81d50b62170a249c04509251ece30384d50b390bbe13287b284bb10dca8c829d05d208ec12e82ee8cfb19f4a90425d886e0a7417492a70eda1dbc6af825d0d964a0a48fc3af09f523ee96a9376857700ac15d47cf884e1f3a47bc5d92965226601e889891c309cc98748db80b65c7a465c39b2ce11b7601586dc8caf016c32b414b84fa052a280c19b12b10d36280834c89831304a1548b9873a39b2200c417080122be0f188da82fb00dc0be4829884e581a33ed663105919462e48b4c89f713ec2f9450d8cfa2202222c50d1f520b448964351882207e40fa88f6845b0d44116444387a25a821a8c1f903ea0bae20c88f6845b009449f822d123e0c1c17d894d1266009449f891f06ae5ab447d81f707720b640f1853312950b6645c9520845b009449f822d05b205cc17588e103ca14cc26342eb804a24fc1168443088a0b6449988cb07960f4449b81f712760c5c31686270c62250c3a886f90e8e3f2c3738e372256235c167882885b308b4012893f03ee07d41ab88fb03c6077c4a588e1013a0a3c313861f0a6622ba116c92d0c3e07dc0fc82d920ae334481588cb045a12949d7905105a624cc1ab82eb086e194216cc92d004a24fc0fc82d912760f0c1a88931077e0d5c07288fb12861084a9085e5247124c616c893b078624dc012893f06a224b4499841f089620b491b923314fe2524a3c88fb1243561416a923e85b30b64012835b07b22484499835b0c5a189c0fb86310ea21d1c81b82d30df24232490c35b0c4e004c0fc801b0c62008432887510e8e10ec6c983ec85b3009449f83cb07a224ec1a88937004a24fcb2f882d246648dc18b841d125a2484499874705b124860fb8357124124b61ca892d11962382496c3bb004a24fa492c03725e64be2481c9311205248633788fa92330194078908d272a41fa488c1f71222246487d825322c9246612682652241244e0fb81f5130609341318e9e92073d747b382d31ebd23f638882ec91f35b8cab5821291cb521441648dd83ee07e40b9967905d522fe2f581d8917320b491b92330cdd22de45c8f11116e22fc78347cf82921f3a337d5852ca248fa328c8e112764ffc47d44c792960bdc4b3435783ee07e421d891286a310242058936849f17643bb422dad7e02844a0417382e624cc4ad830512d105ce0b8893f05fe25320b8c2f705f22682012c63102e210c43138751049e08b42198435083607dc00d802506a20f341e7817306ae19442f384c7124223743a3813d1fc60b4416994f0898f07dc0fa8747098e239409e8fd9049a3f8a263c1f705ea088c470813d1fc50d5e1ab874703ee43e47f5822311fa04f4472435791f223743a3813d1fd50d460fa817107e25a7c116424f845a05c421883f103f607d449d824f124a0f34b0f424f886210cc4ab82f5049610d448183f10c4e07dc00d863103f607d43a884c7049e0d441ab8453079e58e48b8904b281a1d14337915d0b1a2622263c6270496187c0fb81f5212e42d42298877214a1a9c12d8e8b09b642aa127c4310c62189c3a8843312ae0bd4125843503ee006c01281f512320944129824f125a58e489f917122ca0f3c3a2938902e6262426384db0b0d24b612584310866255c313861f03ee07d422988771d5e4f6c35384db21f92466313824b0c3e07dc0fa90fb08a621dc87886a704ce3a7426d90f291cf1b9c07594f28cdf26340f088e68a1b1b6c35a82d505a63e02116c17112a210d4218843312fa24644c7896f081a06dc2f3829929ed05c630f863110920fdc0b8873912a219bc22e877d0df6222404784a50c5a07dc0fa8dab1b82375415782b11a5238b4b60822d09d614347128dfb0cce36ca337c84907ee11744a881710c3e2124316877b0da219bc294892c8cdf187c3188739111238b20b8d22f10920fdc22b866f079e0f040b8892e83a71d1c4c74171909218c431387510c3e1a8c0fb81f503a605c46e2824d1b5d05c6316861f03ee07e40fa871302e20bac49c8da91b3236b4169874712ad24e60fb824d1b8636f43a382b11275074e313861f0d4607dc49c81d28cdf253c3378848929f0f34668466f925e084e0fb81f50426373c6cd82531b61084e0fb81f5042619bc6d24947925a254249cc013003614c405249358c4e187c351492d93be1b044dd492992520ad415990b092533c741588f2a924745bc15890ee91ff275c47f90f704a23af2489c0fd05d124460fb81f51bb9243e85d9139055e3cba482c98312033abc12890f091ff098c1268eaa830306040c3818d1f55060673181811cdd23c60c981871fd923b6316861f0bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc82a904904f6409412582050f3a4b1c3e495ab0156001c154808d21210816001906302860a04742803304964a8c1aa42018006418c0a182811d0a00cc13f905504f64094125819104021f8c9c780871ed20814a57906c840b12a443f420184ce528a0a8c00320c61c6c824800704c61ba20a1c1430e3e42520a1d4b120f10236ad3909480a70a1c06340038006014c84093ab20f1014e0468052818f06f481240a39fa218947b4408d899241e2029c003272e42443b0820120aa014c0019397212218e4028808d014606f481b827d20923a14018878d285a13ac00380c10e060ac43ef92c71146225c36386110d25028e046807504fa031c742408d811a3a140de90370146031e25582b88147014c59e408d8006052c03ac1bd206d014e001824b00a6415403a902504d6094c742814b206d01d632d835c80a709a4100400380064122023d39b206d00be125826f0119000e02390250cb6000c98690788007011c81280031ed201d47d88e85005e031c029906d0d3e40dc74290810286028c33f908c80a73a1403a90811f6200bc023902500a61fc2051c6670145031e03a90811f6200bc063800702a254d4836415180063da43438143896a0d62063c047204a014e029954920f1011e0018f6900ea42047d88105008e001c0638897258e535c2448f14818f3a1484080c720da12ac02e815102063c52063c037206e42041328687040a050c34382e70d621be2023ce85006e40dc8408265007607f438180c10fc64b1c9c78897008e41b43438205147a08d43308fd1211a030caab80c6840b12941ac4047895617f2001c047000613347424003808e1294001902500ea420402b8151048e13b478a4143a11a19843808a3c808f000c8128037206e01d48408fb10076081416682d5211a011c0038143048e3a120a1c07521024c840a19054848f01d48408003204a09947d8803b01821f8c9c78703006e40dca9c92151fa241b4a669078808f000c8128037206e01d48408fb10076081416a908d0d020b34132863d0ca64f0c78a80a929ae0abc49287e309d64e3c242800d008e09149578e85052a54e41bc8fd0840b091c7428057040a001c9e18f1501ae0544136870109560034846942920d908161328204848f011c13682471e290ae69cd906c84db099431e80a901ae0abc492870309d64e1c003424784ca4f0c00382058e0600d606082b10619000e7d8865b000600d40178f151d0a133444f40038cb6014c03a908100063a14102827900de0b2c699906d0d02018c84685190e020b5412384a527ca4f444228f1528025644add8006848f09e4964874b2a8e14ac2388bf6840b000c742865b00ea420481b93c50fd21ebc26695472592227c00384eb1e2a02a431940038cb6014c03a90811f6209c41028191030641547e88003206e4f143f7938f2e421294243400386f209dc94c80790482091c83682cd0cbe1a0425580030a324232102c20504da41b425b907884db081425282710a1e40dca9a87bf000e556c846420584e2143c81b92c9273641b4a9a8505000d01d6824807520da12e415c9037006e0806a62902480eb412403a8f691f6214542658f15006a080481b820525920cb48124205840240dc28a8f150152132c32684eb0a0a001c31987ad0f6a229c3f195bb211a0cfc125827b040a4092100c5151e2a02a4265864d0ce600dc81295952592001c27582b30c665c943d6824b114e0cfcadd908c80eb080403a9037037a40941369078840319347d88201204a1b7481b9079099e41242778287050a3a1482a802f097e502c84693af212913be100902500a641e426790490dba40dc967906d00d252241548509211a13bcad48695000d13be12a825709dd142633a94ba89df3a14046c08d20a90cb683c82af00764efc742826300ba520413f9055097e1832100cfb1037a40dc824803b0c9a41e426793bf1d0a098ca40827f20aa12fc1968481090e13ac0268f15055e08043ef87e30f624e3c97e44ed8912001a092c10d024912fe0c8907927563ec20dec0372091050e83c93990ec2424201bc1431d0a00dc83681bd20c6500c840863d0982551c84680070e020ac435684bf1ed24f143f488a10d8912fe0a18e85006e41b40de906309760d6430b8588837b050c74281bd020a3da2177cfd1293a41e20dec1431d0a06f4114c1071e2906f603081431d0a00dc836824d037a1f6c37b80f1044f13048464143806e41b4018822920c60bbc840867920f24afca578fd11ed2089c0a18f1486ab52bc7b442ef8452418c323805b006e41b433384ad070e0bbc2a48007059a565c846422980b600dc836824d045242041aa80f1278a42347b484b506910d5601887e90dee4b1c49994d70182129478a93c3000d08a683c803720da12e4326867900620934a6e96fb1f623f44a9c81830f3a502c963908d277a03043868006844f0b4401b906d049a089c060800705de08a484042ef80b6093425694690dee24ca114c037097e41b2113c2d100b6364c3ed87e30dee4e3c07893c504524a8c84690810cbe129483c8715125a126ca2c97310a1214d20a1c03f05a209340de80a902861f6a01bc24d00d20bbc11380371d0a12a483190790a2a3c5415787a3211a1a54aac8006844f24e4177867300d200c41aa8f1502fa23243208227059a001c9da908c86ab) (ReplayFast.packedGroup 6 0x8a201bc0532102000c831802f095a3a14253906d006e40948248045098201c483c84a500d615d47e88919206e1a1c13c8359102a503c052873d04ba4f8a035c0532102000c831802f095a3a14253906d094a50f201bc02f0006418c0299081095a3a140838f152092014c840800320c600bc2568e85094e41b4260908d094a18ec38094a7006e0abc3ef9037100e1a1ca9583591ed100be824808b00d63a1400190630146226c9c7802f282e030a051c0a3206e022c02990810006418ca0c908d0d02050c00386b1018e1bec0a282e70de50516029908120f200bc25e906d0cca050c001906300d63a14019808b1b223da4951879d0f364c5c94d93010a2e144c35795a12aa2173429c94db10a9031e83c808b00a642040019063005e18ec0634143a0f2022c02990810006418c017863b0e06031e3498665097a41b2051c02f0146030e83684bd20f1028e0358e8500b6000c83180330116504c029908100d63a14001802f0916137444580a28117014c840904904e23a14035c02f09ae41e2023d39b052500be0178e850006418c02990810c7601ac94d808b20da030c02381432122051400386971e2a051c349889b271e031c82a88e120f242547e886072d51031e045906d008e000c83180532102051400380c7204a0e1c82440c7811641b4023800320c6014c840863b018600bc7428143212201ac94d8145000e1a5c78a81470d26226c9c78033068e50cc063414780a64204125827304d641549ef9024828b050c84880532102000c831802f1d0a00cc035929b2b4213ac84a871d0b71050e02990810006418c035929b0ec20b5c83c9055212a3ec430381a90b3d031e1ac92a31ed1011e02990810cce011a061d079005e3a1403580532102000c83180332536568427580c28117412402990810cca000c831802f1d0a00cc035929b2b4213ac138907901164ea4061c6fb2a664252045c66500ba225444d9301271e55443e2855902fe166a035d049112e210c3ce800320c600bc742803300a642041389419254642347b4834920da01743329079092a1f142ac817f0b3a181c84a402f8006418c029908100d640dc045906d0cca00bc8249079018e050c42188972832423406190951ed2181c03184950ab216520a1c00320c641e4035903700de031c9fc8fb1005e014c840863b25364b1c16b9091028641540d5846114061484812414380de014c84092f1204a011432c96a51a65031e83c806b206e022c836904900a64204332800320c609e481283870147001cb7b9094805f014c840802f204a0994824402f80d640dc037805321020114824802f20f10236132802f008a4092045c06b008d01d6190951080d7014c840806b04b24122035c1bd204a000c8318053210218ec6c8806b000e1954824807520da555484686b10e2204147b4808b1e2a0afc369408b8c764f1403486670fde211c24a87e925364e4c289851705a200e405486372b42116446685cd0a7205144374075a092022c03a8f688117000c8318053210218ec0308549044d01d682480532102000c831863b069242342a4806505dd01ae001906300a64204333863b00d61a4c44b929b0d2e3c5444a8879209101ae02990810e064122029c08d206e031c03a805301163a1400190630c9e01143f0906d20f2136c0a18fb1014606ac23080a50d4e4244035867505ae3da49d2908c8147022c742907929423f4426d807500a6023405190368287022c742907929423f4426d807500a6023481b82e5014741541c7835f028e2c6203ac05300ea41e2029c08b1d0a0234029903680eb129403a90250c9e028cb96906c8147023481b80a320aa022c7428075204a193c252833f020a42347b485190286051e12a9048828702340458e85206e4154a508fd106be0e3c58e40a3811a40dc063808b1d0a129414481ab011a40dc3278045294252b435380a51fa241b433a806b209242347b488ab2a8a001a045c08d206e000c831808b20aa028c254906d20f2412401b90250c9e563a051c08b20aa023481b80a300ea409432782852092195c8468715260d028e0469037018e1fbc9c787e92536023481b808b20aa000c83182e5050a3ec416b909127be3c5446d90488117023481b805b0006418c0198d9104b601d4812814301461fa43f7929b271e211c045907902fe06440c58fb11fa2043c9c187e520da424499893390c86177498193b909be17342a189968287000c8318033011a40dc254906d20f24e0ca5781431fa1028e046903704b6016c0019063006654c4051906d028e3f449c19078828f028c836808d206e000c8318033295e050e824958d1ed1028e046903704b6016c001906300664c54046903704b60a6c166887d26624ce40518007276a586a051c5dd0006418c0198d910c7e52649818539115901d603a808d8006418c33d814304960a0413d827f1d0a409482a8033011a1294254906d20f24e0ca578fd11ed2062c043879d258e02ac0a8924f212102361008fb10006418c0a1827b204a191c1408e8504fe4154824824b03ee0234836805d02fa3c54051879d258e0812051c00320c600cc9518147014508160019063028609ec812864720920a04742808d20da01740be8f15006609fc82a824b0f9256ac00382a90a164fbc081908d2b363da2046c00320c6050c1408e850066)) (q (ReplayFast.packedGroup 6 0xe1c092438d81f20e321f3d42107120e3607a802486bf0d7c4d3438b836e273c1b3c46308d2119c2e4836685930b2447a438981f2403a1aac46908ce17cc1c5888107ce2092164c38905920d541af899a871711a423384fb07d6518a1aad4cf136a172c1aa438985920cfc4e443878b7609ca1a8c33f13b50b2619f89db0ab20cfc231846505920e1c6f88ded0b2e13141a88cf8870f0b242ac833f08ca0e2c2cb8e01071234041a8c351070d0e2e16485c90bbe11941c583510be6118c23484651102220c43588650aca060c2a743518b92118c2348465030e06341a8849687170e2c70084d119f90e2e25b84bb1a010b262e482c8871301c4b788588870f0cfc23184651b0a36046be84b70b2d0dde1118370868f047c186433f867e07ec1a3837713a90d5616483eb06a90dde18c891a86c32344ae942c988d2119423385df05910d1e1a38376869f13d4433854e868f0d1c30387a1067e0d9405d841303f614bc5048455253e106c1c3885310960d84178834e870f118c23384f509ee173436089448707533c4de43778a5226f21a3c5e90b9e182419f877b03f6278448d834713890cfe4d3833f06ed0c3639a830c86c3118c2328360867f0cfc4e2437f811e171219fc5e308ca119c19f434f869e242a1bec58306f31a0c1ac43778a6627821b3c5af0a9d0d3e4af834f13550d8634684ae869f03ac1a7435f88460d521abc11b023e57744bf435588d211943a2938b0bbe5902196c80b06590d4643688650a9d0d3e23284670bca1f440e743478bce11942338346867f0cfcb2d4347a47a0cfe36f900a865b233c9c542c990160b2218cc5e108d211943a28563252e234465642c990da0b22186c5530b46155a115c36904550bbe18d83c32bca3e1c01242e5860e0f8216bc2d7237612a48eb42d7895a12ac8d442cba46e48cc49042c98e8a158a15fc6e7103d0ae620c8d2a84f30e8c1d4839d145909ce0fb9457017109b609381f684cf17ac12ec14303b1096e28296ba848f102cb87422d81fa0bb2112c2d100c20892113c2790925004e00986248427004c378420180261a120fdc0130d9107e6009852c83ef004c23740cd8026033200ac013002907d60098402837b004c200416b80260e320a7c0130715050e009816a824b004c1c440a380260dda045c01306c101ae009831880cb004c164405380260df2014c013029d0096009802880430784b8b401b80ca4ec2009c013011601ac125871f1269004e03580250496008400d801303ea028c0fb8a410a5e0292010c06b049607d40fb80250426014c12383df25fe07ec0298247004a004c0fc801b0042050c21c83ec814707ec0298247004a022c03580a3037a10dcb268713042604920fdc053048e0094035824b07b906f61168053048e01ac10083031341014e035824b03ee07d443b86270c3e022c38f86a2804b01ac01283b903ee01ac0fa822710ee092c313861f2ada014a012c1f700d607d41138877011618b430f825d03f600940de96e301ba1c6436741fb84b609740fa822703f604bc1a7425d87e20fdc42489a484b725d40fb806b03ea089c43b824b0c4e187c353809f0766014a113c2270c3e18c40fd81f5082e04bcb0c4227844e091e045806b0496189c012841111f2091a113c2271349091e04584531091089e035861f03ee18c40fa82270e72222447f4235837e07041f882298b620762113c1a5087e022c3c082058b9e3092100c06b060208b20e9c2631d5905ce12b8e9a811705cc01282a9045a022a0b9c08b00d608b418089a4824b01ac125801303f2006c01083dd07be10dc1f6408b80d607dc0fa96391222092c313861f0d4e136c8ae403b80760492035c06b0116074c1ab80a3845a269417b896e8117028c2f781d30f02187c318892f014605cc0458739111245ba0b9c1d302e623cc0f289a482e717bc0e9960082e310b492140a380d6074c0b8817303f207d41758357014505ce03581d303f207d417583570a6605ca0b8c9d90a66074c476877f0c3e18b436891690a52251a051c4c7133d01ae30f892f014601ac0b882010c62022c39c817f03ee07d404e828f111207dc0fa913121de45bc77e822d0062502c49192210e1a486a100c1d30a66050a0b8c0a303a6051629987808147074c3bf892f03a601ac0fb81f501460a3c04e8143020e05c20a1c145028505c630f862d11da1b44294832b128e0fc446e9168814724bc313861f0d420284252861f0c5a23b436880a322d214944a340a38c3e18b447686d103a6189c0fb863103ea08b40b8817311ba0fc421b95bf0ea2251c00390e922523bd4338836680d724bc100806b0786028a100c61f0c621ce4444862d0c3e07d48239023045a0abc15882a91e26421c06d86d683a70d44012419185ee0a6420f8190837b07e40fa93dd004906467e586e7248105160a28915028623a40ef88ee82fb105cadf415185320b8a0a3c0a91249051647488d88287241c474899e818f447486d82511dd1030e3a380028147189c318875103a6000a046c7450005022e20b844280d7105cb50405383ee07d44c18913120100de0c58e80805f0e0c1bf84048007412401b80532102000c831802f095a3a14253906d00e241e4252808c806f014c840800320c600bc2568e85094e41b4260908d20f2412401b87e911424254b7b80071122) (q (ReplayFast.packedGroup 6 0xe0c341802708f21344b57840305963522268c4790d06009c2ec96210bea1b9c4408ad305961cb223cc683004e11e42e58ab711d631f223cc5d9004e17d4440862b059617bcb00447788f211dc2684347843640fa19dc40d076a1cd408f83470ece1dac19d819729da00fc23b84730cc62272315c0270d0617642fa888124663f2c55c43838c561a0c01383830f62172c4758a568f63009c341862b0f620e0e4f785cb070627c23d8c8af01d629923d7c3bb2e191e9e17d95de8f47107c17b844c8eef102cb2f4683804e17bc3c0806b0d0518ae5258a1b1492009c2e5842d0c551cce23984b28c4b0e8ca3e922704f11836021810884f3102c39940278c1a078c0f2802713d227c42eb855713e5009e30681e528f201ac13c83d9004d0c6650f88690ac9009e36c85ef1472299c39a918d233e009c2cf406b8bda0c6431280d301920e3403581d68c4b17b418c862d080201ac1c686248c1b1834a3c877703c22ae454b8ab70f23175c3c4c5cb0f991dde5248a1b1496168c4f6462d882e04cc0df460d8c1a311cb5585048c1b17642e591c10bb218b430647518b9614123a5c74714751ce6a3e8a0e8e5f1b84646472d88062992312c1db07f61894309472ba31e47b2386d15d223a093486d46f984d642d2376d2a12d850b0e96495d505850c961388257224109de138826321c508c6119829d04ee08c496686ed00ca0c9405146b5888a1ad2379c5d724310b06141935105811bc61bd9512867327e45558ad7076a047c39a8338867b0cf416044578c9259821edc4352bb251e41ed84568d57186c35546dda9d22f0236bc29f01711b4e9aa85828d5f0b1c32a86ce82d34e6c271838e80eb05a403a468585261a1414541f9851a07e22c2c4050d5e1cac2c246978d2e4562368c61728bd1b2695093570b0d1b1e2e58a5c8d8b16cc31b91bf0b011956163865505811abe2e0872d08091ab601280650171033e14f80ce8d471a8c841444f8a1a113a353c42309f51a8e253906e8d3f531416246979f72152c8a1437d82ba17b41be937a8d0b193c3504683a8f20f6413c90568cbb538432e465f850e0b1232dc65b0cbe129c57d465fa0d212b473f465ba0b241742558e7c8c8f0b1c162804f051908ae3388647045509e632f82790cb5198632c92008cbf09e41dd83af1455196e51d83b5181919669b78c1e8ca70ea458b464188121b7c1d6926a8c7f108c440942f111918e620c840505420a7437c46378b665252319c59f20f518c6211880c8c1b1ddc30686e728fa2eea316c42d2d8d0b5e16b8d648c4f1c7416246258b6a02e230fd39b06924a2230ac53d0e5d184600f853f0f4d1836a3e8c488c1751f463245af82c216ba2fed4272751170ea748c4e8b5f055c01245a58e6a1186230947c8b4710ac2c4c0eb0d1115962eb92e68aaf20147e5455390b24b9a2a7c135279d033e06780b90b6a1142262c7930989074e0e990a28a93006400681348a8759d4553452d8e6a1daa290c4bf0fdd14762e485cb197d145e371936c8a271b8c90c450f8e8e312a285c74718d514263be929e8a0b176492b44f78b524b9a277c47309e913b620c969089a312fc26344cf886a4a32266c74727d9037e09680df279d004e3b692d68017004c00544cb80261e22263c01310e913160098614897f004c3c844bb81ca04dca1f44b98d1a1da225bd4e10f1a4cb225ad065092f181c82d4493882e118a244c5d714bd11c63c794e918b9030e0618c6c88df104c234c4331a25119e2cc903e88cb1d1c5584241a9fa090403c93ea88c7173c19581c3009202be21c8267015e4d82230c7471171110e21182ff24525142201c3bb2dd50fde1dd84fa87db108c2058fcb05ee48a21c3c2ff083e16921c1c6e72c410d9e36f962086bf17d444688332ce90d5e18d83c326bd0d560ff8ab3202d0d463bd888e81871d4c061433f8eca036c2e880e1024e0e1a164c12f063a32cc0fb8161012206ba15fc29902e1013606c82c480270b244ea8355067e0d4423388f50026078448d89c50bda4f64a3c892b01ca26444b88429057d004e1aa83510bb2004c48d8383067e23d41a885cb06bd004e23184650bda10d402693d903b2046c4e7801306ce4a546be8d8507ee36021aac33f06a217644d388f503ca0d5c4de85cb06a90d5e2ec89cf0ba207941ab8460871712f42cf435587760d5219fc33f06a20b244ea840307da046c2ec838a87db1764231846908ce269caec9447279e246c2e385d1017606dc4de8825109e0fb219fc351087e176419f846908ce110c4e785c928c61e046ca446188c611a42e489ad09c1110e1a882c903c62754201c91b046b057490e931307f20fc420182350386034c2d981190719100e096812707190d86414881b06c101362f6846308ca4f6421a93cf015e07640fa804d20b615d482c43f7896e1e321afc46908ce06dc2ed81e128c50c6629f8167025651120afc5d70a3905560aa815f03ed0b26164835f06320cfc1fb95fb13b50fde19f846308d211941fb811b025a049c48d89db139e0f9c2a7899110c621ac3a6969488030e342e143f7939e0cfc4ed8463123626f420080bb01a60324092877312e20fdc4e2440188ca119c0e081bf046a16c41f8813703b6039443889c487ef4bbc7178fca87db4bbc4e2435fa99e0d7a1c3c1c507e20e340ea861302b2) (ReplayFast.packedGroup 6 0x8c4209878f1b922acc0518881173a2b3491985ef2ba61b64298871f0882167c934433b8a0a2aba19cc6c1193d028e05185ed1256009a0e3c5d908460fda051c0a3038e27e211ec5051485071e0e381e3014629440138433047a142218ac30303fe42ba11ec1c703c6028c5288027047a071c05185cb062a1414522431588664a7c20985ef0f1e37245598a151472282c0ff85310e3e0bc4348859f21a108f60e381e30146009c1188a50838f0c5405181c7047a220491995d3111a20cc19c80270bde01d439c874b081635ac31f8c70862b028c11e88810b96009c92283148673071c1ff423d8bb6575a0e3c027047a028c2e585db0bde17d40e38315885e57143a38a44847b009c0518231062a104c21785cb2b8a1d1c5228dc90f1e282c5598a390db2299c0ff823c862b08c450a42e58bae2b4a11dc41901b249b40ca86ce832f31c41828a88832b106414e80d90ca903a614e82ea8147028c0ca87c8814703a4a644013886e106414e80d924da195400980a30116579a074c1971106203c0ca802703ca172c11d85d9084603a4549423b886e106414e80d905d649b40fe802b0576497418a8338832f06540cb8ac2843703dc07d8024832b172c2ed81e10be6065410d81e10bb6220491b92ed18e22234419823b1ad62dec0f085db110248dc9768c710b9622344198027053a03640f08421101a1bb41729267164508ee10d819703c2176c440923725da065463885cb2ac6312210dc19703c2176caeb80270bde07840e3c075110106560cb821a82770ed408f833b0276065203ad2332ba61d0491f86db246e595c09b958501ca19bc21b9663047608bcb3b950f07be0fd40a7807503ee071c2d985b10c6e0e2c2c5421b8bde1e040f085ef043641ea236c46d07621cea32ec5cb0a0a31c230ac8b50e15065e0cb83ff804e0b862198508854b0a7436e4197804e065c2e587bf04622a4c6e4878f150a2aac56b8735023e53b440988690aca2b4a118c29d067a1b74219928d253e104c15c82310e1e008a11ec7352045065e0f085db004e1bec219928d0b9610bc1708197004217cc1a08b7b18ce220c44388850276203c432884d0f961e5419d86ed079a2c8c11e853118b5065e0138433253e078417085db251a0e5420985cb1b921e3c36c8ab30be6065c4438c3d162a213411e8531184d08f604186910e65065e21781e10bb6009c2f785f32b8a11f4a968881110a1d0436d80e52cee1f2c17683ff054a08f430a80290d32047c0cb8081021214c438e871f0cb91a665d38b4d03fe4074811859f0eb61a6480f433d81b20cf23d4c71705d91bb60108c1485c3176c219829d2cee172cae642b790d220020e6c6c10fde1fe415b4095884a0732013c095004e17bc3768908839b088c1704095839a025452e41cd812a07343b8c1e11599025604a87a9004e302c3b893d901ca2fe42ec85cb0dbe48643cb88870be11dc63b8809514511dc60e681e11546025601380950ee24f64072866914c9025601387a90fa24f6407286690bb2172c04a8cd48fdf172c434882b29bd1ea63d480270bde1bb43f78a288ddb51e4376968a8fdf07340f08aa30f53009c3b887a92d151dc63e887708f53009c2f787a928f21bb23d4c7a90ee31dc44fc47a9804e17bc3d487d10ddb10d42f681d902ce58a49eb841300d60e340fb83db279e4a4c04c804f0b6614c438f859f0dda0a3a3e8c7a9039a07843e4c5cb0f7f141455a47a9839a0784a3c87918f222b4a3b8c5a314c91bc62a486dd053e03fc37847678bb247043b846f1821214c4a0646e581320a3a36ec41301b20bac98c93ce86ef0e941bb46bb885a1ea2305cab325fd07360e68bef039a182ca3c8c5f2bf653a2305ccbd11d62b321a3d4e916f5073601383470c1607342098aa30bde346a0e6c347004e17bc48486f10c160d1c4fc85cb0b42220491988930399182e30583470de207242e586bb0dba558c37246f1804e0d1c319c4310a1317bc284460b868e176c2e585f5110248dc975889319a90d1e29886330de2009c3b383470c16168444287cb154610d42f6962903b2059c09b928d03ee28a41ca925b279d182e37885a1110248cc7e5860a868f172c1a38a2900422f22378c7670de20d1c2d08881246651e47e58ad2868f168444085ef05960d1a378c0270ece1684a3c878f1546220491b9657026e48ccae9874108624a342098dc90bde1c7438f86f107260ffc3df80d9058d1efe55992ff16111bc6a0786f08f6b1b0450a47b18d822a4a369c6c116f518ce2f786328b031b4c2c047678bde14d23a1c5d72bad1cb636f8a9a839b07347e586e5954200845e346bb93d2287cab18a268d5b102c5ce4683851a1ab2334c42d0d11054617c815084cf10e41334663881648aa172c3b905c900de0c480368c8707943184479853a0efa23bc64311310cf6a1b829d0866104419e42db8842205a0ccc19905b504fe0f0813e870703940b843679102223416596fc839b2b440108c6281d3102c1fb405f875a102427d4027804e0e0c23c86832db628a45518bef084222bc2ed85f51106221c4268881246e07341b385ef0f0219dcb1086690272017c4288c010e862fe436d80e90dca14644b6847727f61aec390868b0a6212bc5f2436798160d9c5fc462b875a102493544d1860e577a23cc38317b1100eab18bce8707)))) (q (q (ReplayFast.packedGroup 6 0x29ba1f1c301077211221b7c747147d05c614c82f70bce05c2171c3a3248e235c41988d30ffe234440d87472b8e0f941f182e309760dba284ca6f0f4214222d0c4df0dbe207a2b3c5dd194d156e34687048a1329745388a51142a1ed418294bf14c913be2e684df09dd0cb62e6832c8a031b8426f84cc82e31b9c075817089f3177426f8d54899b03ac40f43ab8e8a288a1cfc3ab073e4b121d5c9ff075628aa234c469093511f620b95dd025607dc0e2432d8a720cb2238c5ab10590a5e5378533052d0d56035835488d31514233c67f27360bb214bca6f08ce297453887a10daa28543da8a71052e28a417c9042852f10cc40489f920860c0c5058c57245e291414b8a3888cf29c45378a510f4228543318a6488b75c7453841418bde1e146a9413f818604fc0f28c85018600840a08cc3197a317c3a68511198111463e68bee827f57ec09f41418c6657ec0a080c3004207941bd8cc2828311440a0845a88cb234494b925e8283030c0108cc3190a00842f7859901861764232878f0ea610d4917878f06aa04ec23388c702821d34468881b252e497c5f48377167d119e58d8b75177e1d1417a915a88cb030c3b8445b88a2030c010845b190a00843c7808c88b711c46404451827e030c2288c3103c2030c4658acd18be030c1c58bef198210b408f872888a30084661413f8042030c66196b9110248cc4638c5f01860084661813f159a5ae444092332c220e2c5f74441881e116a1fbc14127d10d5620c80d906aa18b40df9167025616c41c683f688632a441808a8287d70c1446243b595420c1454343818bde354a0dec0fd12560e243b985b10b76059413981bc86ab036420c962708a206fc1c485b702560a347b640c3818600840f2843f0bde0d521bdc7450ced0cee20481c685c3185444340c38186172c01085d905c20dec1c08c990be222044419233253a0cec4638c48870331c464b88c70e9a0504468929724be324a1bdc2e10bb2030c2e5802106f6327c1c085f11102220c919929d0676323a1c0c5d907020e2c5e9437b8bb2172c1bd83b5027e17c4440888324664a7419d8ab8876b17642e58abd03c210bcb8d95d7112654b423e87411102221c5e980e50db648dc45a92452cae2e0c09b86c124ea1c2c596437b958204fc64b42e18bb2030c2e58021076a07841f5837b0cba10c417085f11102220c919929d10d62144452833b118e2f045bb892b0ee61b042d88137252602ec27c87450acd0b8601083eb0186104c2f7846905c110c621a80d922ce4f3c1ffc5b1251a58a49db81d886f717642e580210bde0ffc1bd85f1110248cc45288c708de2a521bdc0210b960dea1ffcc7115b6231c3a6814111a24a5cad78ad487d7030c31943b5818600842f785990efa41ea1c5c0fd03b50dee2828ab08677137c36f927d2502146c2ad83eb1015030e01080c306f607841c5833b07690fde0eb95b502110cee2ec833b01fa076c2e585f1110248cc4638c4e8677323c3c48bd883b710e40ed81d50b620cea1dac021018607841bd838b03c21d1455c851115750e2e55e85cb071603f449587730b620cec2828c4a871717645e983818f1232221bdc0c303c200842f7837b02760e041c5875302ee166455a87450282400a1c5c13b0826282411881e10bde1e3c6e48ab315562a1454981ff0a620bcc178859d0d22434209dc413267e282407e892b0ee616c419d944702764eda1c0c1e115b90dee1bd85d50b961d141c091c12c210e065fc851118010b862e585d9238251f4170437b8b9617648e0838086770e240b281f724aa042402181c0818700842f7833b06aa10cc94f80c301fa24ac3b985b1288e4a4c08781f7027701e43d440c388664a3411885cb0bb2030c2f98881110a48cc3ca85cb118e04fc55a85cb027e0e54209878f1b922a143a2876900061a2c1bd860a81871764aeb8883110a203c43287cb0f2a030c11886fb0f1e2ea456e8c3f0276335a19dc5ef00420cec1aac7811aa50cee01083550716172c01083b50ea60cea1dac5cb0baa17cc4418851110248cc1ba968b082600842f7878f1b920e24559859908ce40741da82af056241cca6387192a862d24122860a876b58445b2438b8bb2575c4409233070330147e58cce86eb10d4946968b01b2459c9e785b103b21404313435586aa172c2ec85f3110248cc09f961115450d562ec85cb06ea575c061888108261e3c6e48c0517522b7461f8b4f05960d521bac5d90bde119c2f9888106ea1d4c00184cd059611921bac0d9279e10c43c78dc90de24a32046c753011904fe217813e86771764a7485f3110248cc04682e1978a3f2c63040a3885604fa010c02101462972150c5c909f508ee36f95fc804f102c2048b6a8043009c016802080eb2394b2f402181460b8401081e518be4ffc566402185c2028c03a80210d5a0cec1704021804217bc3c38027086e0a7420c80d901d2065411d82c700560a84358925d0e4e4a24b3d838106ea55a43af407585c2079401080a3004e17bc00986ad0776071c52396af00ea20b219dc42303ca1eba170c0210146009c17081e1005a2ada170c027005a00840518ab70042028c17093ff188d0b8601385db0042028c2f780751102138463f4021804e0b84010888f004d0086013802d014629740518771014616841c595fb0676008462f438b804e) (q (ReplayFast.packedGroup 6 0x17bc2cc878f0dd705dc3a98a4502925b2a165c42d2716235443485d525ce27ca071c9f903c62942061c13f299e07940f0817d01862ada051c0a3063a1ed418c89f90ab217bc2cc80e3059640fa0a0c1490681038e3758a6681471e243da831d0282028c071873b0b9617242958a588e77107c39d40e38f6a028c18c89ed063a10ac52685c90e75028e0a0831d0f6a0c6409f87ef083e203405195c9246e20b43d3865101c61f1a406c13f0f965ae444688330bf21fbc3d18a928fdf2b0cb6680a28f8f10acae49237110220b405186eb2d9a1e8c5d344f795821f1c55d4141863a15640a0431d89ee0c743f7880d25aa16ba406c75f0b5d1fe609f8a6c8fdf13dc18e85ef2e2616be2d784eb018629b22d7d4cf0fdd0c7627b87f9079e06b618e812f1966032406981f70b5e02440d64615812e18523fcc4f7299e00823f8c6e70dc22b4227bc4f70f6a0c643f887f915ba078c2e5844f199d1fe627b8c988fe313dc0be8cc28fdf04fc52d44f789ee1fc43da817d0fde2032165c2cb11011fbe01092d50b96008409781e3063a32cc0fb87f90fdd203627b87f10f6a05f44064581a5421602406c02125aa008409781e30856176c18e86ad2bf632cc0fb84fb0ff302440b0839503591fc627b85db02fa0c643f88417004204bc0df80bb190a3254164859105e24b9c441885109de323a3f8c17d0f6a13dcb55842b2a5a03ac64744f78fe205f43da83192d5e107c010831d159a105c09781bf05924b5405d81f715ae1644549809102c22b2420582f7035a11cc1ca8449105e20c4428886909ee13d23f8c3190f6a176455d855715710b7e14c82f505bd1fbe2ed842b115e13ec075840b17411f469758c8c8f97172456b47c78b92224a286c5db0f96323428687c68f97352491988a48f931f2417f82f715211f2656082f915151f1e2708c928f6b0eac5dc47af81ca54b234cc09d2861055618d8417025e32cc0aa869889db13b43afd27707f20f3c20785ef0ebe543404e96ed0f3314c42ca475f879e103c09793cf0d32032406985ae89db17bcb8943ab875613b492c85c729aa14145e444ed863213b455181e317b113b61d5831909da1d7c5ec8c050842574439d475f952e2a7c211873b0b922a72276c3ab06322a8c5ec84210bb60c740978cb325aa144406480d303ee2d942d78091081606b41ca84fa8543102c15043ab97720c64276878913d217bca67878f0042286451183ab0b3205dc3a98149200518968e08cac8a23172460044ed863205f4010875f027e288c4f48a1d03c610842e5873a86330c6431284ed02322ec4aec8bb70e8a2ecc2888bb48ebf286c0618bcc89db1894276875f142e1e26a67813e8ebf1e3c0be813f0d8e141450c44ed8c4a0c645d884ed1435145e17c85168c4b1ebc3e387990ebe1ed420095d90f921b9c3c48625085a1c1c61847898bb21e2461747c9885a30dc5b6870718511f1e3af85d90f6a04fc517878914611ed6a6787af8ebe0c6460f47998f5e1d7c3da87c72bb21e642ec8c350aae30ea3e3d4cf0f6b1ebc3af83190bb20cfc60c878918351ebe3af87af0a5604fcafd8a3109121f323d7c52b00410aee19382ba8f3357ec2ea87cd18711cbe373872e8a1f1d14287470785f21c1a3b8c86910ae48c42f844ed82fa04fa1c1d1c111ed0c661c1831917710e0e18c84ed18720cfc11a86e707061004312cb6f16d61d142e5876687070bdc14c862507063052276c3190ee217e43cc81e514711006959916709da049c2da84008f3330e41f68b708ee330c40618a388e0f176437086c10e0d0c663af811902fa008409f8a23144223dc18c88d48ebf04643af450b8e8a142a3afc17d027e1d7a244c5d509111d7e2ec84172b7e57ec0b5c7cd14c9046692c8cb301a6032408c413182d604c40b5815d012e06ba3a5c5d7070d1ceeb5c93c911011b363a688c70abe56ba071c6cd01c51ce62708cc88e671384619460d80921832394c6d5215d0f9e0d68127025a0f9a393c42b26691c662098ab284bf097c7b5470f81d6145a23dc43708f5034607b80d084bb10e412e448580a21212385c00f2b051bc630b849a87ef0fdc2af96468b571bc42d58c0705f62d42378cbd519360bf459746ed836206b4367c09f0b29140621785008d631e64296416ba6260c741c64119824a16cc2d881d903ae0fe407c838d02d604621fbc5df07ed1a660d6809d2c951a0e23392b688e303942844279881a11c413c467786020bdc582466fa6e64f8c084422da8b64b7411643538ea631a4001412982520d4a2adc3af0ab513e6b23885d09f10df61be93128ba71d147369610872709141c940fb878a03ea1c1d2512842174c1c1440181b20e3420081590d05197614e88fb083213b406c81bf0f8e049c10d4637825a0702319c5391046591a316c0e50b4111e637a86e105fe45aa04dc22f2c5a11e41e5809a8c4f45a4223919a8c2b024401240fb8636595204dc0fb01ee026c012451381d6144a305c833075e091a2fac3af2b8d04a60948131004916ae18382ff1609156e1dc8b12899b11cc8e1445b89be1b9c22d429794de14cc14b44bb8dce133222dc5cd0e8a14e44118778852f12ec5378455097629bc0fd8a5d14de0a5c3d087b50a5e0bc422d8a6513f248f4458855a865b137c2f181b7085e0cb2284c29905ee44f225dc5090a66) (ReplayFast.packedGroup 6 0x27c0d7855d21ad08b61d7840b1176230c4078833066e0fa4116415f825e245c1cc837b0b96067405f80730bde055c0b18161156a07dc20e831715ae1b6439a82b70756027429882f1017b04240728ad309be15944408883253a2144432815f0de619ac05e43ab875e102c54280e124c608b21ccc12f00e62aaa00eca85003a20c4434874315a50e0e2ec86a6869f172c2398383110617c42d485a7069d0e0e428886510050dee039812f017e2b3420595fb054230c21a0c40b054310840f182a0856f1b5457087870d82486a0e7c41d2e1106760e7812f0bb2102c05f80730bde0adc0ce851d0f020fac1a08ce0833b01cc09780bf039e0adc2ec840b0bde0dec3c0819d068317bc1a086cf20f50dee2e485cb14fe30aa1a0c4210bde0d0427d8137072a14c42ca81b2856f1764b5785f3111a20cc1bd8542833b57ec210840b07d606743178c0a839f078c09785d9017e5abc2f88881246623dc56e40e1955607fc54240d1873259f205fc0d1171214ac05f81cf01a25b3464f8c8f056e2f6205fc765024e038406d80be839f03440978ac281a356fc1fa8765024e038406d83ab01a210840e787ef0f5e0e0a0e7d5bf07ea1d9409380e101b614ac21085db017e0e0c07281cf246e20b46b587a318150346295812f0f960eacadf84070eca049c07080db017e2b4c570874b154502fe068821b017d0eae29581e3025e2a4c09795bf07ea1d9409380e101b60e0c072821b03c62b4c5708aa30bae107c37185170ee220021c1c4e5017f00940488108817b137c39a847309de1d6424884f30a9a02fc05e811d097e1afc361853b098d0e0604e951a86df113c5ec43478fa22f5a18ec4232502182c46b42b788560be43f682b70e1d0a862ed891e847b1f241da41bd862e0e5c9a641599792155c632412f846a0cfc2ec8153025e0564afd87cd199505665fd8bf12db606f2097c2350bb2056411e812f02b217240a983190bb21f3439a85d30766323c5a4841324f105660a98235180a054c3ba8bf8825f054c18c82350bb20cfc0ac82a12bf604bc3e68b9e825f04bc66b42a18bb22fecb6d838282b305640a98319046a1764493823d8aae333a0acc153063208d42ec89271809054e495877301fa16c42dd815902a607dc1398637004906f62ea87cd180104be17b875680e701cc2e485cb025e05f409f8a58825f5744039c23d025e05f409f807313f1065e46b8833045901ce194823d0146065c0be813f12561dcc2d881bd08fa01cc38b873b0701065e11e817d027e04bc4fc823d02fa0ca405181bd0bde065c3c2823d004204fc3a9873b06de11aa11ec11902aa04bc3df422d88160f8a0cbc3290bde103c15080a30fb20c74016933f0ee61e3ca67813b0b3204fc1168753032e1d1411e915b23de1c043b34197942229ac51f8197140a0c0c3a39162863b0a8409794cf05c304fc4fc42a1879e103c19482a1267e0c62150d46b025e0ca45498acd171e05541d5875f156a2b842128706825f04bc15081e303c22944150812f02aa078c2828c4e854304bc0f081c9065217bc27680a30542533c01085990dd616ba150c43307821ee4220421182921b320cbca6b0d1e28120a0c6c105c217c2097c32902820c6418e85d5025e1f2c10885f2825f0234ae8812f065205041d5842b063a175404685f3068222340a4883302aa313c3d18b7a825f0ca404695d102820eac215831d0ab217bc1a08137025e065a108c881246658441d54197879e1bb207bc3d1063608bcb1694bd0422009407b95e0828305043d3808d0bde0d1c21f87cb02aa065c0da8aad0bb217cc150888d10660f841808a92832f02340aa812f0eca0d1c21f81410f4e17bc3c386d521165c2c2268add032e2ab432883e1060e10c20cbc15507a2415c82596970eee065a226c2c9035a16441ca83d10d520f84841870308610d1e0a087a7011a2e3c5614141811a05541a392590b8e176c2f781b508f610842e1814118da5ae4446883316f611341808b228283108404692590b8e176c0a085c3011a49642e385f3111a20cc3bb8ba88b87023492c85c7196602ec0978765059206b42c883950be613ec441840b0d5a49944288ba709de2e8223dc08d02aa49642e38b8f0bb6170c64c85f3110248dc23d45c3811a49642e381ad078a2e3c2e141b5825e0f4404e81ad0f3206d223dd5e3189d05561e28154868f023431f85db011a1fbc2f9834708f6220231fc7cf0e7a5744317c4210816176c2f984fb0c7e18bc440473d8bb60234b6685f3110248dc21795c52cae1d0409b873d0b8518fe20585db0be6231431f830518e11fbe2e48ba688f70c6c1e2847a8f9f2e3c04647c78f024642328c5d50542194458b87cf165519462ea865108420d0427d81490f8d0a8653b8a7d14e629d420e82a08f8f102c57347b98f721e02039c0732c9d1e9e08c808c84af45bc77e825722611e262e48a668df3558c6474381804229b2192c70315ed09de19282772c5d0c968b286f91d7d0b2eb1583252d1a4592046c2cb0ab202341c0473b8ab21d4c3a2846b8bde585a046c08d0bde1e3c3c0408d85961564046443b878659a220ad60d063f0c7c37f870123d10c7e8f9870323d50b2e0be80dd80421fe2061c0fd08760a7420a88df01ba0c7c23540a3863a1ed418c80c30145053e0a781be8187030c07182cb0ab2))) (q (ReplayFast.packedGroup 6 0xab400e80210bf2299452883ed1429017e05d805f0bb200744f487b5055a2a5c318883110d2138454e405f827602ec00e80a300be2a942e48893027e2aa202fc2ad0bb20b842e4805e85c32b3c55d86e70c55017e21685d9027e017c27b413b803a02ec051801d13d6176401082ad13da1024221852b13ed02ee09d80bb0f6a176c01082e10b922fc4156852b17a219045ff42e1885e00841708bf10a56558c5ff42e18bb60ab43da802109c2017c4408403246e14ac1a340bb8276007451087b5003a0ab405d8a1a827704fc47585db003a028c170813b05ca30dc00e80a3114a2354434873285cb23ac2ed8409075a110c1b38738827723ac2ed801d14c604ec51842e1855a143205dc40901750b7e2fc812085b71f4c46a938a82d705ac52842b787ea1392156d4cf00410a9633d838e85434dcc2ae81c083ab4ae4187807703a90856a1e92b903c301dc08440dd8b620712061c5ad0a3501ce00e80dd063228e401080c300e506f636c85990cc105ae0f081e51585050601095bf080e17e41d683830b92144466583ed0fdd04fe295802081bb0084a6783290ab200742f787810db21664900873514cd0086010801d01b9008600e81210042050452e413b8812110a010c1bd0542008410a968a8043007409d82a5024204fc0108121091205aa0dec1bd0543007417041bd803a0a8449580fd0ee616c409b81db22ce01cc0de8021024228cc51a86cd14550a8600e80a302420a840108489004204842f785990f021b64900865914da249c533413b803a008409d41bd803a04840108a4514a206f453642a5824228a2150c0a3063227aa068c7f101a22a8213cc6f9193d078e0ae81ae839f18b4989401d803a078c14880d922ce171c0e782a10cba0424072952d085614c413c8be4854300740f1853108020bc413cc1cf0bb609e400e841922ce171cadf865d25aa0a843da87cd183630a43a8971118210a860e785db04f2007414880d90212039420c81bf0236459c2e395bf0cba0a8464785052e223192150c2a125ce220c432845108e60c32150ccc10cd230020e7c01d03c60a4406c810901ca14c420c95bf0cba10040e78ac7153219a456241cf803a036420c81bf023656fc96a8401039d09e600e84192b7e03640df81e3052214c408480e50236459c2e392d5080222bc0e78ac884e7111c8be41cf95562b345698ad7039e1cd444188650eb1095e6508841088e196a0f1c01d0bde078c3be891c83c700740f1840122ce19742e3825715860dbc6474257803a03648b385c70bf2095c2f788af01ca09e212bc01d0802078c570801d22ce171c32e92d508022aac2048aa305ca0e1a0f1c25703c609cc64f801d0cba32145ec85db191e32542a9851284e709cc56181e384e6095c00e865d03c62b343c88aa284f324f408442738802007212bc5f90039090e0c08fae845b17742b44211875e09e2079c01701e5073e2e587ec839b10240e7419d87a21a620bdc42505bd057e2ef8be082b310242fa415382a60e2a0aac33d0549053696a8154827f1b1c14b412f82fe0232051c329014504860bf813e823b16c436240f3803e09ca05ed2870b0d007605e8ba7003a02f4a8080f30e6a11845bd40f3803a02f403995010b9214145b340d18fe21cb2063c0c72d3a0acc78d40c7a1a632d48aa40bf864e03ca05ec01d299e02fc08e85db2bf6540420980bd2a16034439a846102b102f600e80bd299e14c405f95fb2a0201cc36c8719018e1cd4068c50518cd031e03984611646316c0ff869102421c7c87040bf803a533c03995012bf6141460a40bd817a007409780730bde533c209846f2bf61b543be87fd055a1c6405f85db01a210342f7877d029a027c2c891f90486436c06382b516862d540e68b08829b17bc3be86a9029a1414591414d83fe409cac990e281a301cc62180d1186102fe56685d9017d048687796ff27c6095a05ec01d00e602f408e95010242050466b85a518d905062ed85cb0c49048661e8c3f0422305208ec01d025e01cca808aab15ae169455a40d18b96050458a40bf95c2371c55140bd803a04bca678acd198633042ea88051959007600e8b89017a007405f812f00e617bcb55811d0db2196483b80d10b222b0c2ed85f311062144432812118f5034600e811d025e034456140bd803a02fc03985ef023a053429880bc829b04bc00e8ac30bb604742e580730bde0bc42f8888310a22194090cc95183e11cc39a86d90a9a16b427a84f3056a1e048e4936b21dd047600e80bf1909038639a83b30d221ac4a7640d1993232540db8c8f0b96137c2b28567110102f636a878706721b6432c921a80eb10340ff80d0803b01d400e80bf173a02f42e5842103c6176c039817b123d02f60398b70817717241504075825e2a4c00ec37b033a01cc00e80750b960d0203ac5cb0842078c2ed840b00ea2c5405d88af118a13ec07282f7072a0e8c3da9669182902ee09b816305b60e8c60a407588160c04462401d86f604bc03980bb1556102c1d7801d15ae1b6439a9053079601d455a40bb87320dec0ce8559017e04bc03985ef02be2b5c36c8735056e0384298809d04962b5c39a817f05e211cc05e80bb29c20d3c7698ff5023a048402c814d010902f604e89170b9602f2070c12f00e62a1407083af025e01cc39a86d9045a1dac34882f10b22) (q (ReplayFast.packedGroup 6 0x73e06188091446108c3d08b5f039e06f45f941cf87420eb45e28493176d07160e2880917f1071629c80e310121bec2ee86f5038a173426f86df2cb6233c4058e150c0e38ea0e2c5eb039e07140ec41cf90120fc421c81cf0dbe0fdc0fdd5bf177d073e1f880c32b7e0a5a0e2c13703731d140af855f24f9030e19f81b91012072415680c3046a2faa061c6df1012449c5df80c32c8e234494b89fb0a5e2f6a0dcc213224e20240dc8bc1002a2eeca60805316ad06e640486fb0dea06e40e2823517e5071640486fb0dea06e400a8bcf0852449c3a6827911a21e54297822f17b906e621481b9038a18b4aed41b989be178c36f8429018617340bf81c92cb653042d088d301ca1e5c989851b00c6073c31981b91b1607a43de80ec839f084c404805316bd071636f8429101207140e78bd2838b13e42978bca818720245f88809038a449c5e1842901862fec98981eb8a5203942d08be8838b14bc4048bde82cf14cc5c341438bbe1194a5440c38e8a030a08ac42105b65992088c6df21bd037602b805d1f2901063d88acc802b037400a84350bda07640b3962927b251e4aec81fb082600b4035838d03ee4a7c02081bf038a013c2d9871f0a620f6c2cf8581051d0376b4581fb0ef901060218041279d00562098111002a07142d8925101b90446088811527d5044608880c901a6049406ec0dd2d1504560818111886a104c0df83ff038900561c481530826522c21a80d303ee03640648143002a0c8415386290c421d3c1c940dd83f61df41ba8435082614c438f871d0b3a045402f811127d6076408180dc822b133c0fd841329160f040ed8ab30206041423d86d9018e45648f68ee504e20e0a088c111288e4f3c2d8810327ad04463a981fb06a6133c3be8717039210fcada93b700f214c40f5859d0faa3b9c88d915b23f61bdc32b4015886a104c08893d703b2045400a84050b6e511a088c435082616c42de8111288d13b622880eb08d5139600980fa87d3133414b83f3075e05f41f444e18f0203f2266c3bb01c50d1e1b78383060a0d1a1a0c32d044610ca0b7d6f505e205bc1a044c781220274122419181ca064200ec01d17e912fe00e85aa8973007433b4297803a0a5a1a9c01d06a5124600e852289130074534447b803a2b62238c01d2d1111be00e8a0683df00740f7446b803a27d2230c01d1425116e00e8b6088a30074512444f803a3022226c01d19c5110600e8cc4886700746264431803a31ba215c01d1921109600e8bfc880f007466d4403803a337a0f5c01d03d507a600e81e883db00740f643f5803a2afa1f9c01d149d0fb600e8c9c87d7007464143e9803a28da1f1c01d18390efe00e8c40876b007453743b3803a2a3a1d5c01d17350e6600e8b84871f00745d1438b803a2c4a1c3c01d16090e0e00e8af486f70074540436f803a2cba1b3c01d16a50d7e00e8b4a869f00745a04347803a2d421a0c01d16710cf600e8cd2867700745a24337803a2fb2196c01d17a90c9e00e8cd8864700745304319803a2b7a186c01d196d0b8e355928684675a9492740c38dbe1234061408b801a0064690402981b259ec014841905c500a606c967b086e08cc107808b00520c8c31c420f8d96083a171c29d2d0e49b2071c01d193a0c3463d82e3192a0c6429485330c0e321436a80e3096e133218cc01d0f423272061c5dd0ef2234446992970f2e030c2b142e3803a323c18c8c99193a14a41718c84863300745c88c9c861b00742978c9c85cb11cc8da42e3992a007427585df193a0cb456185eb10120b8c5ec8297085a1b9c1fb8c4f0872076409b87451d46497a171c01d193a32548938c4f10122f6421287490ab2177c3a982e311a24a5c647845b13f6386c2c98c7a85c7007464e880917b2449c62796470dce323a014c76d0ede00a2170c3f128e10b7e48782b105663c5a15bc5cf2bb9095e12b82f0855b2f9c4048aca84f3582494088c71781093e04f86a8845f0e8c25c41e5884631840398bf2838f1cac398887b231e47ba0ded28111ae20cc123416b8d8234e2066c5d1019a009415b81c4828300745d5413f803a156c60e83b3165d04ee5a68735162904be0938157035d048600e967281fb0074b4940fb81ee03ea071cc9f17121b04642408d845e59aa039c2ff05c5017e00e8c688043322c00ec0210ba2017c2fc80db0bb201cc00e808d03ca10fc0718a6d142a00b42f68a65145211c43094073803a017c04681e5087e01cc07140bb8e5e04ea046c13f0119028e1f881d8811b0ab42ec805f0bde1e0c64f801d004256fc0be816b14a217e42038c1f1712323c36f808d189e232c18b8c99005a2f6437a8e3b07e50236010805f003a05ac6478765023617e45c4817d183e56fc1fa840714a21764b6685f10f9a22044418bd92466203c07e83bf049e2ccc1f480ba80bf017c04682ad024204bc0a080a326ea071a0a0c5c918790486454805f855a017a051c2df0119017e02f808d0a56048202fc08d025e017c051817f0bde1e1401681bc81770ec4a8340a395865b3413c408d803a023451c82ad003a17643c4835f14a1017e0a080bb0282028c02f831917b2144419d414181460074514413b97ae1b7c5e740a3814602ec051805f063204ec02f80a30bb20c642f981412d9904ee440888d246620cc7e58643191d02eea6781208147) (ReplayFast.packedGroup 6 0x10742f292d502821d1c0cb94a880cf01d40b683b500ce0524201417d85c20ba20a4c3ed024210c411a83190bce06dc1df831707da102420e8747295253dc46788d111ae203c40d883306da1124167844f0cba050423d82aa80cf10c403a83ed02da0ed41df844d02920c6419f840708f611042e6806682931d240a48839103a14c443981d080eb10c40b683b5035a0efc03a817d08050746116830c82fb0e743f3822080eb05b41da807511a210c43a395d92ba60c6203ac16d076a10c40d683bf089a05f40a081d107a60d9c408847b00e90746aec8319036e11340d683bf02fa050420685e729ee0a649bf844e835b0f3c5c79637089e0c6419e88e7035a100a0bec429067a14ac22084df002a08c418c84bb089d05b6226831502da10c40be83bf1196100a0bec17f02fa101c2208531061a165cb6482e482db10c417583ed0742074418c817f089a01ac1ec85310db20afa07cc5ed01f205b218ac2eb0f0108b6116833c85d70744110c01506310746110834b036e10c4213813d062a0efc18b839b08be223c94f844f07f6179c1a8836b1032207435d87d30282074406c82eb0dba0394141810886a3179c2278431027a109c3a3883b103a206c3e988d103a20b743bc431599d60d9c2078431027a2824227874706ee20743e983148697038c0ef93ff08610886226842f0862179c09e83a90e8e574c46888d510361f4c1b881d10442039418a87a9089d0c56393833c852b11c4394428b88ce127a0dcc2890d51055614a94530515047e30d975681c31e3c1a583c703720efc1b380e1089a533c209815515661b542388315028103860dc834b07920ed41e383670f1e0efc0aa8141080e047c0708531061906e61a583c70f1e20240dc835306a2310c57094cf0826055455989e5085e331c5d6811b0db2337407081ff0e6a173465c90d70aa21634670435386a22d520dcc52f06960f1c1e483950f1e0d4c0dc86fb0d521b641ba8b15184e020ca67815513ca1b541988549281a3baa1bac1b906ea1cd48f6860724210dd65a6841302aa2acc9458ba686a706e440489f9147210bc532928111a21e542968a6683731a34a844173837258e41268172869710dc94642df85be3c9215fc47b057d0d1e5aa8af9168509a61a38269215e09bc86e426984d209848af4347a272464c13290ba864f0fb41db844d060e0cf41a38319064e0f84a36882c868f00b4226432783be0c86016831885f3328c3608b9285c73ce48e684f123450b6e211842d06590afe2cf918c84d7167c0e9c78108f652da0dcc1d321f500b600a83ed0df61e1c0168479089d00b60168773067a100c09b81b9080d097e0a094c10881094e15f8b4684a3094c72a8f7d04a23dca129c25f1c9a094c725425f84d6097a15fc34b15050a9e06881df017509e68c58189200109b61dd8652848f503c017858a84870e7c39f8a2c830b1aa42489082830306041218e8103063f320afc2391961032e1c6943e805f00bca7240b9853e032c05c84e70d5d019e211938b11a24a5c0af85df0a721d142b180670f2a233c432855129ea15343b183a30772061433284a70bf908e62268239022a1e840a18c43039e091c56a8ba5224e2024638821117fd091e08a81431386310a11cc115089a178453888611886249c66e414390c205f414b4115828604545704143887e1dfc0a1817f0ab209e41514143864e1d140a194a5026e31c421c88bf089907961a3830706060e620ecc3ed05fe113a098c6fb0a69000637d8001067e14d2000c1d90b1e449c09881c505fe202400086e104720794b0488d3116a1c2211cd65b116217da0ecc6fb0262071417f86e110121bd48ab415d96223ad20a8ceb5229612ac8a94131802a1bec09885290426449c00a81c5101201cc37d872f0dea000495c87530a1e48348f086a925c202748e284a91df104c62c7813080e70544039830d038a107c1234073861a054403988090df6059411c830d08724d84072838928f2449c0e282ff002a057465285df2c1258fc15f88d707ca2e344198443117a0194610415d861a10e49b080e5038a178c28487a1172505460ae830d08724d84072801518ea0714216928111a61ffc0a8826c82bb0c340e2842d048d01ce0ae82a7061a17ac0eb80e503b210e420d81c500e61684b2d85e311ae58fc41983e508920ab41d18c50855b14a4186407380e6314a0aec30d0bd6075c07281d9083600540ae42a7861a17ac0eb80e503b2106c00a81c505fe057663a85a10a5231ca098d4791012084c989815d02620df407a86c90a7e009430a81e30366013c1eb86e5295e0b8c2c342718d52461a123c015048e31ea136c7a116f9091e0e2807318b5014e10985eb0b9e09b4096838d0c2500068938015038a1a343478001164a2c6420f80728003000410980528003071400a868d048e027437d880904721a3c0bf86f50392411475d80010f3e1f5c0f4424785fe0be45be422f8e0645aa0f5d6bb0d3d071600a80c3818620240e2827114422f445fd8423045e2f0c21c936103d62fc2117c4230742231c46b8833048e08ba13cc52f0b3509c60e2880917a2030c0e2827110122882138c80928f22f0c40483a108462fc40de822f8f422d720e2c0c3038a073e2948296838b038c0e281cf28f220243d0806b045e0e841d68bae845f108c5fc81bd16c9))))) (q (q (q (ReplayFast.packedGroup 6 0x4f618c813d08610e8e8a4915106d63afa1d0c0150f8605da1cfc2970a5211321cdceb507270dac8a14391a2a60e2e8a1836122950df61f893ca84870c0c0ff8088835b090c0d68b1707362c320d6c73f035905f647e829d02f90d06354822285eb3e347c883611f2d0a567c6837106d63e5c9608f90846749dc11996ee84eb3d0479983611e71071eb5281c681ef02cc07b4223844639f474183611cfd05660ac8c868447088c82e836b20d1088e1b6837120b107065948ae905460a320acc15f18f900262bc857d0cf24adc00b800901ef13fc2744089a156056485681c109ae12f42648e8b2152429c332805d0c7600cc111808902fe164c3e2879d271e4a6c44d838b072613ac37d80f701be0a52044c159215a070426b8e8b0992429c25e90a900ba088c019866501121e6c98090b506fa181cb3f422383820564856852f0a621a3c22641c185ea429c13a85070a06088c0ac90ad068242a41b68e8b034e07021a0c27505ea429c28184fd0e4a51641a086f129b90d0617a90a704ea140c28381c085eb088c0ac90ad06e20d8474590a903560d0213ac22304ea3a2c0d58159215a0bd4853836121520d061c8946085eb088c13a8e8b035642940ac90ad27321d84858427582b242b41b683712152429cab390b102b242b43ad827484470bd42cf415985ea056474584db0682088c04e86a88683056474584db0b3d05660ac90a909aa0dac85385152756510c97042f58c0e42d213ad379216505660ac82238e3e42d20acc67927063f4c26186a9106a429c12593792736127c85990971d1600cc96d901681ef1e1c85a4027875603dc14b8027044503de1d580f716b6056411140f7875603dc111c533198d03de07b817f04e903de1d183af07722dd45b580f715d9056611180270756235c419815902862daa013c02705ea20b4919822285eb0eec35695c6804f10fc0618a8d03be2d6c1dd93ff16ea088c46a88d70fa620ccac2965709a25484072813715da10ec01342758756050c1118b6b11a21e541d5852f172e0b942964223acb62e52102c96b0fee413a0f3c2e1254d069697f8ae2833f41c4833836120b5065e1728b30830b16d40cb417b812a0694102411987f60fc408c4095812a0f241e281ab03a502560d58367013e025406f83cf27c61b6423d835123da079c86b9119049a456204ac291012a054c18c809f06ce0d4404a83d7030a067c0d5817b0f56079c09182ed0e261c320bdc49102f506160808cb282f71aa43c38f9f030a072c8034095813e0d9c1ca80812bd6088c2198399065a0d0417a835104ea1fcc3fd817b012a039436d839d8f021ad2111c3670102113c218834b0446582c3c386fb00cd0226252808887271294349438b894a4c0a1bec4a5092901ce258807286ef12cc0394375895e01ca1b8c4ad00e50dbe23a807286db12ac039436b895201ca1b0c4a700e50d4e247807286a31a4403942eb85d641d20b3c167073106f621181bc8117106404541eba9c207aa0a7c417029d049e0bf846c80a7049c02941dba842076a156c4d90559030e061802c838b0714016434d875a0e845854243873e090c500415d8b9e4cb4021925482a301cc0ae92e102a10d2e25c845b05f60e0a193c3b5064e0d9a183c3192b7e077c14b423d8f9208f454b42ff860e0c1417f8ae2867f310c4d88b86862b3b5c0c9917e861b0d6c3a9801502fe05dc09e94ef299e173c8b3835b0ea600540bf817713ca1dec36a813d0e8e0ea41b095d3000e3fbc468833110360f341a28feb06e20d1c1268fd88083010457042f9888e459204cc099012600920bcccc705fa2f320bac06d02f24f540ba421b84360bb2179d6b305e5044e08981170369035602780d50c190bce03986a109365bd20dac1af03690456601811517ad0bc61a684e9016e0422175d001030e3b8a172c68d00e503fe00f801901fd035606a92cd0e150b5e18382ff15fe168458042cf89b606e215fc2870d510ab614482f2855701cc3519064854712340394299a9fe41f2146c6ef04da3c641588f3a84db0abc15990c8845b08b41de83b9074e28ea116c26d2d6d084603982d7259209da041c08300e5054e0a98809005a019a0dbd6f500e5057e2398073855a057c0db830d00e614cc63c41b780e611541864073861a06dc00a82f100e6084437d87a10daa08b20dbc07304221bec3d086d5036e08b63039072836f1bec0af81b705e108463d082f883a3412c381908280e701cc17887a10df61b5417c908a82bf0844211815f051a5c5441692330cc608b49c5830d087e294c0e88ca4851b0c3411681430f4208440af8b69081249c45c6422d861a1e8493282110846057c1dd844b105a48cc9408caa84231e2c186415f85e2057c62d9479087e0c34893859b14aa0a8a0afc30d02be0bc440487a117ca08445c9415f85e201cc613806b0a66057a110d20123e21d6c90141d18b9e14cc3bf922c836f01cc63c41b583020a5a0d6c3a51819065e2dd860882df05bc1db83b107c505be1b783ad0715023621b808c8293038427285310b2a074a06fc91d082217e400a80df0522197406c9711037e0424093814907a606a447d94fd051a01dc3be85310e3e120c0b7414981b22474301947282334ca4170407591c6310a033c075086205b41da844d00ce06d41b3833d0292046418c414987da) (ReplayFast.packedGroup 6 0x395c72c86e90fb61f8c37b883d256e047c02a847701e23924213820880d308e401e94af001209fc327864d0c921a7412580691ede3e3c7bc8f6100b6106c0c394c31ea501a611c803d001209fc327864d0c921a6c30c806920be406c81682b128124ccc8304069847201a401e800904fe193c32686490d361a7421490c3220a00c4245868b06ea46b44258607270622cc2268ff306221c12214c23900ae01a401e800904fe193c326869b0d3a185c12584290062106c060817f030e1f6c37b842b280a12842ba91b3220619c4a27442b9fb63fc4a2787b30ce215cc7fb4429a182181c9c1844d1faa00b40c381cb0f0e0f4c235441b806254f40604239807a52bc004827f0512193c32686490d3618641258e8f1d423b3c72782b100c21a549998ed080d30a243268ed500d200f4004827f0c9e193434d869d221243141589409238e109c9ad40698c9a19248e1403d8472193401e82891d961a7434d86490c9e002403491a5049642fc01880c10fb61bdc32b92f5234d0f3e0c1830884730774326803d051208e41e786071d990f3e00486490c9a0a2401e82391d9e1a7434d844d0dfe4bd47684239807a19343248239235a1a6cad881dc84731a740ee869b0c9219343278009007a01a412583cf0c0e430401882b12812030411c91ae879f1a6c3be81dd807a0a243268ed523521924326803d03ba470a11cc7db0dee106a0eec03d0c9e1934862869d0d3619243268009007a01a4125803101821f6c37b829b0cae0b349ad91c680d309fc882910904fe440c303844d0dfe4bd4883403d801209fc324869b0d3a00f41b5806903ba443411c92f5221d08e637f844d0c0e44420eec0690d3a00f41b580090c9e0f3c21482390c0e433c0ee91e288531a7434d92f4879f00f4034869d06d6192434d83cf23be1e1c1e98332879f192434e8069051219341e74239807a016c0348033049608e43ce833302fe021211cc69b089a01a401e869d06d6002432786490c96092c963823923b64324199864503523efa11cc6e90dfe432a034c69d007a0dac004827f0512193c324869b049608e488590c70dd21f6c37b865725ea473a01ec28900d23b5c1448069007a06a419986071db90cce34e859e80d300f413f82890d3a0ccc0348ea50352167c20fc28904fe181c75643338fb600f400482890c9e192434d869d0c3218d41258333007e56ac3748207294e151c77083291c8e06a42a495ff009203dc2cd859f0b9e00942fd960286670a2474a8e9306664bd474b43338dfe11343038e9a80d3092c0048069007a1bdc14d80f1059a0826144869b0d3a4d6c77181a90b3e181c77d403d801209fc144864f0c92192c34d869d04960ccc01e8209083e3b6c7558ef101824cbc3ed86f7053603c4166935b1ded0cce7308e5f1cba3994034803f01821f6c37b829b01e20b349ad8e66841310a42a580090512193c3248e911db20ccc158811f041110a62a5803d001209fc144864f0d3618d4125811f08fe20dc41f86f70f2619147448069053603c4166935b1d2d106e14d8183859a4d6a0bbc56f093500ee2a58183007500260bb864f0d3a193430c869b0c9619248ae82890736530c7f380891d6a00c4b8394af04fe43cc02d8dcd2286092c3be841b207e50fc56b818725b61a5c042915b0f3a002496380c72b55103ea67878682ef1a6cad8869b0d3a103c213935b02ee007600e916a884f52bc13f92f505d9103e144864d0d3a103c210c6070745103e144864d0d361a743be83a287370e6c8a5431d839601020bbc69d011e186430b9707256e005c294817683e34ccc176417789d25cc208fc11f0d3a057c27586490d36186430b8177295e07c429a92b72986005c00c800d019613a456b831d0842181c2074421811e17a4b989502863b17a49bc85792a0a0c36302837e83e31a74275842102be1b040f84177884213ac0bb86c10d3a057c0f8c1f10f422e9a0f8c69b0d3a14d20bbc2890c9a192434d869d084e14d208fc42104fe193c32686490c961a6c34e86170c3618d412581770efe1d3c21486c10d7a047c044916f22e243ec0f895ab0e4619c4262411f861a1a6c3bf869d0dfe047c3a2831c823f1a2c97a811e861b1a6c186442985125c1c1f1442784720f3e30383e2847308e4770430d89d611c406c845682ef13ac34d869d0a6a0f4c2108015078e05dc27582970d3a057c144869b2e0e1e8456b859b03020f3c18686d288431a6c34e815f19b9107e866836b1d31106e7c28fe7039640fa207cfff1f32072c839433f85620cfa013c02716fd090eb77922e82d7173c8b3840f0a520c745d482430f1e1d4c37d86d502d5090e207831d0a521bec2e791670daa30fc1218b4f1b921d4c0b5ccc302d631b2121c24b0e32090a18ec0e30a520c7420785cf22ce2ea4a608cce863b32ec20785cf22ce2e640de831d0776050c616440f8a663382206ccbd0d822e82202c36b23ad0ffe802818720f90fde2e7847c823f483c911811f250d07b60e593f30faa07b21e7c78d036e3e8c1e7439787c20e5c19843e59d0e41941b5906e87c73bd48ef836b23850f8663886d318bd0f6e77091ad06e247a21e7c78d07833b841ded1ad04730dac8e640bb84721bd405d8c8d054647821dbcfc5031e46221d8c4171de61e34b5843a98b3e1f1a1d3c42b02be0faa1d2c361229d)) (q (ReplayFast.packedGroup 6 0xc401f91890c0e466a01fc69b0c920014140877f007e44a48b482cd05a64d6c90b403f8d3a1924326864f000a0a0430b849f049644a48e191df21d200fc14d40558c0e031c8aa91ad21a647347cc9739222900c604e94fb0f0e0fa48cd40058006193c32686490d361a74034939b000a00c41f183c100ae1e1c2cf823308f500c600286490c9e1a7434d85352e3201a49cd80030c9a192c12580550062017420791c8806311348be8ec1216e44cc3c3803101821bfc158843f0fbe45ec40383ce80bb1a6c001864f0c9a192c34e814100ba0cbc15883bf0746090c3c3405d8efa431202ac0050c92193c34e869b0a6a5c64034939b0c9a01541cd805d01b63a4a02ec2b102810156125869d0c96193432780030d360014034844d2b62021a002c69d00d24e6c001864f0c9a192c34d824b000a181c02a807300ba021e9cd83a300b61bfc04380ab06d6478c173935a810f3b2474d8e871df6111c15886e926b655743ef405d874612d48be90c51daa064c20d805d235101ce3038649273619341f140578c92192c02b4055800a181c034869d0c924e6c326805507c5015e8ed80a706d63bc202ac69b0a52331c002860700d2000c22f869d0c9619249cd864f0c9a092c1d1805b00aa13c402b8ec91d363a1c223832f067d015e055836b02063cfa02ac529198e181c22f84b500ea26c466e815f175a0ac419c8447216d001634e80692736015c34e864d00e6192c00480030c9e192431a824b0a52040c22b8055018e00147668e931dc2391419784f116d6090c0134005818e021c1de819301e20dac8638f3905c6106c002892481e3468c860805d0835015e34e864d00d24e6c03980030c9e192434d824b0a524e6c02a80571d6a3b5c7298ecd1d263b8422382b10dd21f6c3ef88a7100e56ec18481831dc5015e9cd8055010e0ef40c98297036601e414a8057083603c208fceb51dc21bfc77140f1a182036e1b590c680b7016c77e40ab80660dac7ca9185219e41bc05587dd0cd9021e1c9914a810b442c1b58ea480e73a0425a836b20cd01a6001869b0d3a185c342405ba3920dac8f3403f807e311202acec522ea0dac8bf403d86d6474a004d1b123a20dac772400380aa002400182d100b5000e01e869d2986185c95b864900060154034827f0512193c325863504963aa488a8fe1224a427c019803b1f6e06a42a48329040e1f8c9c78087030e40ca02dc24b0d3a192c324864f051200f403480032986047c31a805b006601cc8fa900926f2001c96d908680e701a412586350d3a192c324864f051200f400194c3023e002402a805b006601cc23f8837107e1bdc3d2944f010e19c400393791ffe061c83940738d3a192401e806900065c1ca618617256e18642a580731ada3ffc7d681a90a92167c1a1973101ee0caa039c0690a96092c31a869d0c9619243278289007a000ca61811f0d36015430b92b700b600cc042807321a63ed49bc84270352152400383c306860da40fd40858fb61f8c37b938f0036021c003818726f241ca039c0330c6a0dca02dce951ce23bc4770803f26f2001c00d87e925364b1c1b9847e800701a4004824b00e61ba43ef87d70fb61bdc158805b010a036c302869d00aa000c047803d04fe0a2430c86352e0e530c08f814701e23f7c782944f01ee19c49e0900281e3092c0e580f1039e061c7528e45003603dc9e08ee681e305fc0f4407380b6036c0048055000601a401e94af04fe0a24327864b0d3a185c30d824b1d26435c84d8033256e530c00c800d1fae50fc0e592db030e4364039940b079649fc86a407380e6050c09a407383023ecc2a589f280b7002402a800300d200f4a57827f0d361a74125938300e600cc02b80f1083605fc199861702ee075c0c386190c0e07c47f2805b26b64032078c06900e600cc01e93830012000ca57827f0c9e1a6c30c824b01b6181c0f8943f2146016c9ad90ea81b700f4a57828902121a6c34e80db0a6901ce01e938300aa000c144864f0d3601cc74d8e690c0e072c190844c80e71a2c01e848b0d3a01cc42688c1270600240348289072a092c37487db0dee03c4303841f1ce6006c3b440f180d20024158864f0c92047c22097190281000e02a8069007a002413f82890c9e092c07882091cea39dc374924b00050826078864f0d360824ad8902684130154004805700d203c412586e908361f6c0bf86f700aa00f4004827f0496000c81c86070665000e30b861b289e0894338835b0eaa000a078c03d001209fc327869b0c3203c480e902f05625024999907481e30a247404085810a0a2477440858c9e436c004827f223a00f434d86190562502499991fc80ab00f4a5780851ec600f4042820900aa52bc004827f0c9e3d6c7ae82b1281203c2104d4af0c923d92042c06900aa00cc01e94af04fe192434e824b010a3dfc7cc93831eae4b6c9bc8006810b01a402a8033007a52bc004827f0c9e092c1048f6b1ef61ba49c187e31ea24e3c02c81870109016e02d822a8413015402d806900661a7401e94af0012193c34d824b2e0e530c104856f084e03c40eb822b85a61bfca0596d103be2a82104cf711eaa061c20d40f1807a1a74a61805500d252bc004864f0d364de4213935b1eea3d647d382b104550156034803d295e002413f82890c9e1924325869b0d3a185c1258e4d1c96) (q (ReplayFast.packedGroup 6 0x51e40b582150186331c66a84df054621c41468ba48187054c06182ff05fa0702066c29701570f5409380aa818301742e780c1018f04049b1943f0332070a060c05d01a6005405783d5005e01142e782a1052e049c29980ab8daa1dfc85e919b1d92098c1a340a1802a049a043cec122e60db48bb406995da057c57840619d623acc1b08eb6805f01742e780610656070c0178101033250fa017c05d0b9e01840e1832b0192034c10083fd07f6005423183d502a6011415081030a6650fc017822d02a61bd48788f832276241416e81c51e9901860a9805d0b9e0114150801526c601a41ea94fd0a5201840d68105020614cc48286d505be2ba2034d36301ea0fc445f947904ce0594069815d265a4b4c29785290a8a10840a840618b9e0a841ea94fd0a520a5c08285330daa018448283472271018636a8193072e3ae202ec04500ae017420b815306960054270405d808a015c0a9805d0282102c0358367089e258c201405d86962acc0448367028207fc1df4057802a038a022c7a1002317e420c92b322ce00b406c84010b620a5c1aa85492bfe05b4016844d087251e412e801100860144323871b0a62165c0ea81b6801701143544007800e136400586750e2a011600186a08017001c38a956e800f002c03680070142135c298852f008a1a0403040458016001c26b91e9020a3e6404f852f0a62135c050806d020e4554226802d00d244541688259070e038495693ce800f002c260810500aa029c02b8045000e3e741b08f92800f130402e80ab034201b408380070fea021c7a391d516764372043c361278a3cec67b90c880bb0e948af4007820a068404384c1015601b408382d100ba3d1c8ea9193007202a43398255088e063c46684590a4e3f240e4810b21ba1f949ae92070aee1d74003405d820a13041b091830946477c303805d026102ae88f836122190176295805d0de9021e14b852b0a520e7c191802d09da01761be95be808b01540d080a700da041c08291471f1e3cd488291b705a24f143f492c729ae430c02287f522f2111c25186fb2386181c29a805d08a24f341f9405d831e3eec08780cc80af002c26080550342029c08381050d02089c02e826900ae021c8a38f8f1e6a430c8bc863d29ae0abc22387df028e201c27583130df654cc8e14087844e1a0402e82690982041c1b0914f1e764324136918329ae111c3ef880705ca0c4a02bc0570c0e482a02ec27d29cd002e2608107020a002c03786810492021c02a80a7018202ac7ce9005018e05fc02e809d02f6131c303960f0c4e0b341ad81ec818f04147ce81071e8e457c113805721ba073c30781891f92052c8c940ab86c202aa060c06f020a092408391471f1e3cd47f981cb0182089c86182c50c1e0abc7dd89e7029606248bc40c1a28e05fc04e817b098e583c060917881573e4c8a78ff9039602ac0bf809d02f6131cb07918301830b341ad844703d902ae79d914f044e0b14864826d04ca279c539818904fa460a053d05f20fa0d8483540878d0201bc05084d70a6214bc030d60f048a038403491548017041c08280a70016028404f84d70a6214bc2928297239a3e648f4866500c2410c8198f111f9e096416880390152233409c845880c311340168fff0396455488a825906f5002e053805500c2002c05583611f26453c8358f3b221a3fe40548667010d02ae0d3915f20fa3d1c7ce91d529fe447c0548673119a0954125824d23264fe486e8345011619ba030c06106c2018c7ce40619f260184886400b814e02ac8af8f471f3a447c8028fc9007202a416881f3021a002c3dd907d29fe03b2055c3611f26453c79d8fbf221a3fe49e28039015207cc0868520814f451c7c78f3520be46947f99105236e02a43398087839609644664073893e185c08392ab01cd01a603482b9097d01a60f2844c80bb041c148809d012a017465993e280bb3d1c8af90dd058a09a4157838280af43748af907d00ba041408380571f3a3d1c162802d02a60abc226845b05a20b5488f92050e2e4c8422f862702cd0176034805d089901a6775907d0a560a5c1ff818d23d212747e491d50f1a0dac8db405da9f2482a02bd0dd22be41f408281071e8e0b1415784610766077c14c839900da4f3c209908929164ab202ad1ad23d20d848e6403fa38e00c68f1836b1df5001637f91fc800700c4002864f0c9a192434d863504960414083803f000602243be8607018e3e14794914309e2051a001c03f000a041c34d800306ca1df2001c03f000a041c22b869d0006193c32686490d361e1c2948607018e009c3038055092e45d422380e280ab057c5d3403f800a027408280310c2e1a7424f82810006193c326845f007e0fa489f917d00ba461201fc0050006117c0838457020a00c430b869d093e0a04327864d0c92192c31a824b0a5200fc02a805700d202247968f8909e20ad40a3406980ba01a48518f1f1eee19cc27882b300725c92034c32f0562080c0138ba10fb613c41a986f71e46513c781405da20242f41c28f8a80af0a3401384f11e7d015622f9149096a09cc071403f9252009c8e484f11e423c0479e8f2b070a3c72018c00500061924325869b006200fc8fa8607243500fe34e869b0c92000c0028617093e00c401f82810006193c3268649020a041c02a845e807f1a6c3248003000a) (ReplayFast.packedGroup 6 0x5240b180110e2a02341b38013074e0ee401483010756057c1c74029a27e0f1407e40138a6214ac97080090a6645240a0830107d9004600d853300220e041b3401181c214cc3c0801b001214ac298824b00260414145823f00ba004407d813e80370384299852b0a62006c3c0859f07d20ea48f881d307860c6c1d891b506a2028200dc52b01c2002429985310e3e4b842cf83e9075246d40e9915d074e0f0c05180a106020eaa009c781003500468ca917d06c24612004c04d053a00bc014853100224e6c004852b0a66106415c80e90cba004c01882c30e3611bc1138223010e095c1d3404d80220024298804d020e01bc20c829127ee06fa026c00900220134a9493ba809b14cc2988009002200bc9cd80d90832459c0df81090b6616c42db80d52c2a55fc05a88fb0caa091c03c402f801200ba014c011001214cc014806b009900a601484110a66037c004853101b208c40df808101164fdc08440298822004400480290e3a34fa026c153048100a63c78caf29fa57ac9dd4021a2a20d848a440118022041c01480090a6614ac29884191a2200bc14891670086422405281eb0b6616c4038808b0042167c3c091b522ba025405082fb074d0086055878f0b061d4c02f84892005004601480090a5614c4299804d00220a5c04180d9005e008405593cf0212020475a96d30e363472010c0290a66113c02685310a56004414b80830a66008474e82fb03d60e9c75040218a6614c4295804d00220a5c004802f0042106404181eb1cf23ac418383a680430bec010805b07e9020620c80d90e16030a02dc5e505f60fac26f80eb01060964169851f10b6212c1d38376802314cc06f878100210136295853300120d3c19d84df00520e1c21686e7103e03ac017837a80530024299804d00520d9a026c105020e05f2014c029001243d4018c0d9083203a40ca835d037d00a638d871525120bb408182e080470a7430f82e8803708449cd82ca8023197429980110a66037c16d852b0882002400d833b06f616241c3401b8a66037c004852b0a62113c00d939b02e60b2c327972c803714c4108871b0e2a006c96485150589006e1d1803f05f6008a004c0090e2e1c4400d841108ba0364170401b8a6614c4004871100360364b02826a8037002438a87170a6614ac298809d0036067414792c901b2042436c847b0692016a00dc5312736027400487170035008e01086e70659002600485330f02008c29880d90036027408280930b3e033c0a781d2803714ac29881eb0a66006c2cf92d50db211ec02d401b8a6246d40db801b1dd1002601185330a5614c401483cd0822037c06c8015046206fc055820f089e121406a81350db211ec07f800902965a9a014c45f0e3a48ea011c5330a624e6c011803100520a4ca5782ed0d6a113a014c0310a624e6c01495ed04161c6c0264029810200c40118531273614cc29580af00d600a41e5844f018219e411b8721073a083415e946f018703fc69040c18a624e6c1ac839c815f020429983d90cba113c29985310062008c9cd82cd073a52bc1ac85450e420a3c3118235087a03fc15d40818062008c20883c728ba104429980df0a6203648b381bf015608540848379023900c601185310a660414083803108220b0422f403185164e6c1ce844e804714cc38e8023020e0b14170828324f61e02011c53127361c7caf6828f041a0514298939b00464eec29980df082214c408180770a8a00c438e945d01fe153a018c411058e07e414f81f501fd006e154824b0a620dac1b8801b0a6614ac38f8031295e4e6c17686b5012900c638f871b0552092c298836b06e2006c04086fb006245448ef9527222209fc13d918526a60b1486784cd0206037420d401b8a621bec38b871523e245948eb849d26f24e6c1a49007242644847cf801b05a24ff2055c0df0b3d028e0af840681430d7c0af834e812b0cdc0af8424806f00dc76240798b2e121c0db406b887200bc0ed838901ea01ac23e82ef02ca08a2035c01528f201ac36c878108f61664900406b82b600bc04e83cb07cd01a60a08153089e00540ed83ed03220cf201ed1b5007a3ba202ec09d0129015e13c907480a746ec2028eec805f0174294802f00ba17ac2e78053265a070c06980c9024a028a017c05d005e105c00a832b056e124c095813307ee01ac3d0838d019605d403c853300ae02841ee80688143054c29986f500f20284b5386070d6902860a981c5160d01a6b1995f12962410202bc02f056e04cc095838d00d6032c0ba852f07ee01ec2cd8150808b10241f6402f808a00bc14b801507be028481d404582a6011406c80690102034c02b80af26e600bc00a83d5040a0a5c36c81270276414a02bc15300ad01a6022802f052e03640a9806900af0d2c02b406981b24dcc0698153002a173c05780c707aa39ec102834d035901160178297002a054c022801102de015c1a5857e808b00bc14b87a10bd6173c195932d0c260a841f880f50402010c028852f0a661b5445b80451cf240f40418068808b1e8499685cf0bd6184c07a832b07e208040218533054200bc14b8015008a51e40554045a65a173c2f5861301ea0cac1f88201008614cc2978051042a0d02017c015008a01742f585cf054200bc060832b265a184c1f880e501ea22fc1008137008614bc29986d5019a)))) (q (q (ReplayFast.packedGroup 6 0x9a027c1070146016c37f870129c2028c02d804f013601041e0404f8146002402d83e30da200f4009954100973bb41b591ba803f007c06480ea808f2b5c0ef8c92808b057c88182d3235d01060048086806301bc8a9402b9d0241c41b880da804f01040ef80e2804b0dac771401b814a02f2006c00d014a02bc0008161036601e401d8045093200649cd8009002a06ec03380d90062009c00d821b125a03cc29e828f2506009405f4027814a00ec022800d002a085ca3780168037029405780010032058403c803b008a06ec01880d900ce003424181b300ee03549cd8015051e00942c280b10035009622983d680374e6c1478031001202bc2c286b9004a006a011c0a5007600049cd8009002a008ca1492b700ce04bc14786d103ee037408480cd01820f6c07280e3025a0f841a3821b083a2904b5e82d71815008e052803b00020054004939b256e185c3688017043a0864025804f02120b840f180230e1500961ed828f0012032c1a3840d00d229044ce8110802f009400b8078804b000401d80470336501403d83d127364adc187828f0c2e02bc0ab857b2866009410f804b018100961068065004a042405b80f30441005e01d800103660f4400b86170d0e0a3c0278067043d005e01d92b7000206cc1e983d1072a046c01d8017001a01f414781fd00564b2400483db093602bc0458067043e0cc407183e10c32102418b84e9066a1714409880f0a6e217c41781cd00ea0c145d380270e6a020203accc700ea3374040c15f0b9a1552039c617090100ee00080dd005d00762238c771e61000604e817b013e02440518001003a0024082810725864ae49cd849f0d0601cc98986d110ee00ec2608009093e1b4420a403b858a094c5988b0715ee3bfc17b8820803b027c04e817b0186000424f84e3038d000604e809f02f6028c004823f003a000406580c301720e4404b831e803b45fc8ba836104e1000604f80a3047e0024040809d00760e442238001235609bc0cb40018102027c051823f00760e44223810704ea027408282f5001205fc070800101ea007459381ef156e09bc5c5401d82be13c459580552d0a0072070c0e1192503d604f803b014608fc1c88009063e021e03386d48107021c223808302be331c593817906060bb45bf92df058903860af8cc6812f025c36a40b9813a0414004817b01221bd499f80e12c860df204bc107012e0274082800902f6024493d84110b7204641fc80b90251007613093708027004c00e407380e60072079c30d003903c61fb801c81d7057400e40e982ea0072073c1850039037e0a1801c81bb12dc00e40db892e007206cd50500390356109801c81a75cc400e40d1ab0e0072067c32b003903361b2801c8197115400e40c7a87e0072061d38500390306996801c816b4d8c00e40af8bd20072055c5fb003902962c7801c814714a400e40a18c12007204dc60700390256302801c8127180400e408d8bfe0072045c5cf0039020e5958c9306060bf45c081e717a1020600e80810a5202740bd809f003a40fc29981070106551c26992c920e622dc4139071058a0c92043c6d10d49020e354819e81031f8400e8529013e0274048801d0a66041408384c12736127c34186d100e6240c45b82c5034901e60d881af013a05ea038c68b00c20db41b8914080df450c1b88eb480d71acc17840698d161052033c7a10039017e0e7801c80bb054c37a405b8a5e007201bd07d1e1e13c482e4031803a14bc047402f89ba06da016c02f0061007600e8037089e0024226802d0632016c22085010679016ea67801c80b319fc026d2b7008b01c40f0403b801202741274037911e00243be40339d02419c1b5905a803b00b418c80e3067a007401983b503be00dc033813d047500de071833d003a00b418c8033076a077c475844f06ae00241934033829a4b54a35825f00cd0076019801d005a0c64071803703be0ed41df8045067a108c94088d7106618741b383af2502235c41980e3037a11240a0809b03b10076016831901c600dc0ef83b5067a019c09086fb037a1e0c0a0865d03b2007201bc3bf008a0cf4071803700ce04849374037867a00b418c8037067a038c01d83b50cba0504331803280770efc022802d0632038c0bf83ad0cfa0fbc16c403791d6113a016c02d006700242264031806e39ba017c8f1209a062c7e6401d8dea007200ac015005e54043c0402f80620054302858f02c600bc08281690f8216fc29f80f30c2900c60b1858f002a06cc1e4856080371bd401882e506a2094c00d40318dea1eac11e80d122c1005600a85e90b1e541200ac16300120054001c6a90796000c01840158012113417280152422053423d403180520a94350402f879605ea014c6a900064a1a00dc1b7273609447a68f9a802b053436c40139dba05fc2999151002600548d483710066475c354800325ea05548f1827b2816444200ac529096d004e8a885290a663b740bf81a31ff6016400991a904b6531497091df219e09dc20d401383523f040d18ffb06e2475cab286a9219e092c0ee83d100761a84a1991e680231464830836120fd002629986fb00ce0024299852b01c2005419e8441089e168c18c40098a661bec004801100cd002629980090df60cf40a083ed089e019c03481710631004600d80e1001214cc29585310f02) (q (ReplayFast.packedGroup 6 0x7401082f9226d00a6006805b0012000c0518cc7004e005c04d8019005600c400381050356017c017803700520d8481e8f0b1ec200cc8169321044e0b3406b901a80674f1416882590fd6201caba403180120172017c00d004e016c00480170136006401580070196014a015d2f50029005e006802b005e054c00b800900b64bd2017c00d00121bd2015c0190019009e00680a300121b4495a40258012032c64f40198006016c02c400f801a028c004805b001e4a0c242400f80060302006c00d0006003c02880c0801f0034051805b09050036007800d0146000c02d80110032026c00a82ab0062003400780110032026c06580a30012016c0128067010e009c90591df06c2470a012c05b001a003c00880190136005408280ab0126000c3094019801a000c01781050032005e00480a3010e0092008c00300b60132007c0a30006016c3108017012602ac0478011042a02942b58611001e4952008c0170012028c368809b00b6000c039800d198e004400a8105005600c614b81a7018100ae04d80ab0126000c30980cb01460024663805b008e014c0af91c28023000c01b805b0446029c082802906c200447b0903d1e16418416a806301de56ea014cf0d09e24162008c36100223d82011c03720de0d848324017802e016c9cd800901461b4430b800d00461204012c05b014600ec02f80cb033e014c02a402380b6005c9cd800d0146185c0018481005e041400cc0b5019d005e00b8019020a5a9a00cc0a3000604240728009001a005c30b80cb198e016c2408031008a327c21186891991005e051800d0006016c00b817f0076085424c80df0045005e00480a30da2185c006805b00be0064082802502a61204065805b07b6014c00b40258012302a00cc2ed0012028c3688617001a331c001805b09022ffc0af8f8d235646b488191af1e66450c159937c801b002405180130da219ec065800300b6003408280250002017c17682bf03725a9c00c4025802619ec006810505da002405186d10196000c02d82cf01360afc354809d00be1ad400cc2c517ae2d8c1dd82de801b028c009805b0012032c0068073013619e401f80e30032054c718401980b600240518003019601cc04d86d10cf2331c1f283a307c6007406081a900a6017a007c0ab0126003c2748068801b004c05186790c2e016c00684810079003606585608007016c00180ab00de041c057800d2e0e023401e400d80060234055800c802f3a04838837120b5000e0018093012a01bc083800900b6005c01e86790015005e0498095001b01bc083805b1dd247c41b891b48007041c051800900b6000c07b806b0c521864310800d0136005c24e937901a21cdc00580190012017c08180c7020e028c0338025030e404c808875b200d009677a8e5b063a39ca00cc06f020e016c84180751d0d005e001800d013603dc310810700de016c00980158096475c8d483711db9004e0048076801b03dc310810700de002402d800d001600ba006c0e701ee188430c80a329a6041c03580b300de040c004805b015a4e6c24d807b05da39ac07c928707b600c40158013001a0a5a009c10700120bac37f80cb054d000e00a801300f201a42e0806f020e040c004805b001619e433a867b05da000c00b805f0032026c2b883a107c60e8c222803f0dfe045200cc1030012016c005867b0cea1aa4125867900de041c051839b0782006c37f8025198e0dbc01496a7062a00d414290c6802f01a400181030026002402d800b0cf619d433c862300f201bc083817f002e026c00c8033004b006c8d182ed1f1a5a9c012403380de041c02d801b01460024663839b02060bb40af836f005200cca0580848067394416a8bfe80530bb41b596a71ca6009628c8bf68037473c01291ae8033041c037805b0736013c8e791af06d6047a00bd3230141000e08180130012016c005867b0cea0bb433c861700521aa4034806f020e01fc00b801b000600643fe83a3007e013c1b1850b0175006608380a30031005e009800900b6002c33d81030cf2041c03f80690146005c00cc09b022607da00bc01700b6166c05040178012004c02d800b0cf6040c33c810700fe01a42e0960303ed0056009806f020e002402d800b0cf200cc04d83e4802701a42e0806f020e016c00a80130446516400b4013802a026c009805f00f201a42e0806f020e016c02480d30ae200641f14053814600240324049802a004c02d859a8033016c083806f0032040c06380a3001200b40658064805b1c0c029401980c201c40c38fe8802f126c95c86230032150200ac0090026017c03c806900de041c081805b07b60284018802f002a0c3ca1c8469018e0bac37f80cb054e00aa00ac05b00de041c017939b0146044c1ed800900be15ec0da8049026a019c01681b5068a0a3cb628346801b0b240068022802701e4034806f020e028c004805b00260284089807d0102150402d806f020e00bc051857b002a06cc00b82c907ad020602d806f020e00bc05181130b8202042bd81b503660b24229800d0615020608380a30226150203ec61b0a7a0bca009c06f020e016c04d807d0c460344009407d814a026c037810700b6150400c92b90027004c025c04b06c20db476a40798146010203bc05b001501d61b8906480df028c02d94e080d3016c1bf406580ce) (ReplayFast.packedGroup 4 0x148fc4011800e003e00187e1295e0422003c00d002201e40038013013600640074013800e01e400680190829001e03c805b0146002c240800d000e015401d819f00be1054018805300060332003c0790022016c051800b0902003404d8017001e001c0168eeb236e0dac8ea4007820a005c04d80ab0126016c051800b090201e4008800d0006001c01881d11e9246ec8eb8f9f056613c401c8063002601a435b8015200e072c0338a8c8027000c04d8f49020a3e7c05480c50f5a1edc00680a30b7e004c80381cb121a2a3407684cb0dae0bf4085809914f5005e04d801122c900560d0801e802706842b6811701d1004602d80a300161204020805b0022004c00383db0136006400a4013801a016c381801300320082009c05b013600641c54011801a004400b801280230034008801781361052008d2170e0245a2007c0132415002e00680092506002c007801301460044043920a8023003400492830016003c009861700b6005c380916904b600440104017801a0024941800b001e004c30b805b242e096c00891c706c2478a009c0130dfa08ba009d20f0dfe4592007c6170025002e00492830c2e0034051805b013601040058414801b003c006800900b64bd4006802700b6002400180a3198e009400b809b003200ac00380290046))) (q (ReplayFast.packedGroup 3 0x1bfc00d40118136001c02d80a3001612041cd82ad000244d402f8001207e06240c78fe71f7201b402180f126b100160029169000a004402d80a3001612040038003074645ac8a48f2d22a204142788f890a32019c0918b95056a0222002c00d0022016c051800b0902001400380030012004c37f803f1e9e423c8e38105059e0acc278845f233a111c041865f16fd004e006801100b6028c0058481000a001c004801321160f8c8ef91c3020a0b3c7d2845f0c4e14640ac4013801a004402d80a3001612040028007000600248ec91bd1e9642141b58eef020a0b3c7d0845f232e020c140828722462cec8724005a2ba) (q (ReplayFast.packedGroup 1 0xc00880130002017c1568013002e005483986ff20e9005e8c586ff231100560c780170dfe015c00a8fc6802f06241db8fff002b043c07540138782) (ReplayFast.packedGroup 0 0x4805b000e4bd403c8007001e001404d800700b6028c0058481001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36987 : (runProg 6 (evenMask 217) (s36987,get4 s36987 0) p36987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R Z7379 u44 44),(R u1 Z3 1)⟩,⟨Z904,Z4941,(R (R Z7831 u44 44) u64 64),Z904⟩,⟨(R u93 Z1495 93),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2472 104),(R Z6573 u44 44),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z141,Z3758,(R Z7477 u80 80),Z141⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨(R Z1759 u106 106),Z5719,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z6786 u44 44) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4204,(R Z7587 u64 64),(R u72 Z380 72)⟩,⟨Z1212,(R Z5332 u103 103),Z1212,Z1212⟩,⟨Z1960,(R Z6001 u44 44),Z1960,Z1960⟩,⟨Z2847,Z6898,Z2847,Z2847⟩⟩,⟨⟨Z566,(R (R Z4464 u62 62) u126 126),Z7699,Z566⟩,⟨Z1401,(R Z5457 u106 106),Z1401,Z1401⟩,⟨Z2236,(R Z6313 u80 80),Z2236,Z2236⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7106 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7406 u80 80),(R u65 Z29 65)⟩,⟨Z936,(R Z4972 u106 106),(R Z7850 u64 64),Z936⟩,⟨(R u29 Z1556 29),(R Z5609 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3811,Z7498,(R u72 Z186 72)⟩,⟨(R u93 Z1077 93),Z5231,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z5756,Z1815,Z1815⟩,⟨(R Z2675 u124 124),Z6808,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z479,Z4258,(R Z7622 u64 64),Z479⟩,⟨(R u93 Z1292 93),Z5358,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2067 104),(R Z6076 u44 44),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2888 u88 88),Z6968,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z600,Z4538,(R Z7732 u64 64),Z600⟩,⟨Z1419,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z7163,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7428 u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z983,Z4997,Z983,Z983⟩,⟨Z1611,(R (R Z5645 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3862,(R Z7524 u44 44),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1142 u88 88),Z5264,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1851 104),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z6829,Z2750,Z2750⟩⟩,⟨⟨Z522,Z4330,(R Z7643 u88 88),Z522⟩,⟨Z1344,Z5385,Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z6164,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2999,(R Z7016 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4628 u103 103),Z7761,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1440,(R Z5524 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3390,(R Z7264 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R Z7449 u80 80),(R u1 Z100 1)⟩,⟨Z1000,(R Z5031 u103 103),Z1000,Z1000⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5681 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4062,Z7554,(R u78 Z291 78)⟩,⟨Z1170,(R (R Z5308 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u45 Z1879 45),(R (R Z5858 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 Z2796 63),(R Z6864 u44 44),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z547,Z4384,(R Z7674 u88 88),Z547⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2209,(R Z6248 u88 88),Z2209,Z2209⟩,⟨(R u60 Z3067 60),(R Z7072 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z784,(R (R Z4715 u62 62) u126 126),Z7792,Z784⟩,⟨(R u29 Z1468 29),Z5546,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,Z7327,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7389,(R u1 Z13 1)⟩,⟨Z908,Z4948,Z7835,Z908⟩,⟨(R u29 Z1501 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),Z6588,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z164 u8 8),Z3762,(R Z7481 u80 80),(R Z164 u8 8)⟩,⟨Z1035,Z5210,Z1035,Z1035⟩,⟨(R Z1763 u106 106),(R Z5726 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4212,(R Z7596 u64 64),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1222 u8 8),(R (R Z5338 u62 62) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 Z1965 104),Z6016,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6934 u80 80) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z571,Z4490,(R Z7713 u44 44),Z571⟩,⟨Z1407,(R (R Z5462 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2240,(R Z6328 u80 80),Z2240,Z2240⟩,⟨Z3317,(R (R Z7117 u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R (R Z7411 u80 80) u88 88),(R u65 Z34 65)⟩,⟨Z959,(R (R Z4977 u62 62) u126 126),Z959,Z959⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5617 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R Z7503 u88 88),(R u1 Z195 1)⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z1822,(R Z5764 u103 103),Z1822,Z1822⟩,⟨(R Z2679 u124 124),Z6813,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z488,Z4272,(R Z7626 u64 64),Z488⟩,⟨Z1307,(R Z5365 u103 103),Z1307,Z1307⟩,⟨(R u104 (R u72 Z2071 72) 104),Z6092,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u113 Z2933 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z607,(R (R Z4548 u62 62) u126 126),(R Z7740 u64 64),Z607⟩,⟨(R u60 Z1423 60),(R (R Z5497 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z6388,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3368,(R Z7169 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7432 u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z988,Z5003,Z988,Z988⟩,⟨(R Z1628 u64 64),(R Z5655 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),Z6731,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3875,Z7534,(R u78 (R u72 Z275 72) 78)⟩,⟨Z1146,(R (R Z5275 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u104 Z1855 104),(R (R Z5819 u103 103) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2764,(R Z6838 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z531,Z4346,(R (R Z7651 u64 64) u88 88),Z531⟩,⟨Z1350,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1350,Z1350⟩,⟨Z2154,(R Z6188 u88 88),Z2154,Z2154⟩,⟨(R u60 Z3009 60),(R Z7026 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,(R Z4655 u106 106),(R Z7767 u64 64),Z724⟩,⟨Z1445,(R (R Z5530 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R Z6456 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z7278,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R Z7455 u80 80),(R u1 Z104 1)⟩,⟨Z1004,Z5042,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6765,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z315,Z4078,(R Z7560 u64 64),Z315⟩,⟨(R Z1195 u88 88),Z5316,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1920 u103 103),Z5960,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2810,(R (R Z6868 u44 44) u64 64),Z2810,Z2810⟩⟩,⟨⟨Z554,Z4406,(R (R Z7681 u64 64) u88 88),Z554⟩,⟨Z1380,Z5433,Z1380,Z1380⟩,⟨(R Z2214 u44 44),(R Z6268 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7080 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4923,(R Z7818 u44 44),(R (R Z799 u8 8) u14 14)⟩,⟨(R u29 Z1473 29),(R Z5552 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6528,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7337 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7396 u64 64),(R u65 Z21 65)⟩,⟨Z923,Z4960,(R Z7841 u64 64),Z923⟩,⟨(R u93 Z1528 93),(R Z5590 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),(R Z6632 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3773,(R Z7486 u80 80),(R u72 Z172 72)⟩,⟨Z1039,Z5218,Z1039,Z1039⟩,⟨Z1772,(R Z5733 u106 106),Z1772,Z1772⟩,⟨(R u60 Z2648 60),Z6797,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u106 106),(R Z7604 u64 64),(R u65 Z440 65)⟩,⟨(R Z1226 u8 8),(R Z5345 u106 106),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1989,Z6036,Z1989,Z1989⟩,⟨(R u104 Z2869 104),(R Z6941 u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z579,(R (R Z4507 u62 62) u126 126),(R (R Z7717 u44 44) u64 64),Z579⟩,⟨Z1411,Z5469,Z1411,Z1411⟩,⟨Z2277,(R Z6341 u80 80),Z2277,Z2277⟩,⟨Z3325,(R Z7138 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7417 u80 80),(R u1 Z38 1)⟩,⟨Z968,(R Z4983 u103 103),Z968,Z968⟩,⟨(R u93 Z1580 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7509 u88 88),(R u65 Z226 65)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨(R (R Z1843 u40 40) u44 44),Z5775,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2708 113),(R Z6819 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,(R (R Z4308 u62 62) u126 126),(R Z7631 u64 64),Z499⟩,⟨Z1323,Z5369,Z1323,Z1323⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z6112 u80 80),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),Z4576,(R Z7751 u44 44),(R Z614 u80 80)⟩,⟨Z1427,Z5510,Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z6404 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7200 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7440 u80 80),(R u65 Z70 65)⟩,⟨Z992,(R (R Z5010 u62 62) u126 126),Z992,Z992⟩,⟨(R Z1632 u64 64),Z5663,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2553 113),Z6739,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3883,(R Z7546 u44 44),(R u78 Z282 78)⟩,⟨Z1154,(R Z5288 u103 103),Z1154,Z1154⟩,⟨Z1859,(R Z5828 u103 103),Z1859,Z1859⟩,⟨(R Z2782 u126 126),Z6844,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z537,(R (R Z4362 u62 62) u126 126),(R (R Z7659 u64 64) u88 88),Z537⟩,⟨Z1355,Z5408,Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R Z6208 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7055,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z7779 u44 44),Z750⟩,⟨Z1453,(R Z5535 u106 106),Z1453,Z1453⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6476 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3464,(R Z7305 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R (R Z7468 u44 44) u80 80),(R u65 Z118 65)⟩,⟨Z1008,(R (R Z5052 u62 62) u126 126),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5703 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6774,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4108,(R Z7567 u88 88),(R Z324 u8 8)⟩,⟨(R Z1199 u88 88),(R Z5320 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5976,Z1943,Z1943⟩,⟨(R Z2835 u127 127),Z6875,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z558,(R (R Z4415 u62 62) u126 126),(R (R Z7687 u64 64) u88 88),Z558⟩,⟨Z1384,(R (R Z5441 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2222,Z6284,Z2222,Z2222⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7088 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4929 u103 103),(R (R Z7822 u44 44) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6541 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3506,(R Z7355 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7400 u80 80),(R u65 Z25 65)⟩,⟨Z931,Z4967,Z7846,Z931⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5599,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2507 113),(R Z6644 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3795,Z7490,(R u72 Z179 72)⟩,⟨(R u29 Z1044 29),Z5225,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,(R (R Z5741 u62 62) u126 126),Z1811,Z1811⟩,⟨Z2666,Z6803,Z2666,Z2666⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4246 u62 62) u126 126),(R Z7615 u44 44),(R Z455 u77 77)⟩,⟨Z1278,Z5353,Z1278,Z1278⟩,⟨Z1996,Z6052,Z1996,Z1996⟩,⟨Z2877,Z6950,Z2877,Z2877⟩⟩,⟨⟨Z593,(R Z4524 u103 103),Z7725,Z593⟩,⟨Z1415,Z5475,Z1415,Z1415⟩,⟨(R (R Z2291 u106 106) u124 124),Z6352,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3339,(R Z7153 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7422 u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z972,(R (R Z4989 u62 62) u126 126),Z972,Z972⟩,⟨(R u93 Z1591 93),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3854,Z7516,(R Z244 u77 77)⟩,⟨Z1120,(R Z5260 u103 103),Z1120,Z1120⟩,⟨Z1847,(R (R Z5784 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z6824 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z513,Z4320,(R Z7638 u88 88),Z513⟩,⟨Z1331,Z5377,Z1331,Z1331⟩,⟨(R u45 Z2084 45),Z6136,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7002 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4600,Z7756,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1431 60),(R (R Z5519 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),(R Z6424 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,(R (R Z7231 u44 44) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R Z7444 u80 80),(R u1 Z90 1)⟩,⟨Z996,(R Z5022 u106 106),Z996,Z996⟩,⟨(R Z1654 u88 88),Z5668,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z6745,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4054,(R Z7550 u44 44),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1161,Z5298,Z1161,Z1161⟩,⟨(R u104 Z1863 104),(R Z5843 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2786 u126 126),Z6851,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z543,Z4376,(R (R Z7670 u44 44) u88 88),Z543⟩,⟨Z1359,Z5420,Z1359,Z1359⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7064,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4702 u62 62) u126 126),Z7787,(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5540 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3472,Z7318,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z7472 u44 44) u80 80),(R u65 Z128 65)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨(R u113 Z2604 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4190,(R Z7576 u88 88),(R u72 Z331 72)⟩,⟨Z1205,(R (R Z5325 u62 62) u126 126),Z1205,Z1205⟩,⟨(R Z1948 u40 40),Z5989,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6879,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z562,(R Z4444 u106 106),Z7692,Z562⟩,⟨Z1394,Z5448,Z1394,Z1394⟩,⟨Z2229,(R Z6300 u80 80),Z2229,Z2229⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7097,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4935 u62 62) u126 126),(R (R Z7826 u44 44) u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),(R (R (R Z5564 u62 62) u103 103) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6556,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3533,Z7365,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R Z7381 u44 44),(R u1 Z4 1)⟩,⟨Z905,Z4942,(R (R Z7832 u44 44) u64 64),Z905⟩,⟨(R u93 Z1497 93),Z5573,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R Z6576 u44 44),Z2473,Z2473⟩⟩,⟨⟨Z161,Z3759,(R (R Z7478 u64 64) u80 80),Z161⟩,⟨Z1029,Z5204,Z1029,Z1029⟩,⟨(R Z1760 u106 106),Z5720,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2615 113),(R Z6787 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4206,(R Z7590 u44 44),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1214,Z5334,Z1214,Z1214⟩,⟨(R u104 Z1961 104),(R Z6004 u44 44),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2853,(R Z6900 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z567,Z4472,Z7700,Z567⟩,⟨Z1403,Z5458,Z1403,Z1403⟩,⟨Z2237,(R Z6316 u80 80),Z2237,Z2237⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7107 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7408 u80 80),(R u65 Z30 65)⟩,⟨Z941,Z4973,(R Z7851 u64 64),Z941⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5612,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),Z6660,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3813,(R Z7500 u64 64),Z187⟩,⟨(R u93 Z1082 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),(R (R Z5759 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2676 u124 124),Z6809,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4264,Z7623,(R Z480 u14 14)⟩,⟨(R u93 Z1293 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2068 104),Z6080,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u49 Z2895 49),(R Z6970 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,Z4540,(R Z7734 u44 44),Z601⟩,⟨(R u60 Z1420 60),(R Z5489 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),(R Z6376 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7165,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R (R Z7429 u80 80) u88 88),(R u65 Z63 65)⟩,⟨Z984,Z4998,Z984,Z984⟩,⟨Z1614,(R (R Z5648 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u49 Z2530 49),(R Z6712 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3864,Z7526,(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1143 u88 88),(R (R Z5266 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,(R (R Z5805 u62 62) u126 126),Z1852,Z1852⟩,⟨Z2753,Z6830,Z2753,Z2753⟩⟩,⟨⟨Z524,(R Z4338 u103 103),(R (R Z7645 u44 44) u88 88),Z524⟩,⟨Z1345,(R (R Z5388 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2144,(R Z6168 u64 64),Z2144,Z2144⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7017 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4636 u103 103),(R Z7762 u64 64),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1441,(R Z5525 u106 106),Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3413,(R Z7272 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R Z7451 u80 80),(R u1 Z101 1)⟩,⟨Z1001,(R Z5032 u103 103),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5683 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6757 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4065,(R Z7556 u64 64),(R u78 Z293 78)⟩,⟨Z1172,Z5313,Z1172,Z1172⟩,⟨(R u45 Z1886 45),(R (R Z5864 u62 62) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2797,(R Z6865 u44 44),Z2797,Z2797⟩⟩,⟨⟨Z548,(R Z4392 u103 103),(R Z7676 u88 88),Z548⟩,⟨Z1370,Z5427,Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z6252,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7075 u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z787,(R (R Z4716 u62 62) u126 126),(R Z7793 u64 64),Z787⟩,⟨(R u29 Z1469 29),Z5547,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6516,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3495,Z7330,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z7390,(R u1 Z18 1)⟩,⟨Z920,(R (R Z4950 u62 62) u126 126),(R Z7836 u64 64),Z920⟩,⟨(R u29 Z1502 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6592,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3763,(R (R Z7482 u64 64) u80 80),Z165⟩,⟨(R Z1036 u88 88),Z5211,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,(R Z5727 u103 103),Z1765,Z1765⟩,⟨Z2628,(R Z6794 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z406,Z4215,(R Z7598 u44 44),Z406⟩,⟨Z1223,Z5340,Z1223,Z1223⟩,⟨(R u104 Z1966 104),Z6020,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6936 u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z573,Z4492,(R Z7714 u44 44),Z573⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2241,(R Z6333 u80 80),Z2241,Z2241⟩,⟨Z3319,(R Z7127 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7412 u80 80),Z35⟩,⟨Z960,Z4979,Z960,Z960⟩,⟨(R u29 Z1567 29),(R Z5618 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3821,(R (R Z7505 u44 44) u88 88),(R u1 Z206 1)⟩,⟨Z1096,(R (R Z5245 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1828,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1828,Z1828⟩,⟨(R Z2680 u124 124),Z6815,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 Z491 78),Z4273,Z7628,(R u78 Z491 78)⟩,⟨Z1309,(R Z5366 u106 106),Z1309,Z1309⟩,⟨(R u104 (R u72 Z2072 72) 104),Z6096,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R u113 Z2934 113),(R Z6979 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z611,(R Z4559 u103 103),(R Z7748 u44 44),Z611⟩,⟨Z1424,(R (R Z5501 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u45 Z2305 45),Z6392,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3370,(R Z7181 u44 44),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z989,(R Z5004 u103 103),Z989,Z989⟩,⟨(R Z1629 u64 64),Z5657,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),Z6734,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3880,Z7535,(R u72 Z276 72)⟩,⟨(R Z1147 u88 88),(R Z5277 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1856 104),(R (R (R (R Z5821 u62 62) u103 103) u106 106) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨Z533,Z4350,(R (R Z7653 u44 44) u88 88),Z533⟩,⟨Z1351,(R Z5398 u106 106),Z1351,Z1351⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R u63 Z3011 63),Z7027,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z729,(R Z4660 u106 106),(R Z7776 u44 44),Z729⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨(R u45 Z2331 45),(R Z6460 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7285,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7456 u80 80),(R u65 Z115 65)⟩,⟨Z1005,Z5043,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6766,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z320,Z4080,(R Z7563 u64 64),Z320⟩,⟨(R Z1196 u88 88),Z5317,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨Z2817,Z6869,Z2817,Z2817⟩⟩,⟨⟨Z555,Z4408,(R (R Z7684 u64 64) u88 88),Z555⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7082,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4924,(R Z7819 u44 44),(R (R Z801 u8 8) u14 14)⟩,⟨(R u29 Z1475 29),Z5553,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),(R Z6532 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,(R Z7341 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R Z7397 u64 64),(R u65 Z22 65)⟩,⟨Z924,Z4961,(R Z7842 u64 64),Z924⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5591 u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2497 49),(R Z6636 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3774,(R (R Z7487 u64 64) u80 80),(R u72 Z173 72)⟩,⟨(R Z1040 u88 88),(R (R Z5220 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1788,(R Z5734 u106 106),Z1788,Z1788⟩,⟨Z2651,(R Z6799 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R Z7612 u44 44),(R u65 Z441 65)⟩,⟨(R Z1227 u8 8),Z5347,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1990,Z6040,Z1990,Z1990⟩,⟨Z2871,(R Z6943 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z582,(R (R Z4508 u62 62) u126 126),Z7718,Z582⟩,⟨Z1412,(R (R Z5471 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2286,(R Z6344 u80 80),Z2286,Z2286⟩,⟨Z3328,Z7140,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7418 u80 80),(R u1 Z39 1)⟩,⟨Z969,(R Z4984 u106 106),Z969,Z969⟩,⟨(R u93 Z1581 93),(R (R Z5625 u103 103) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6688 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R Z7510 u88 88),(R u65 Z227 65)⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5777 u62 62) u126 126),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2713 113),(R Z6820 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4314,(R Z7633 u88 88),(R u78 Z502 78)⟩,⟨Z1327,(R (R Z5371 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u104 (R u72 Z2076 72) 104),Z6120,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R u60 Z2949 60),(R Z6994 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4584 u62 62) u126 126),(R Z7752 u44 44),(R Z616 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5513 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),Z6408,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3376,(R Z7208 u44 44),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7441 u80 80),(R u65 Z71 65)⟩,⟨Z993,(R Z5013 u103 103),Z993,Z993⟩,⟨Z1639,(R Z5664 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R Z6741 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3884,(R Z7547 u44 44),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1155,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1155,Z1155⟩,⟨Z1860,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1860,Z1860⟩,⟨Z2783,Z6845,Z2783,Z2783⟩⟩,⟨⟨Z539,(R (R Z4364 u62 62) u126 126),(R (R Z7667 u44 44) u88 88),Z539⟩,⟨Z1356,(R (R Z5410 u62 62) u126 126),Z1356,Z1356⟩,⟨(R Z2160 u44 44),Z6212,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7058,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z767,Z4680,(R (R Z7781 u44 44) u64 64),Z767⟩,⟨Z1456,Z5536,Z1456,Z1456⟩,⟨Z2382,(R Z6480 u88 88),Z2382,Z2382⟩,⟨Z3465,(R Z7308 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R (R Z7469 u44 44) u80 80),(R u65 Z125 65)⟩,⟨Z1009,Z5193,Z1009,Z1009⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R Z6778 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4114 u62 62) u126 126),(R (R Z7571 u44 44) u88 88),(R Z325 u8 8)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R Z1945 u40 40),Z5980,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2836 u103 103),Z6876,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z559,Z4424,Z7688,Z559⟩,⟨Z1385,Z5444,Z1385,Z1385⟩,⟨Z2223,Z6288,Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7089,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4930 u106 106),(R Z7823 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R Z5560 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6544 u44 44),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3508,Z7357,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7401 u80 80),(R u65 Z26 65)⟩,⟨Z932,Z4968,(R Z7847 u64 64),Z932⟩,⟨Z1553,(R Z5600 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6645 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,Z3799,(R Z7494 u44 44),Z181⟩,⟨(R u29 Z1056 29),(R Z5227 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1812 u103 103),Z5743,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2667,(R Z6805 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z459,(R (R Z4247 u62 62) u126 126),(R Z7616 u44 44),Z459⟩,⟨(R u93 Z1281 93),Z5354,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1998 u40 40),(R Z6056 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2878 104),(R Z6952 u44 44),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z594,(R Z4527 u106 106),(R Z7726 u64 64),Z594⟩,⟨Z1416,Z5476,Z1416,Z1416⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6356 u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3351,(R Z7154 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7423 u80 80) u88 88),(R u1 Z43 1)⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨(R u93 Z1593 93),(R Z5632 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R Z6697 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3859,Z7517,Z247⟩,⟨Z1128,(R Z5261 u106 106),Z1128,Z1128⟩,⟨Z1848,(R Z5790 u103 103),Z1848,Z1848⟩,⟨Z2734,(R Z6825 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z517,Z4322,(R Z7639 u88 88),Z517⟩,⟨Z1333,Z5378,Z1333,Z1333⟩,⟨(R u45 Z2089 45),(R Z6144 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7004,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4614 u62 62) u126 126),(R Z7758 u64 64),(R u78 Z714 78)⟩,⟨(R u60 Z1432 60),Z5521,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,Z7252,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R (R Z7446 u44 44) u80 80),(R u1 Z91 1)⟩,⟨Z997,Z5023,Z997,Z997⟩,⟨(R Z1655 u80 80),(R (R Z5670 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6747 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4056,(R (R Z7551 u44 44) u64 64),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1165,Z5299,Z1165,Z1165⟩,⟨Z1864,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1864,Z1864⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4378,(R (R Z7671 u44 44) u88 88),Z544⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨Z2203,(R Z6232 u64 64),Z2203,Z2203⟩,⟨(R u60 Z3054 60),(R Z7068 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4703 u62 62) u126 126),Z7788,(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1463 u124 124),Z5542,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1735,(R (R Z5715 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z6782 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4194,(R (R Z7577 u64 64) u88 88),(R u72 Z332 72)⟩,⟨Z1206,Z5328,Z1206,Z1206⟩,⟨(R Z1950 u40 40),Z5992,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2840,(R Z6880 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z563,Z4448,Z7693,Z563⟩,⟨Z1395,(R (R Z5452 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2230,(R (R Z6304 u80 80) u88 88),Z2230,Z2230⟩,⟨Z3310,(R Z7100 u44 44),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4938,(R Z7828 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5566 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2466 104),Z6560,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3536,(R Z7369 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7383,(R u1 Z8 1)⟩,⟨Z906,Z4946,Z7833,Z906⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5575 u62 62) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u104 Z2475 104),Z6580,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z162 u8 8),Z3760,(R Z7479 u80 80),(R Z162 u8 8)⟩,⟨Z1030,(R (R Z5206 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1761,(R (R Z5723 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z6791 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4208,Z7592,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1216,Z5335,Z1216,Z1216⟩,⟨(R u104 Z1962 104),Z6008,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6925 u44 44),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z568,Z4476,(R Z7704 u64 64),Z568⟩,⟨Z1404,Z5459,Z1404,Z1404⟩,⟨Z2238,(R (R Z6321 u44 44) u80 80),Z2238,Z2238⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7111 u44 44) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7409 u80 80),(R u65 Z31 65)⟩,⟨Z957,Z4974,(R Z7852 u64 64),Z957⟩,⟨(R u29 Z1564 29),Z5613,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6664,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3816,(R Z7501 u88 88),Z191⟩,⟨(R u93 Z1083 93),(R Z5240 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R Z5762 u103 103),Z1818,Z1818⟩,⟨Z2677,(R Z6811 u44 44),Z2677,Z2677⟩⟩,⟨⟨Z483,Z4266,Z7624,Z483⟩,⟨(R u93 Z1299 93),Z5363,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u72 Z2069 72) 104),Z6084,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u113 Z2921 113),(R Z6971 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,(R (R Z4546 u62 62) u126 126),Z7736,Z605⟩,⟨Z1421,(R Z5490 u106 106),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z6380,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z7166 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R (R Z7430 u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z985,(R (R Z5000 u62 62) u126 126),Z985,Z985⟩,⟨Z1620,Z5653,Z1620,Z1620⟩,⟨(R u49 Z2531 49),(R Z6724 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3866,(R Z7530 u64 64),(R Z270 u8 8)⟩,⟨(R Z1144 u88 88),Z5268,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R (R Z5809 u62 62) u126 126),Z1853,Z1853⟩,⟨(R Z2756 u62 62),(R Z6832 u44 44),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z525,(R Z4343 u106 106),(R Z7646 u88 88),Z525⟩,⟨Z1347,(R Z5392 u103 103),Z1347,Z1347⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7020 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4643 u62 62) u103 103) u126 126),Z7764,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1442,Z5526,Z1442,Z1442⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6448 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3417,(R Z7273 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R (R Z7452 u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1002,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6759,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z4066,Z7557,Z300⟩,⟨Z1192,Z5314,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5942,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R Z6866 u44 44),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z550,Z4400,(R (R Z7677 u64 64) u88 88),Z550⟩,⟨Z1374,(R (R Z5429 u62 62) u126 126),Z1374,Z1374⟩,⟨(R Z2211 u44 44),Z6256,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7077 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z796,Z4921,Z7794,Z796⟩,⟨(R u29 Z1470 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2397 45),Z6520,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3496,(R Z7331 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R Z7394 u64 64),(R u65 Z19 65)⟩,⟨Z921,Z4952,Z7838,Z921⟩,⟨(R u29 Z1505 29),Z5587,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6596,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3764,(R Z7484 u80 80),(R Z166 u8 8)⟩,⟨(R Z1037 u88 88),Z5213,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1770,(R Z5728 u103 103),Z1770,Z1770⟩,⟨(R u60 Z2645 60),Z6795,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4217,Z7600,(R u1 Z408 1)⟩,⟨(R Z1224 u8 8),Z5341,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1969,Z6024,Z1969,Z1969⟩,⟨Z2867,(R Z6937 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z576,Z4494,(R Z7715 u44 44),Z576⟩,⟨Z1409,(R Z5465 u103 103),Z1409,Z1409⟩,⟨Z2273,(R Z6336 u80 80),Z2273,Z2273⟩,⟨Z3320,(R Z7130 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7413 u80 80),(R u1 Z36 1)⟩,⟨Z962,Z4980,Z962,Z962⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5619,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z218,Z3823,(R Z7506 u88 88),Z218⟩,⟨Z1106,Z5247,Z1106,Z1106⟩,⟨Z1834,(R Z5770 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6817 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4276,(R Z7629 u64 64),(R u78 Z496 78)⟩,⟨Z1321,Z5367,Z1321,Z1321⟩,⟨(R u104 Z2073 104),(R Z6100 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2939 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4560 u103 103),(R Z7749 u44 44),(R Z612 u80 80)⟩,⟨Z1425,(R (R Z5504 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6396,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,Z7183,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R (R Z7437 u44 44) u80 80),(R u65 Z68 65)⟩,⟨Z990,(R Z5005 u106 106),Z990,Z990⟩,⟨(R Z1630 u64 64),Z5658,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2551 113),Z6735,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3881,Z7536,(R u72 Z277 72)⟩,⟨Z1148,(R (R Z5283 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u104 Z1857 104),(R Z5824 u103 103),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2776,(R Z6841 u44 44),Z2776,Z2776⟩⟩,⟨⟨Z534,Z4354,(R Z7654 u88 88),Z534⟩,⟨Z1353,(R (R (R Z5401 u62 62) u106 106) u126 126),Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z6196,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3018 63),Z7029,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z747,(R (R (R Z4666 u62 62) u106 106) u126 126),(R Z7777 u44 44),Z747⟩,⟨Z1450,Z5533,Z1450,Z1450⟩,⟨(R u45 Z2334 45),(R (R Z6468 u44 44) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R (R Z7300 u44 44) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R Z7459 u80 80),(R u65 Z116 65)⟩,⟨Z1006,(R (R Z5045 u62 62) u126 126),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5696 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6770,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4092 u103 103),Z7564,(R Z321 u8 8)⟩,⟨(R Z1197 u88 88),Z5318,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨Z2820,(R Z6873 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z556,(R (R Z4413 u62 62) u126 126),(R Z7685 u88 88),Z556⟩,⟨Z1382,(R Z5435 u103 103),Z1382,Z1382⟩,⟨Z2219,Z6276,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z802 u8 8),Z4926,(R Z7820 u44 44),(R Z802 u8 8)⟩,⟨(R u29 Z1477 29),Z5554,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6533,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,(R Z7346 u44 44),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7398 u80 80),(R u65 Z23 65)⟩,⟨Z928,(R (R Z4964 u62 62) u126 126),Z7844,Z928⟩,⟨(R u93 Z1531 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6637 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3793,(R (R Z7488 u64 64) u80 80),(R u72 Z174 72)⟩,⟨(R Z1041 u88 88),Z5223,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1789,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1789,Z1789⟩,⟨Z2661,Z6801,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z446 65),Z4234,(R Z7613 u44 44),(R u65 Z446 65)⟩,⟨Z1254,(R (R Z5350 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1994,(R Z6044 u80 80),Z1994,Z1994⟩,⟨(R u104 Z2872 104),(R Z6944 u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z588 u44 44),Z4516,(R Z7722 u64 64),(R Z588 u44 44)⟩,⟨Z1413,(R Z5473 u103 103),Z1413,Z1413⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6345 u64 64) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3333,(R Z7144 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7419 u80 80),(R u1 Z40 1)⟩,⟨Z970,Z4985,Z970,Z970⟩,⟨(R u93 Z1582 93),(R Z5626 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7511 u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z5256 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u104 Z1845 104),Z5779,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2714 113),(R (R Z6822 u44 44) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4315,(R (R Z7636 u44 44) u88 88),(R Z509 u106 106)⟩,⟨Z1328,(R Z5374 u103 103),Z1328,Z1328⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6128,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u60 Z2962 60),Z6996,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4595 u106 106),(R (R Z7753 u44 44) u64 64),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5514 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z7210,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7442 u80 80),Z88⟩,⟨Z994,(R (R Z5019 u62 62) u126 126),Z994,Z994⟩,⟨Z1645,Z5666,Z1645,Z1645⟩,⟨(R u113 Z2555 113),Z6742,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R Z7548 u44 44),(R u72 Z285 72)⟩,⟨Z1158,(R Z5294 u106 106),Z1158,Z1158⟩,⟨(R u104 Z1861 104),(R (R (R Z5833 u62 62) u103 103) u126 126),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2784 u126 126),(R Z6847 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z541,Z4372,(R (R Z7668 u44 44) u88 88),Z541⟩,⟨Z1357,(R (R Z5413 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2161,Z6216,Z2161,Z2161⟩,⟨(R Z3049 u124 124),(R Z7061 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4687 u62 62) u126 126),Z7782,(R (R Z771 u77 77) u80 80)⟩,⟨Z1460,Z5537,Z1460,Z1460⟩,⟨(R u45 Z2383 45),(R Z6484 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3469,Z7310,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7470 u44 44) u80 80),(R u65 Z126 65)⟩,⟨Z1014,Z5196,Z1014,Z1014⟩,⟨Z1725,(R Z5709 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2602 113),(R Z6779 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4115 u62 62) u126 126),(R Z7572 u88 88),(R u72 Z328 72)⟩,⟨Z1202,Z5322,Z1202,Z1202⟩,⟨(R Z1946 u40 40),(R Z5984 u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6877 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z560,Z4426,(R Z7690 u44 44),Z560⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨Z2224,(R Z6292 u64 64),Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7091,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4932,(R Z7824 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),(R Z5561 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6548,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3527,Z7359,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7404 u44 44) u80 80),(R u65 Z27 65)⟩,⟨Z933,Z4970,(R Z7848 u64 64),Z933⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R Z6648 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3800,Z7495,(R u72 Z184 72)⟩,⟨(R u93 Z1070 93),(R Z5228 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R (R Z5745 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2670,(R Z6806 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z469,(R (R Z4248 u62 62) u126 126),(R (R Z7617 u44 44) u64 64),Z469⟩,⟨(R u93 Z1286 93),(R Z5355 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1999 u40 40),Z6060,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2880 104),Z6956,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z595,Z4532,(R Z7729 u64 64),Z595⟩,⟨(R u60 Z1417 60),(R (R Z5479 u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2293 u124 124),Z6360,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z7424 u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z980,Z4992,Z980,Z980⟩,⟨(R Z1604 u127 127),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),(R Z6700 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3860,(R Z7521 u64 64),Z257⟩,⟨Z1139,Z5262,Z1139,Z1139⟩,⟨(R u104 Z1849 104),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2737,(R Z6826 u88 88),Z2737,Z2737⟩⟩,⟨⟨Z518,Z4324,(R Z7641 u88 88),Z518⟩,⟨Z1335,(R (R Z5380 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7006,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4615 u62 62) u126 126),Z7759,(R u78 Z715 78)⟩,⟨(R u60 Z1433 60),Z5522,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z7447 u80 80),(R u1 Z92 1)⟩,⟨Z998,(R (R Z5027 u62 62) u126 126),Z998,Z998⟩,⟨(R (R Z1656 u80 80) u88 88),Z5674,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,Z6750,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z289 72),Z4058,Z7552,(R u72 Z289 72)⟩,⟨Z1167,(R (R Z5301 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1868,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1868,Z1868⟩,⟨(R u63 Z2792 63),(R Z6855 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z545,Z4382,(R (R (R Z7672 u44 44) u64 64) u88 88),Z545⟩,⟨Z1363,(R Z5424 u106 106),Z1363,Z1363⟩,⟨Z2204,(R Z6236 u80 80),Z2204,Z2204⟩,⟨(R u60 Z3056 60),(R Z7069 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4704 u62 62) u126 126),Z7789,(R Z776 u77 77)⟩,⟨(R Z1464 u124 124),(R Z5543 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2393 45),Z6500,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,Z7323,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R Z7474 u80 80),(R u65 Z130 65)⟩,⟨Z1023,(R Z5201 u106 106),Z1023,Z1023⟩,⟨Z1736,(R Z5717 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6783 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4198,(R Z7581 u44 44),(R u72 Z334 72)⟩,⟨Z1208,Z5330,Z1208,Z1208⟩,⟨(R u104 Z1951 104),Z5993,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2841,(R Z6882 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z564,(R (R Z4462 u62 62) u126 126),(R Z7696 u64 64),Z564⟩,⟨Z1396,Z5454,Z1396,Z1396⟩,⟨Z2232,(R Z6309 u80 80),Z2232,Z2232⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7101,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z883,Z4939,(R (R Z7829 u44 44) u64 64),Z883⟩,⟨(R u93 Z1492 93),(R Z5567 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,Z6564,Z2467,Z2467⟩,⟨Z3538,(R Z7377 u44 44),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z7387 u64 64),(R u1 Z12 1)⟩,⟨Z907,Z4947,Z7834,Z907⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨(R u104 Z2478 104),Z6584,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z163 u8 8),Z3761,(R Z7480 u80 80),(R Z163 u8 8)⟩,⟨Z1031,Z5208,Z1031,Z1031⟩,⟨(R Z1762 u106 106),(R (R Z5725 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4210,Z7593,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1219,Z5336,Z1219,Z1219⟩,⟨(R u104 Z1963 104),Z6012,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6932 u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z570,(R Z4488 u106 106),(R Z7712 u44 44),Z570⟩,⟨Z1406,Z5460,Z1406,Z1406⟩,⟨Z2239,(R (R Z6324 u44 44) u80 80),Z2239,Z2239⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7113 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7410 u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z958,Z4975,Z958,Z958⟩,⟨(R u29 Z1565 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6668,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3818,(R Z7502 u88 88),Z194⟩,⟨Z1091,Z5241,Z1091,Z1091⟩,⟨Z1821,(R Z5763 u103 103),Z1821,Z1821⟩,⟨(R Z2678 u124 124),Z6812,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4268,Z7625,(R u78 Z486 78)⟩,⟨Z1304,Z5364,Z1304,Z1304⟩,⟨(R u104 Z2070 104),Z6088,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2928 113),(R Z6973 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z606,(R (R Z4547 u62 62) u126 126),Z7737,Z606⟩,⟨(R u60 Z1422 60),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2302 45),Z6384,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3366,Z7168,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7431 u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z986,Z5002,Z986,Z986⟩,⟨Z1623,Z5654,Z1623,Z1623⟩,⟨(R u49 Z2532 49),Z6726,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3868,(R Z7532 u44 44),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1145 u88 88),(R Z5269 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,(R (R Z5812 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2757,Z6833,Z2757,Z2757⟩⟩,⟨⟨Z528,(R Z4344 u106 106),(R Z7647 u88 88),Z528⟩,⟨Z1348,(R Z5393 u103 103),Z1348,Z1348⟩,⟨Z2153,Z6184,Z2153,Z2153⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7022,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4652 u106 106),(R Z7765 u64 64),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1444,Z5528,Z1444,Z1444⟩,⟨Z2329,(R Z6452 u88 88),Z2329,Z2329⟩,⟨Z3422,(R Z7274 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R (R Z7454 u44 44) u80 80),(R u1 Z103 1)⟩,⟨Z1003,(R (R (R Z5040 u62 62) u106 106) u126 126),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6760,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z314,Z4074,Z7559,Z314⟩,⟨Z1193,Z5315,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5956,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2807 63),(R Z6867 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z551,Z4402,(R Z7680 u88 88),Z551⟩,⟨Z1377,Z5431,Z1377,Z1377⟩,⟨(R Z2212 u44 44),Z6260,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7078 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4922,(R Z7795 u64 64),(R (R Z798 u8 8) u14 14)⟩,⟨(R u29 Z1471 29),(R Z5551 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6524,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3498,(R (R Z7336 u44 44) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7395,(R u65 Z20 65)⟩,⟨Z922,Z4954,(R Z7839 u64 64),Z922⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R Z6600 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3767,(R (R Z7485 u64 64) u80 80),(R Z167 u8 8)⟩,⟨(R Z1038 u88 88),Z5217,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1771,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1771,Z1771⟩,⟨(R u60 Z2646 60),Z6796,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4224 u103 103),Z7601,(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),Z5342,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1975,(R Z6028 u64 64),Z1975,Z1975⟩,⟨Z2868,(R Z6940 u80 80),Z2868,Z2868⟩⟩,⟨⟨Z577,(R (R Z4506 u62 62) u126 126),(R Z7716 u44 44),Z577⟩,⟨Z1410,Z5468,Z1410,Z1410⟩,⟨Z2275,(R Z6340 u80 80),Z2275,Z2275⟩,⟨Z3321,Z7132,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7416 u44 44) u80 80),(R u1 Z37 1)⟩,⟨Z967,Z4982,Z967,Z967⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5621,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z6681,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R Z7507 u88 88),(R u65 Z221 65)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5772 u62 62) u106 106) u126 126),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2705 u61 61),(R Z6818 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4306 u62 62) u126 126),Z7630,(R u78 Z497 78)⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6108,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2942,Z6987,Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),Z4568,(R Z7750 u44 44),(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),Z5509,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6400 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3373,(R (R Z7195 u44 44) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7438 u80 80),(R u65 Z69 65)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨(R Z1631 u64 64),(R (R Z5661 u62 62) u126 126),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2552 113),Z6738,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3882,(R Z7538 u64 64),(R u78 Z281 78)⟩,⟨Z1149,(R (R Z5285 u103 103) u106 106),Z1149,Z1149⟩,⟨Z1858,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1858,Z1858⟩,⟨(R Z2781 u126 126),Z6843,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z536,Z4356,(R Z7655 u88 88),Z536⟩,⟨Z1354,(R (R Z5406 u62 62) u126 126),Z1354,Z1354⟩,⟨(R Z2158 u44 44),Z6200,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7033 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z748,(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z7778 u44 44),Z748⟩,⟨Z1451,(R Z5534 u103 103),Z1451,Z1451⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6472 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3463,(R Z7302 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R (R Z7460 u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1007,(R (R Z5049 u62 62) u126 126),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6772 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4102,(R Z7565 u64 64),(R Z323 u8 8)⟩,⟨(R Z1198 u88 88),(R Z5319 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1942,(R Z5972 u80 80),Z1942,Z1942⟩,⟨(R (R Z2834 u103 103) u127 127),Z6874,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4414 u62 62) u126 126),(R (R Z7686 u64 64) u88 88),Z557⟩,⟨Z1383,Z5437,Z1383,Z1383⟩,⟨Z2220,Z6280,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7085,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4928,(R Z7821 u44 44),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5557 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3505,Z7351,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R (R Z7399 u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z930,Z4966,(R Z7845 u64 64),Z930⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5598,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z6640 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3794,(R Z7489 u88 88),(R u72 Z178 72)⟩,⟨Z1042,Z5224,Z1042,Z1042⟩,⟨Z1791,Z5739,Z1791,Z1791⟩,⟨Z2664,Z6802,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4245 u62 62) u126 126),(R Z7614 u44 44),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5352,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1995,Z6048,Z1995,Z1995⟩,⟨(R u104 Z2874 104),Z6948,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z591 u44 44),Z4520,Z7723,(R Z591 u44 44)⟩,⟨Z1414,(R Z5474 u106 106),Z1414,Z1414⟩,⟨(R Z2290 u106 106),(R (R Z6348 u64 64) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R Z7152 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7421 u80 80),(R u1 Z41 1)⟩,⟨Z971,Z4986,Z971,Z971⟩,⟨(R u93 Z1590 93),(R Z5628 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6693,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7512,(R u65 Z233 65)⟩,⟨Z1119,Z5259,Z1119,Z1119⟩,⟨Z1846,(R (R Z5781 u62 62) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R Z6823 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4318,(R Z7637 u88 88),Z512⟩,⟨Z1329,Z5376,Z1329,Z1329⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7000 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4596 u106 106),Z7754,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,Z5515,Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z7222,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R (R Z7443 u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z995,(R Z5021 u103 103),Z995,Z995⟩,⟨(R (R Z1653 u80 80) u88 88),Z5667,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6743,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3886,(R Z7549 u44 44),(R u72 Z286 72)⟩,⟨Z1160,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1160,Z1160⟩,⟨(R u104 Z1862 104),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2785 u126 126),(R Z6849 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z542,Z4374,(R (R Z7669 u44 44) u88 88),Z542⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R Z2162 u44 44),Z6220,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7063,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4688 u62 62) u126 126),(R Z7786 u64 64),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1461 u124 124),Z5538,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2384 45),(R Z6488 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3471,(R Z7313 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7471 u44 44) u80 80),(R u65 Z127 65)⟩,⟨Z1017,Z5197,Z1017,Z1017⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨(R u113 Z2603 113),(R Z6780 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4116 u62 62) u126 126),(R Z7575 u88 88),(R u72 Z329 72)⟩,⟨Z1203,Z5323,Z1203,Z1203⟩,⟨(R Z1947 u40 40),Z5988,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6878,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z561,(R Z4440 u103 103),Z7691,Z561⟩,⟨Z1391,(R Z5446 u103 103),Z1391,Z1391⟩,⟨Z2225,(R Z6296 u80 80),Z2225,Z2225⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7094 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4933,(R Z7825 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5562 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6552,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3528,Z7360,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7405 u80 80),(R u65 Z28 65)⟩,⟨Z934,(R Z4971 u103 103),Z7849,Z934⟩,⟨(R u29 Z1555 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3803,Z7496,(R u72 Z185 72)⟩,⟨(R u93 Z1076 93),Z5229,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),(R (R Z5748 u62 62) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2673,Z6807,Z2673,Z2673⟩⟩,⟨⟨Z475,Z4254,Z7618,Z475⟩,⟨(R u93 Z1287 93),Z5357,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2001 u40 40),Z6068,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2883 104),(R Z6958 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z599,Z4534,(R Z7731 u64 64),Z599⟩,⟨Z1418,(R (R Z5481 u103 103) u106 106),Z1418,Z1418⟩,⟨(R (R Z2294 u106 106) u124 124),Z6364,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3353,(R Z7162 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R (R (R Z7427 u44 44) u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z982,Z4996,Z982,Z982⟩,⟨Z1606,(R (R Z5641 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6704,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z266,Z3861,Z7522,Z266⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R u104 Z1850 104),(R Z5796 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2744,(R (R Z6828 u64 64) u88 88),Z2744,Z2744⟩⟩,⟨⟨Z519,Z4326,(R (R Z7642 u64 64) u88 88),Z519⟩,⟨Z1342,(R Z5383 u106 106),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6156,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7008 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4616 u62 62) u126 126),Z7760,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1434,Z5523,Z1434,Z1434⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,Z7260,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3686,(R Z7448 u80 80),(R u1 Z99 1)⟩,⟨Z999,(R Z5030 u103 103),Z999,Z999⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5678 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,Z6751,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z290 78),Z4060,Z7553,(R u78 Z290 78)⟩,⟨Z1169,(R (R Z5305 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u45 Z1873 45),(R (R Z5855 u62 62) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2795 63),(R Z6863 u44 44),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z546,Z4383,(R Z7673 u88 88),Z546⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨(R u60 Z3061 60),(R (R Z7070 u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z783,(R (R Z4714 u62 62) u126 126),(R Z7790 u64 64),Z783⟩,⟨(R Z1465 u124 124),(R Z5544 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6508 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3491,(R Z7325 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7475 u80 80),Z139⟩,⟨Z1024,Z5202,Z1024,Z1024⟩,⟨Z1737,(R Z5718 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z6784 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4200,Z7582,(R Z352 u103 103)⟩,⟨Z1210,Z5331,Z1210,Z1210⟩,⟨(R u104 Z1954 104),Z5996,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2844,(R Z6894 u44 44),Z2844,Z2844⟩⟩,⟨⟨Z565,(R (R Z4463 u62 62) u126 126),(R Z7698 u44 44),Z565⟩,⟨Z1400,Z5455,Z1400,Z1400⟩,⟨Z2235,(R Z6312 u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7102,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z894,Z4940,(R Z7830 u44 44),Z894⟩,⟨(R u93 Z1493 93),(R Z5568 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2469 104),(R Z6568 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3540,(R Z7378 u44 44),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36987 ok36987)
