import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s20148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165768) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1044936279022436408) (lf 59926672416781) (lf 59926672416781)) (lf 794649) (lf 3318163)) (node (node (lf 1188989885655097348) (lf 828747552714588168) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9002839869819446395028) (lf 140754334695542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15638241445) (lf 810737553727979550)) (node (node (lf 100615985504407) (lf 1071941932995690510) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 9003074047650059616292) (lf 1466539) (lf 1466539)) (lf 8389566549) (lf 7895981166252251250712)) (node (node (lf 1400995) (lf 17181138976) (lf 1400995) (lf 1400995)) (lf 56630151028807) (lf 3293449) (lf 12214403126))) (node (node (node (lf 7158066364012550996100) (lf 963864884700430380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 1130533261996294212) (lf 61026049810471) (lf 61026049810471)) (lf 9224371956932425629850) (lf 3252619)) (node (node (lf 11610988683) (lf 140747891343368) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 78068547059726) (lf 135802102669479) (lf 135802102669479)) (lf 16040927463) (lf 94568939356204)) (node (node (lf 13745439023113) (lf 882790749048438804) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091061) (lf 9003083065844430651448) (lf 16980091061) (lf 16980091061)) (lf 7986667575) (lf 954846689523990552)) (node (node (lf 6641602578041397330052) (lf 1071946881670430756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259970569) (lf 3227941) (lf 16912449608))) (node (node (node (lf 11074117765) (lf 963869282075770932) (lf 11074117765) (lf 11074117765)) (node (lf 167130062790700) (lf 1130537660177088582) (lf 167130062790700) (lf 167130062790700)) (lf 778271) (lf 3506559)) (node (node (lf 1171593) (lf 1130504670935449612) (lf 1171593) (lf 1171593)) (node (lf 35737953542169) (lf 1107967979624464406) (lf 35737953542169) (lf 35737953542169)) (lf 16040960235) (lf 1135006073083625524)) (node (node (lf 101715094462613) (lf 137998776008726) (lf 101715094462613) (lf 101715094462613)) (lf 12819292335) (lf 7852597305) (lf 10603986974)) (node (node (lf 6715398561535624495238) (lf 1130531060959739942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16309182611) (lf 3391797) (lf 774711505488019486))) (node (node (node (lf 4765048839) (lf 16844718107) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 1099008061853302892) (lf 64325255864341) (lf 64325255864341)) (lf 1925283) (lf 11678277678)) (node (node (lf 117110136316053) (lf 140754333827084) (lf 117110136316053) (lf 117110136316053)) (node (lf 833265998702641304) (lf 1062950674377408544) (lf 833265998702641304) (lf 833265998702641304)) (lf 131407344877742) (lf 10201186328)) (node (node (lf 86441664369572614550798358) (lf 137999849668640) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620231151800) (lf 9335178535360133824700) (lf 117659287601196)) (node (node (lf 1044928033423917192) (lf 138001997414448) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135804116066455) (lf 3195205) (lf 94569274867756)))) (node (node (node (node (lf 286731) (lf 783720898397323308) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 1071957876786708536) (lf 130303739076749) (lf 130303739076749)) (lf 12765570287955020955674) (lf 3514795)) (node (node (lf 10268778629) (lf 891797947497889800) (lf 10268778629) (lf 10268778629)) (node (lf 31339772796951) (lf 7305793433487435923464) (lf 31339772796951) (lf 31339772796951)) (lf 16443547845) (lf 95668787241006)) (node (node (lf 118209782161559) (lf 1130538755930636302) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 9076861025044543668262) (lf 2056347) (lf 2056347)) (lf 134706483601589) (lf 783709903146827800)) (node (node (lf 10773348927599370608674) (lf 90170355744804) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 98531217821735768159698950) (lf 3293453) (lf 138550679928886))) (node (node (node (lf 2483101701) (lf 819750794927980590) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 1130537660042870852) (lf 131404458746023) (lf 131404458746023)) (lf 6241820749) (lf 3219847)) (node (node (lf 43433863667727) (lf 1130484879725854732) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 1107966880112705556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577847527) (lf 1135001675037114412)) (node (node (lf 31337759301641) (lf 1044920335634071572) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 9076861041537218084932) (lf 4362592303) (lf 4362592303)) (lf 135805928259766) (lf 954846689524039704)) (node (node (lf 8412526040113556504708) (lf 1107975678689460260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 59928551661581) (lf 3227943) (lf 786508))) (node (node (node (lf 13221798021) (lf 100060793208886) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 140754334302278) (lf 12282405043) (lf 12282405043)) (lf 942181) (lf 774708756306296856)) (node (node (lf 1543675923) (lf 1130512367516958732) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1062939679260966944) (lf 106115288719541) (lf 106115288719541)) (lf 13429720636300764741676) (lf 100066497658934)) (node (node (lf 84122707067016) (lf 891797948437413910) (lf 84122707067016) (lf 84122707067016)) (lf 35738356228145) (lf 2072827) (lf 1376328)) (node (node (lf 101716168335525) (lf 1130534359494672422) (lf 101716168335525) (lf 101716168335525)) (lf 64327135043605) (lf 3424567) (lf 6420241643651337650206))) (node (node (node (lf 13355786375) (lf 698139315229851656) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 1130538762238869612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315726437) (lf 12886237248)) (node (node (lf 954862087250813074) (lf 747682759824424974) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516147) (lf 1107994367903711264) (lf 516147) (lf 516147)) (lf 17248936169) (lf 6346391613663047041048)) (node (node (lf 999886538786652302) (lf 138001057775648) (lf 999886538786652302) (lf 999886538786652302)) (lf 565315) (lf 1720439936224313406) (lf 11677532206)) (node (node (lf 3154485291) (lf 138004547862576) (lf 3154485291) (lf 3154485291)) (lf 1108003719927611542) (lf 3162439) (lf 95668786544686)))) (node (node (node (node (lf 1335429) (lf 810742497369554988) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 1130538758749208632) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1810587) (lf 3211625)) (node (node (lf 756688309476966532) (lf 1062934733338279944) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 65424633258007) (lf 1153055654153191432) (lf 65424633258007) (lf 65424633258007)) (lf 7449944167) (lf 138549740724348)) (node (node (lf 100615985488007) (lf 738675560972320788) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 1098979471933243440) (lf 8389140541) (lf 8389140541)) (lf 1135041812513980596) (lf 819738700300075032)) (node (node (lf 99517413531813) (lf 882795697320525860) (lf 99517413531813) (lf 99517413531813)) (lf 4899528773) (lf 3277077) (lf 116561118134336))) (node (node (node (lf 4630618117) (lf 7896071250339426730030) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 140754334285892) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1826911) (lf 3441021)) (node (node (lf 10671480971) (lf 137998104789004) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 140747420860436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781927) (lf 107214061240366)) (node (node (lf 2214797333) (lf 1071941933398343700) (lf 2214797333) (lf 2214797333)) (node (lf 4228309023) (lf 9076897092324469669996) (lf 4228309023) (lf 4228309023)) (lf 1112522164304265398) (lf 95668115193886)) (node (node (lf 10847144907794593103878) (lf 91269867372582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 61029271330887) (lf 3391789) (lf 786510))) (node (node (node (lf 1543577607) (lf 963870382258569270) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 1130534363923857512) (lf 16308953267) (lf 16308953267)) (lf 1990885) (lf 954852741401444376)) (node (node (lf 29138736029715) (lf 1130533258238197772) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719513) (lf 1062940778772611104) (lf 106115288719513) (lf 106115288719513)) (lf 15906676909) (lf 86871619387416)) (node (node (lf 101165338624136) (lf 1062934734277804054) (lf 101165338624136) (lf 101165338624136)) (lf 11806208975238779568160) (lf 1711436585663037532) (lf 16912810108)) (node (node (lf 128105521160359) (lf 1130538757541249062) (lf 128105521160359) (lf 128105521160359)) (lf 1098999269653364884) (lf 3522875) (lf 819742000042917918))) (node (node (node (lf 11208417415) (lf 85221278220296) (lf 11208417415) (lf 11208417415)) (node (lf 134702859493557) (lf 1130537662861443182) (lf 134702859493557) (lf 134702859493557)) (lf 7315693637) (lf 1335374)) (node (node (lf 30238650343447) (lf 1130504671069667342) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1108016358136594464) (lf 1548467) (lf 1548467)) (lf 1941737) (lf 711652309242986520)) (node (node (lf 35736342749209) (lf 138001997414432) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 3260675) (lf 117659421818926)) (node (node (lf 11745452171) (lf 138005084799024) (lf 11745452171) (lf 11745452171)) (lf 6510272585) (lf 3342663) (lf 864791195288076342)))) (node (node (node (node (lf 1597575) (lf 94563100852268) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 1130512371275055172) (lf 26941189316623) (lf 26941189316623)) (lf 2056403) (lf 3244397)) (node (node (lf 7453250302387237781643) (lf 1098963530357309448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104703966975552176150) (lf 9002749775282748817420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7449927719) (lf 810742501865848876)) (node (node (lf 6715326495144419672198) (lf 85222083657748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 1108019656671526960) (lf 12953559221) (lf 12953559221)) (lf 2023543) (lf 864774696439644184)) (node (node (lf 125906229469349) (lf 1044925283906158628) (lf 125906229469349) (lf 125906229469349)) (lf 4899528713) (lf 3473695) (lf 639048))) (node (node (node (lf 10000343173) (lf 963865983540903982) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622125) (lf 1130533262130511942) (lf 35737416622125) (lf 35737416622125)) (lf 6376054863) (lf 3383707)) (node (node (lf 11745353871) (lf 1130494775330652172) (lf 11745353871) (lf 11745353871)) (node (lf 3825655861) (lf 9076861015148939018260) (lf 3825655861) (lf 3825655861)) (lf 15638257833) (lf 1135014320159031342)) (node (node (lf 2214797321) (lf 738675561106538518) (lf 2214797321) (lf 2214797321)) (node (lf 516127) (lf 1153055660998295662) (lf 516127) (lf 516127)) (lf 974953) (lf 10603823134)) (node (node (lf 127005338443943) (lf 1130511269750145062) (lf 127005338443943) (lf 127005338443943)) (lf 14430150867) (lf 3244337) (lf 138552693194836))) (node (node (node (lf 2617368583) (lf 5235114056) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 1130538761970434152) (lf 31339638579237) (lf 31339638579237)) (lf 1990887) (lf 1376419)) (node (node (lf 117108257235091) (lf 1130537656284774412) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973658265) (lf 129749620228128) (lf 101716973658265) (lf 101716973658265)) (lf 1957999) (lf 100065759117336)) (node (node (lf 1269907) (lf 1130538756467507222) (lf 1269907) (lf 1269907)) (lf 141300197744825) (lf 141304224719085) (lf 11543314476)) (node (node (lf 128104447385737) (lf 138001057775664) (lf 128104447385737) (lf 128104447385737)) (lf 7986667591) (lf 3506497) (lf 783720904437121068))) (node (node (node (lf 1188963496369373188) (lf 747682759421771784) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322458773) (lf 140754334629998) (lf 134702322458773) (lf 134702322458773)) (lf 6778560549) (lf 1597536)) (node (node (lf 87421443301523) (lf 1130512367651176462) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 1098968476816900132) (lf 1564851) (lf 1564851)) (lf 16577896691) (lf 6420241640352802766872)) (node (node (lf 303139) (lf 130852286480416) (lf 303139) (lf 303139)) (lf 116561454579844) (lf 3547567) (lf 12080218164)) (node (node (lf 26941055131661) (lf 882806692436803640) (lf 26941055131661) (lf 26941055131661)) (lf 794709) (lf 3408207) (lf 105564391145536))))) (node (node (node (node (node (lf 90117) (lf 138549740404812) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1130531062167699512) (lf 59926403915789) (lf 59926403915789)) (lf 598041) (lf 3375457)) (node (node (lf 10268778631) (lf 1130504670667014152) (lf 10268778631) (lf 10268778631)) (node (lf 9002857884217955877012) (lf 1107960283042938888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443613413) (lf 1134996726899245086)) (node (node (lf 118208171548823) (lf 1130534357884059662) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 9076861023945032040484) (lf 2056371) (lf 2056371)) (lf 8389566517) (lf 774702705234247704)) (node (node (lf 1466531) (lf 17181925408) (lf 1466531) (lf 1466531)) (lf 43435608825863) (lf 3326217) (lf 116560447045686))) (node (node (node (lf 1089541) (lf 810743596881182766) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 1071964473856475204) (lf 34637770711055) (lf 34637770711055)) (lf 6510321749) (lf 3424633)) (node (node (lf 11610988677) (lf 140754333794312) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 1062927584633028622) (lf 135802102669463) (lf 135802102669463)) (lf 16577798375) (lf 107213927055404)) (node (node (lf 1677910037) (lf 1130511268542185492) (lf 1677910037) (lf 1677910037)) (node (lf 16980091053) (lf 9076897063737167347768) (lf 16980091053) (lf 16980091053)) (lf 7986667575) (lf 83569326751768)) (node (node (lf 8412526040113757855906) (lf 1130534359360454692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7047028745) (lf 3309861) (lf 639052))) (node (node (node (lf 13221601413) (lf 98962489589812) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1107994370387132486) (lf 1466419) (lf 1466419)) (lf 14967038111) (lf 3539327)) (node (node (lf 1155209) (lf 882790748511567884) (lf 1155209) (lf 1155209)) (node (lf 4362543157) (lf 9076861016248450646038) (lf 4362543157) (lf 4362543157)) (lf 1941613) (lf 107214598111286)) (node (node (lf 101715094462601) (lf 1130504671606538262) (lf 101715094462601) (lf 101715094462601)) (lf 12819292319) (lf 958521) (lf 138549069316126)) (node (node (lf 8486285992611741450374) (lf 1062940781927301158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 3424565) (lf 783718704742776862))) (node (node (node (lf 9597689991) (lf 698134917183275016) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 1130537662727225452) (lf 64324987297813) (lf 64324987297813)) (lf 1990819) (lf 13087653934)) (node (node (lf 117110136283269) (lf 698140415144149006) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845361676440) (lf 1107986671322202144) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040960233) (lf 117657945423896)) (node (node (lf 86441664369572614550798350) (lf 10402267168) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140750441922748) (lf 210014640652350) (lf 11543511084)) (node (node (lf 8560118005452542083208) (lf 127553751547952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1108007568553951430) (lf 3227973) (lf 94569274900524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742495758942252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1130534360702631992) (lf 846771849111306380) (lf 846771849111306380)) (lf 1827037) (lf 3539297)) (node (node (lf 11342520453) (lf 1130512367248523272) (lf 11342520453) (lf 11342520453)) (node (lf 31339772698647) (lf 8560172030501967134728) (lf 31339772698647) (lf 31339772698647)) (lf 16443547813) (lf 98967322124340)) (node (node (lf 100615985488019) (lf 140754333843470) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 9076897053841562697766) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 139104664461493) (lf 783709903281045528)) (node (node (lf 10773348923200854310916) (lf 137999715532836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 117661100425350) (lf 3162383) (lf 12885491776))) (node (node (node (lf 4630585349) (lf 7896026214343152943150) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1107993270875504708) (lf 131403384938639) (lf 131403384938639)) (lf 8389369941) (lf 3375485)) (node (node (lf 9961593105863866925062) (lf 698140415009931276) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925142) (lf 140747420729364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911047) (lf 810743601377476654)) (node (node (lf 1677910025) (lf 1130531059751780372) (lf 1677910025) (lf 1677910025)) (node (lf 4362592287) (lf 9076861042636729712710) (lf 4362592287) (lf 4362592287)) (lf 135805928128694) (lf 1134990677303214104)) (node (node (lf 1368103) (lf 1130538757407031332) (lf 1368103) (lf 1368103)) (lf 12249052438445024641036) (lf 3309863) (lf 16912449612))) (node (node (node (lf 7231862348606289805445) (lf 963870381587365942) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 1062977065811017832) (lf 12148170899) (lf 12148170899)) (lf 827459) (lf 810737553325326360)) (node (node (lf 10134659219) (lf 1044920335097200652) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974313) (lf 1107975676205760544) (lf 101717107974313) (lf 101717107974313)) (lf 16980484331) (lf 1135007172595253302)) (node (node (lf 101165338640532) (lf 1130512368188047382) (lf 101165338640532) (lf 101165338640532)) (lf 35737953509409) (lf 2056435) (lf 1376332)) (node (node (lf 92919941079177) (lf 1098969578946330662) (lf 92919941079177) (lf 92919941079177)) (lf 134704470204565) (lf 3359035) (lf 774706003769131038))) (node (node (node (lf 10134610055) (lf 1130484879457419272) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 140753327317100) (lf 101716973740197) (lf 101716973740197)) (lf 7852597349) (lf 1597512)) (node (node (lf 7822230218758660702340) (lf 1130494775464869902) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 1108013059601661984) (lf 417835) (lf 417835)) (lf 1958121) (lf 6641539518842936737816)) (node (node (lf 999903581552459926) (lf 107762541953056) (lf 999903581552459926) (lf 999903581552459926)) (lf 581699) (lf 17249050817) (lf 11677564974)) (node (node (lf 11745468587) (lf 130852286480432) (lf 11745468587) (lf 11745468587)) (lf 1108007568553853078) (lf 3211591) (lf 819754099502661684)))) (node (node (node (node (lf 1138823) (lf 819749695013699628) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 140749837656120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1827027) (lf 3309929)) (node (node (lf 1006739467) (lf 1130533257969762312) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 828739301008474124) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 783720904101576748)) (node (node (lf 118208171532423) (lf 1130493676355878932) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 1099008059235991600) (lf 4094074925) (lf 4094074925)) (lf 1135041812513849524) (lf 819738701508034584)) (node (node (lf 95119098552453) (lf 1130511269615927332) (lf 95119098552453) (lf 95119098552453)) (lf 57729259987013) (lf 3359007) (lf 117660629778496))) (node (node (node (lf 2483200005) (lf 95662746697774) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 1044943975603830854) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510338127) (lf 3506557)) (node (node (lf 11745222795) (lf 738675560435449868) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 8707691946493453205524) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 107214061273134)) (node (node (lf 31337759285257) (lf 1130534358286712852) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 1153055660864077932) (lf 516151) (lf 516151)) (lf 7986913385) (lf 100066161770526)) (node (node (lf 10847144912192639614982) (lf 137999849750566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 61028197523471) (lf 3457327) (lf 16912449614))) (node (node (node (lf 2617319431) (lf 9298122883533751631926) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 1099005862830047336) (lf 16308920467) (lf 16308920467)) (lf 1876163) (lf 954870333587488792)) (node (node (lf 46732801155093) (lf 1071941932861472780) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107875993) (lf 1071947978161569824) (lf 101717107875993) (lf 101717107875993)) (lf 16980484269) (lf 94568200896536)) (node (node (lf 1269787) (lf 1071941933532561430) (lf 1269787) (lf 1269787)) (lf 11806208975238779502624) (lf 1711436585663037500) (lf 95669054717996)) (node (node (lf 128104447402121) (lf 140748629696550) (lf 128104447402121) (lf 128104447402121)) (lf 1098995421161226388) (lf 3350935) (lf 1134993975838081054))) (node (node (node (lf 13355901063) (lf 137997836353544) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 1108016360619688046) (lf 101716973625493) (lf 101716973625493)) (lf 7315693605) (lf 14228414548)) (node (node (lf 47830836387863) (lf 882790748645785614) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1108019656671526944) (lf 1548459) (lf 1548459)) (lf 2105581) (lf 9297870665461944008728)) (node (node (lf 53328528793625) (lf 127553751547936) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 3293443) (lf 11677728814)) (node (node (lf 15772016811) (lf 135250333057072) (lf 15772016811) (lf 15772016811)) (lf 794711) (lf 3391821) (lf 100066833006646)))) (node (node (node (node (lf 1204363) (lf 94563235102764) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 1044942876092203076) (lf 61026184060967) (lf 61026184060967)) (lf 1728667) (lf 3309933)) (node (node (lf 1155085) (lf 1130537656016338952) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1098955282677366796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7986798663) (lf 819749701120606252)) (node (node (lf 7896026202252887867526) (lf 137998641790996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 140753863868464) (lf 12953559213) (lf 12953559213)) (lf 974963) (lf 864774696573861912)) (node (node (lf 99517413499013) (lf 1130531060825522212) (lf 99517413499013) (lf 99517413499013)) (lf 57729259986953) (lf 3490079) (lf 14227767368))) (node (node (node (lf 11074084997) (lf 963865984212058158) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474381430828) (lf 1071965573368102982) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 778327) (lf 3408255)) (node (node (lf 783713206178758790) (lf 85221546786828) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 891795194289324054) (lf 35737953558553) (lf 35737953558553)) (lf 15638241449) (lf 819754099167117364)) (node (node (lf 3825475609) (lf 747682760361295894) (lf 3825475609) (lf 3825475609)) (node (lf 12953575607) (lf 1153056760509939822) (lf 12953575607) (lf 12953575607)) (lf 7986815033) (lf 10603839518)) (node (node (lf 100616656707719) (lf 891803996086911014) (lf 100616656707719) (lf 100616656707719)) (lf 14295916691) (lf 3309873) (lf 14362083414))) (node (node (node (lf 4764852231) (lf 138546787237960) (lf 4764852231) (lf 4764852231)) (node (lf 29140480991253) (lf 140754334580840) (lf 29140480991253) (lf 29140480991253)) (lf 1892547) (lf 1597608)) (node (node (lf 117110136283283) (lf 1107970729880502284) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288604825) (lf 130849266073632) (lf 106115288604825) (lf 106115288604825)) (lf 7449731119) (lf 105563317338136)) (node (node (lf 1269899) (lf 140754333909014) (lf 1269899) (lf 1269899)) (lf 141300197728441) (lf 9445872513900345131196) (lf 11543347244)) (node (node (lf 128105521160329) (lf 107762541953072) (lf 128105521160329) (lf 128105521160329)) (lf 5839052823) (lf 3522881) (lf 810742502201393196))) (node (node (node (lf 1188989884648439812) (lf 1130494775062216712) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 140753864188020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906709733) (lf 16912769148)) (node (node (lf 100615582834835) (lf 1044920335231418382) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 8707691955289546227748) (lf 1564843) (lf 1564843)) (lf 16577880275) (lf 7084324427007554584600)) (node (node (lf 319523) (lf 138004682096672) (lf 319523) (lf 319523)) (lf 125357547602052) (lf 3178761) (lf 12080234548)) (node (node (lf 59926672416811) (lf 1130511270958104632) (lf 59926672416811) (lf 59926672416811)) (lf 696393) (lf 3457359) (lf 954868685393788992))))) (node (node (node (node (node (lf 90119) (lf 7084333445201925619756) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651596) (lf 1062950677531951160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 761883) (lf 3408225)) (node (node (lf 11342520455) (lf 882790748243132424) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424645268) (lf 1153011673687425032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906676933) (lf 94569275613228)) (node (node (lf 100615582834823) (lf 1098963530759962638) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 1153055656032239652) (lf 1400987) (lf 1400987)) (lf 7852433461) (lf 9297933715856727310360)) (node (node (lf 1351717) (lf 747687708499165220) (lf 1351717) (lf 1351717)) (lf 98531217785703672605851654) (lf 3178765) (lf 117659958689846))) (node (node (node (lf 872488965) (lf 7084369475098456277038) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1130534361507938372) (lf 61026049777679) (lf 61026049777679)) (lf 6510321741) (lf 3449251)) (node (node (lf 94567463469188) (lf 698136016963354636) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968320663) (lf 1107963581577822222) (lf 135801968320663) (lf 135801968320663)) (lf 15638257863) (lf 107213927071788)) (node (node (lf 18143619768329) (lf 891797948303196180) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1153056756886061112) (lf 1564735) (lf 1564735)) (lf 135805189939383) (lf 83568118824984)) (node (node (lf 8412490009117514285188) (lf 1098968479434702884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5302231115) (lf 3162407) (lf 14227767372))) (node (node (node (lf 11074183301) (lf 7896071254737473241142) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1130538759688732742) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348640) (lf 10939990040)) (node (node (lf 9530605704) (lf 1130511268005314572) (lf 9530605704) (lf 9530605704)) (node (lf 3825639449) (lf 90163174998048) (lf 3825639449) (lf 3825639449)) (lf 68726792233005) (lf 100066497511478)) (node (node (lf 101715094446217) (lf 882790749182656534) (lf 101715094446217) (lf 101715094446217)) (lf 12819226783) (lf 860217) (lf 11544100908)) (node (node (lf 8486322021408760414342) (lf 1130533259983028262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7852433477) (lf 3359031) (lf 819747501761806366))) (node (node (node (lf 10134560903) (lf 1130480481410842632) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 1108015258624950299) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8929278100447367282850) (lf 12080930868)) (node (node (lf 810731505810817156) (lf 1130485979371716622) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516157) (lf 140749836845088) (lf 516157) (lf 516157)) (lf 17248936173) (lf 10201333784)) (node (node (lf 86441664369572064459407374) (lf 16844718112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140750441922744) (lf 210014640521278) (lf 138550008840236)) (node (node (lf 1044936279962468488) (lf 138004279394352) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 999917328870719638) (lf 3293509) (lf 819750800967778350)))) (node (node (node (node (lf 1106053) (lf 810742496027377708) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 1098979474550980664) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810643) (lf 3342691)) (node (node (lf 92919001325701) (lf 1044920334828765192) (lf 92919001325701) (lf 92919001325701)) (node (lf 65424767508519) (lf 8560181037701221892104) (lf 65424767508519) (lf 65424767508519)) (lf 15369543845) (lf 100066833752118)) (node (node (lf 118208171532435) (lf 698140415546802196) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 1153055656166457382) (lf 4362575925) (lf 4362575925)) (lf 139104664330421) (lf 810731502253277208)) (node (node (lf 10773348927598900822020) (lf 828752501791981604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 126457193447558) (lf 3244303) (lf 12885524544))) (node (node (node (lf 1409392645) (lf 819750796135940142) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 1130538759554515012) (lf 855780147877691534) (lf 855780147877691534)) (lf 8389369933) (lf 3391869)) (node (node (lf 9961593105864873598986) (lf 1130485979237498892) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076626847213796245654) (lf 8707601874500905631764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911015) (lf 819750800632234030)) (node (node (lf 18143619751945) (lf 1062934734143586324) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 9076861061328427384936) (lf 532543) (lf 532543)) (lf 1112522164304265398) (lf 954846690329395224)) (node (node (lf 10846928735012479320070) (lf 140748495478820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12249124504285601153036) (lf 3326247) (lf 14227767374))) (node (node (node (lf 1105927) (lf 1135007169977581622) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 1130533264412213352) (lf 16308936883) (lf 16308936883)) (lf 106994141370981130044981282) (lf 819744752580083736)) (node (node (lf 7748434236364146507923) (lf 1130531059214909452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 140748494503968) (lf 101717107974297) (lf 101717107974297)) (lf 15906726061) (lf 117660831105096)) (node (node (lf 828746454143238280) (lf 1044920335768289302) (lf 828746454143238280) (lf 828746454143238280)) (lf 96716463925156082222497824) (lf 2056427) (lf 14362673238)) (node (node (lf 128104447402149) (lf 1130537658029604902) (lf 128104447402149) (lf 128104447402149)) (lf 1098999269653364932) (lf 3391803) (lf 783713201815928862))) (node (node (node (lf 11208351879) (lf 698140414741495816) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 140754334613612) (lf 134702591025331) (lf 134702591025331)) (lf 7047258181) (lf 1335372)) (node (node (lf 954862087250813060) (lf 85221681004558) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11584834534455200006170) (lf 1099008059235991584) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 2105583) (lf 711652308840333336)) (node (node (lf 999903581552459918) (lf 138001863180320) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 17249042624) (lf 11677581358)) (node (node (lf 11611234443) (lf 138004682096688) (lf 11611234443) (lf 11611234443)) (lf 9076798001593970114710) (lf 3227975) (lf 864790095776448564)))) (node (node (node (node (lf 1204359) (lf 819749695282135084) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 140754334187576) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056415) (lf 3342697)) (node (node (lf 2885804043) (lf 1071941932593037320) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855654) (lf 1062926485121400844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047274535) (lf 783720897659125804)) (node (node (lf 118209782210711) (lf 747682760227078164) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1108015258624950320) (lf 8389107765) (lf 8389107765)) (lf 1103514964915290292) (lf 9297978751853001097240)) (node (node (lf 125905692598437) (lf 891802896575283236) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 3408159) (lf 12885688384))) (node (node (node (lf 4630683653) (lf 954858784151896110) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 1130531063107223622) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 794719) (lf 3539325)) (node (node (lf 10671480967) (lf 1130493675819008012) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558581) (lf 9076626827968315326484) (lf 35737953558581) (lf 35737953558581)) (lf 1908841) (lf 107214061289518)) (node (node (lf 1677893641) (lf 1130537656821645332) (lf 1677893641) (lf 1677893641)) (node (lf 4228243487) (lf 1153056760375722092) (lf 4228243487) (lf 4228243487)) (lf 974965) (lf 105563719991326)) (node (node (lf 100617059377319) (lf 1130504672680280102) (lf 100617059377319) (lf 100617059377319)) (lf 12322920488879339945998) (lf 3178801) (lf 117661971955796))) (node (node (node (lf 4764803079) (lf 963875879145537600) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 1130537662458789992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1876131) (lf 1134996726496591896)) (node (node (lf 83418980840614172431630340) (lf 1130534357749841932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703145) (lf 1107976775717404704) (lf 106115288703145) (lf 106115288703145)) (lf 139104127590573) (lf 95667712540696)) (node (node (lf 253979) (lf 1130534358420930582) (lf 253979) (lf 253979)) (lf 11806208975238511067168) (lf 1711436585662906428) (lf 100067101294636)) (node (node (lf 101716168319113) (lf 140754334040102) (lf 101716168319113) (lf 101716168319113)) (lf 1098999269653250196) (lf 3375425) (lf 963857187447881758))) (node (node (node (lf 13356032135) (lf 738675560167014408) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 1130538762373087342) (lf 134702591025317) (lf 134702591025317)) (lf 7852564549) (lf 14362632278)) (node (node (lf 47832447000599) (lf 1130511268139532302) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 140753863868448) (lf 1548443) (lf 1548443)) (lf 2105577) (lf 783718704340123672)) (node (node (lf 53330676293663) (lf 138004279394336) (lf 53330676293663) (lf 53330676293663)) (lf 97926681079912863791333380) (lf 3449251) (lf 105565196386356)) (node (node (lf 1417261) (lf 138005219033136) (lf 1417261) (lf 1417261)) (lf 712777) (lf 3457357) (lf 963870387090407478)))) (node (node (node (node (lf 1335435) (lf 1135001672419475500) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 1130531062973005892) (lf 61026184060943) (lf 61026184060943)) (lf 2056395) (lf 3285391)) (node (node (lf 1206988890263601156) (lf 1107970729612066824) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101717107957911) (lf 9076861010750892507148) (lf 101717107957911) (lf 101717107957911)) (lf 7986798631) (lf 878307491996762156)) (node (node (lf 1253401) (lf 828747553519894548) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 9003074058645175894072) (lf 16980123837) (lf 16980123837)) (lf 974935) (lf 864774697781821464)) (node (node (lf 125906229502117) (lf 1062939682415673380) (lf 125906229502117) (lf 125906229502117)) (lf 7047028805) (lf 3178789) (lf 14362001480))) (node (node (node (lf 13221568645) (lf 819754094670823476) (lf 13221568645) (lf 13221568645)) (node (lf 167129056133164) (lf 1130534361642156102) (lf 167129056133164) (lf 167129056133164)) (lf 778319) (lf 3441023)) (node (node (lf 9597722761) (lf 137998104920076) (lf 9597722761) (lf 9597722761)) (node (lf 4362543159) (lf 1107967979624333334) (lf 4362543159) (lf 4362543159)) (lf 128108541542568) (lf 98966985883700)) (node (node (lf 3825410057) (lf 1130494776001740822) (lf 3825410057) (lf 3825410057)) (node (lf 12953575599) (lf 1153056760912593012) (lf 12953575599) (lf 12953575599)) (lf 974905) (lf 116558836432926)) (node (node (lf 100617059360903) (lf 1130512369261789222) (lf 100617059360903) (lf 100617059360903)) (lf 16309215443) (lf 3195187) (lf 138552827412566))) (node (node (node (lf 2617434119) (lf 116553870327884) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 1071986464089030764) (lf 31339638464533) (lf 31339638464533)) (lf 1892515) (lf 11544059948)) (node (node (lf 99516071190661) (lf 1130538755796418572) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992488) (lf 135247849455648) (lf 864792845495992488) (lf 864792845495992488)) (lf 16040943791) (lf 10201137176)) (node (node (lf 1302559) (lf 90170355646496) (lf 1302559) (lf 1302559)) (lf 106115624304824) (lf 9445872513900345000124) (lf 11543363628)) (node (node (lf 828755251310133384) (lf 138001863180336) (lf 828755251310133384) (lf 828755251310133384)) (lf 7986667543) (lf 3547567) (lf 819749701456150572))) (node (node (node (lf 9740205143286557491204) (lf 85221278351368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759972) (lf 140754334679156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443580645) (lf 92369916772382)) (node (node (lf 118207768879251) (lf 1130531059349127182) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 9002839860469435924516) (lf 1564827) (lf 1564827)) (lf 9224480056519836713138) (lf 774702703623634968)) (node (node (lf 1351843) (lf 135250333057056) (lf 1351843) (lf 1351843)) (lf 1026937276495052932) (lf 3211529) (lf 117659824472116)) (node (node (lf 26941055082509) (lf 891813891691561016) (lf 26941055082509) (lf 26941055082509)) (lf 696345) (lf 3391835) (lf 11274928200))))) (node (node (node (node (node (lf 155659) (lf 783720898263105580) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 1130533261190987832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 778267) (lf 3490145)) (node (node (lf 92919001325703) (lf 1130511267736879112) (lf 92919001325703) (lf 92919001325703)) (node (lf 1499191) (lf 140746615554056) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 107213927809068)) (node (node (lf 118207768879239) (lf 1107970730014720014) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 9002839861568947552294) (lf 2056363) (lf 2056363)) (lf 139104664576181) (lf 7084333434206809341976)) (node (node (lf 10773132750418740527108) (lf 1130494776941264932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98531217821732469624815622) (lf 3244301) (lf 12214599734))) (node (node (node (lf 1409359877) (lf 819750794525327406) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 1098986071620747332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8389402717) (lf 3187075)) (node (node (lf 1171471) (lf 698139315498287116) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9076861011850404134926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257831) (lf 94568939520044)) (node (node (lf 2214797335) (lf 1130512368053829652) (lf 2214797335) (lf 2214797335)) (node (lf 4362592311) (lf 8560181070686570725444) (lf 4362592311) (lf 4362592311)) (lf 135805928259798) (lf 1134990677303197720)) (node (node (lf 8412526037914533249156) (lf 1130537657895387172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 42336231399437) (lf 3211559) (lf 14362001484))) (node (node (node (lf 13221666949) (lf 864791190456238134) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 140750777180230) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 843877) (lf 92369916723224)) (node (node (lf 1204243) (lf 891797947766325260) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 828752495148040224) (lf 4362543129) (lf 4362543129)) (lf 13429788191944845590572) (lf 963877534855512118)) (node (node (lf 828746454143238280) (lf 1130511268676403222) (lf 828746454143238280) (lf 828746454143238280)) (lf 1581121) (lf 1693418338862825528) (lf 11678318638)) (node (node (lf 8486322024707295297670) (lf 1071947981182058534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5704818709) (lf 3408183) (lf 92369580523550))) (node (node (node (lf 11208302727) (lf 698136016694919176) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 1108015261108060268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1876069) (lf 12215148598)) (node (node (lf 954846693886673028) (lf 738675560569667598) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 499763) (lf 1107993268392067104) (lf 499763) (lf 499763)) (lf 1958125) (lf 138548666662936)) (node (node (lf 855771350710796430) (lf 101165472088096) (lf 855771350710796430) (lf 855771350710796430)) (lf 140750441906360) (lf 210014103650366) (lf 98967723868206)) (node (node (lf 1044936279962452104) (lf 129752774836272) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1108007568553951382) (lf 3342661) (lf 95668786495534)))) (node (node (node (node (lf 1204357) (lf 7896017206044386557996) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1130537659237564472) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056413) (lf 3178857)) (node (node (lf 11342651529) (lf 1130531058946473992) (lf 11342651529) (lf 11342651529)) (node (lf 65424767508503) (lf 9076861008551869251592) (lf 65424767508503) (lf 65424767508503)) (lf 1892455) (lf 116561320149076)) (node (node (lf 118209782145171) (lf 85222083526676) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 1071957873766367280) (lf 4362575917) (lf 4362575917)) (lf 1135041812513980628) (lf 7084369463003828371480)) (node (node (lf 88255274414894044026257412) (lf 1130504672546062372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1035945575395639430) (lf 3195157) (lf 12885540928))) (node (node (node (lf 2483134469) (lf 864786790799114286) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 140750642962500) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16980353237) (lf 3416479)) (node (node (lf 9961593105864873598982) (lf 85221546655756) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361651826838) (lf 1153011674492731412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 95668450951214)) (node (node (lf 31338296188949) (lf 1130533258775068692) (lf 31338296188949) (lf 31338296188949)) (node (lf 4228309039) (lf 9076870070726705397868) (lf 4228309039) (lf 4228309039)) (lf 135805122822326) (lf 94568603549726)) (node (node (lf 10847144912193109418018) (lf 140754334023716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 61028197556295) (lf 3375405) (lf 14362001486))) (node (node (node (lf 1006706695) (lf 100060793241654) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 1071984265065775208) (lf 12282388627) (lf 12282388627)) (lf 1892581) (lf 107212584845336)) (node (node (lf 1220629) (lf 1062934733606715404) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 91262686642208) (lf 106115288719529) (lf 106115288719529)) (lf 16980484325) (lf 1135023665269669972)) (node (node (lf 101165338640520) (lf 1130531059885998102) (lf 101165338640520) (lf 101165338640520)) (lf 11806208975238779568176) (lf 2072701) (lf 1376352)) (node (node (lf 101716168335497) (lf 1107976778201088038) (lf 101716168335497) (lf 101716168335497)) (lf 990909030104334484) (lf 3440955) (lf 810734800788160542))) (node (node (node (lf 13355835527) (lf 1130485978969063432) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 1099009161364930670) (lf 134702322573477) (lf 134702322573477)) (lf 7047258149) (lf 1597516)) (node (node (lf 1237015) (lf 137998239137806) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1108015258624950304) (lf 1564861) (lf 1564861)) (lf 17248919785) (lf 711652309108768792)) (node (node (lf 8191210140077751713934) (lf 108862053597216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630403) (lf 3162371) (lf 116559910174766)) (node (node (lf 15772000427) (lf 134150821412912) (lf 15772000427) (lf 15772000427)) (lf 712789) (lf 3293511) (lf 98967321378868)))) (node (node (node (node (lf 1335431) (lf 819749696624312364) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 891820488761327684) (lf 1433647) (lf 1433647)) (lf 1826971) (lf 3195245)) (node (node (lf 9597722763) (lf 1130534357481406472) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1107962482066194444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449927751) (lf 878297596391964716)) (node (node (lf 118209782145159) (lf 1130494775867523092) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 1108016358136594480) (lf 8389107757) (lf 8389107757)) (lf 1135041811574325428) (lf 864774696171208728)) (node (node (lf 99517145063557) (lf 1130512369127571492) (lf 99517145063557) (lf 99517145063557)) (lf 7047028807) (lf 3440927) (lf 622664))) (node (node (node (lf 4630814725) (lf 1135002771931070510) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1062958374113345606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510338079) (lf 3359103)) (node (node (lf 11745222791) (lf 747682759690207244) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813337) (lf 9003074038853966594068) (lf 31339772813337) (lf 31339772813337)) (lf 1621353597059760200) (lf 1135002774548742190)) (node (node (lf 31338296188937) (lf 137998775877654) (lf 31338296188937) (lf 31338296188937)) (node (lf 516143) (lf 9076897093423981297774) (lf 516143) (lf 516143)) (lf 7986913337) (lf 10603790366)) (node (node (lf 96218610196615) (lf 882796796832153638) (lf 96218610196615) (lf 96218610196615)) (lf 5839167571) (lf 3211569) (lf 14227865684))) (node (node (node (lf 1543626759) (lf 963875879145553984) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1108013062084804712) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 10940039198)) (node (node (lf 99516071190675) (lf 1098963530625744908) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 101158828245024) (lf 106115288703129) (lf 106115288703129)) (lf 1135037413930598572) (lf 98966247473176)) (node (node (lf 1302683) (lf 1098963531296833558) (lf 1302683) (lf 1302683)) (lf 11806208974138999439392) (lf 1711436585126035516) (lf 105564659515436)) (node (node (lf 128105521160357) (lf 101165472088112) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 3408193) (lf 86867861684254))) (node (node (node (lf 1122313) (lf 1130493675550572552) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 140753461534830) (lf 134702591025301) (lf 134702591025301)) (lf 7852564517) (lf 1335392)) (node (node (lf 47832447049751) (lf 891797947900542990) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 140753998102560) (lf 2056381) (lf 2056381)) (lf 140753462198504) (lf 92369177870360)) (node (node (lf 53330676293657) (lf 129752774836256) (lf 53330676293657) (lf 53330676293657)) (lf 97926681115941660810297348) (lf 3482023) (lf 12080185396)) (node (node (lf 26941055131685) (lf 17181925424) (lf 26941055131685) (lf 26941055131685)) (lf 712729) (lf 3490125) (lf 100066833203254)))) (node (node (node (node (lf 1335443) (lf 94564443078700) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1062957274601717828) (lf 25841409253391) (lf 25841409253391)) (lf 1663131) (lf 3482023)) (node (node (lf 9887797121270128132100) (lf 1130538755527983112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 1153055654421626892) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 107213927022636)) (node (node (lf 18143619768341) (lf 1130504671472320532) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058221) (lf 9076861034940148318264) (lf 12685058221) (lf 12685058221)) (lf 974903) (lf 9298023787849274884120)) (node (node (lf 125905692565637) (lf 1130533259848810532) (lf 125905692565637) (lf 125905692565637)) (lf 4899512329) (lf 3195173) (lf 786504))) (node (node (node (lf 10000375941) (lf 864790090944610356) (lf 10000375941) (lf 10000375941)) (node (lf 167130062790702) (lf 1098987171132375110) (lf 167130062790702) (lf 167130062790702)) (lf 6375989279) (lf 3473791)) (node (node (lf 1171597) (lf 828747552983023628) (lf 1171597) (lf 1171597)) (node (lf 3825655833) (lf 9076545764274534137878) (lf 3825655833) (lf 3825655833)) (lf 7449976939) (lf 954862087988478004)) (node (node (lf 84122774184073) (lf 85222217875478) (lf 84122774184073) (lf 84122774184073)) (lf 12953575583) (lf 958569) (lf 117658348077086)) (node (node (lf 127005875364007) (lf 1044926383417786406) (lf 127005875364007) (lf 127005875364007)) (lf 14430134419) (lf 3375413) (lf 16912449632))) (node (node (node (lf 4764917767) (lf 117654187327566) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 1130534364192292972) (lf 64325255864357) (lf 64325255864357)) (lf 1990891) (lf 13087637548)) (node (node (lf 117108257235077) (lf 140747891376140) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495992472) (lf 17180262432) (lf 864792845495992472) (lf 864792845495992472)) (lf 16040911023) (lf 10201169944)) (node (node (lf 18144022421519) (lf 137999715434528) (lf 18144022421519) (lf 18144022421519)) (lf 1153027620231151800) (lf 9445872513899808129212) (lf 116559775957036)) (node (node (lf 1044936279962468516) (lf 108862053597232) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 65426780905495) (lf 3178821) (lf 864785697729937452))) (node (node (node (lf 1188989885655097350) (lf 137997836484616) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 9002857885867424759956) (lf 140753998405750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241477) (lf 878296495940796446)) (node (node (lf 87421443301511) (lf 1062934733740933134) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 9076626836764408348708) (lf 2056383) (lf 2056383)) (lf 2007157) (lf 774702704026288152)) (node (node (lf 1368227) (lf 138005219033120) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 3227913) (lf 12080382004)) (node (node (lf 59926672416805) (lf 1130512370469748792) (lf 59926672416805) (lf 59926672416805)) (lf 794697) (lf 3473755) (lf 116559507521608))))))
set_option maxRecDepth 524288 in
private def p20148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa120c5c47303152ed621f8bb496fb0cf45be40cd82b2033227ec54b09f9070e0bf81c2967f05d459f41a982fa06a20d3c17d034d068e0be81a2834b05f40d241c182fe07021bcc36d06f115762a4855c8ab715242ad4255830609520d0c17d034105a60ab816882df055c0b7416782ae059a2b0c5490ac10dee1b6837a973301c45cc4baf80e22eba5d2c36d1749313e07c8020842b073c61d420f841e0bcc10a4bf7873a2fda626c4af1739312e01a8bf6989301a4623c4ab173931162428c1c96d30d045b44c4380ce073c60845ad8ba616b25e5c17b04362f2a5e4cbc9096d2ece21a8bb2973305fc1528b98982305fc6084c4184ae03525fbc36908da2fda61ec36b18790dde1b48376836705ec0d94c0382f630a41128c02981b120c6064c3b82fe30ea61fc027026a01f261ec3db070d2ff60bd8bfc95eb05fc1508af498770a7c57a4c39892a301a61bc46d092212da5f0c4f909122f82608c4b1182130d625885268c2b160c30a84b6986718542c14c2b828a30aa306cbd100f111362d6844d0ba61832618c4a5071b0dbc034838c8c2f18a430b458b8c4e162a617c20108e20ea42644c2d8b4a08f2615c0390121172e31c85cb05d9301e0bd8c068b6b0f6c2da4c29892e0ecc1c245b586d6127c2da8c2785163022612c17f15e90f5609f809087a70f4c20683d48937018424d4ba18636082a2f6c4a317410df61b6837c8b6b30041c3458d815616342f645a58b6a1692611c1090a4d30862288526983f0cec15382f106b9304e25381d3182530761b6804306f5126e24d8c01010305ec04044c9897e132260dc27701d1116e22d845d00410a7614e830a98330dac14985811812300660085ee982f04240a74c1580aa126a0e2c17f0389304e23f84bc97c30f2c13b8514810312745f0407f80fe00040404c1185420712607c36900560dda5d5c1411755303627c85590a1d2f360f9830a8bc32f342f04c0b80560faa604c17b093e06ca5d7c4a7175d2f4e0bd812905162f4c03f4c07843206c2602c2170175300e2f78c0103612ee601f8bb889370dac24d83d9070d300630085aa97ff12a4298845f88be13825fec21b03610fae1b48475078a0dda1f4c3e908260faa5fdc07517252fe627c848908c92fde1e3837696b70db45ad4621852618822c0c49b07be0e1a157c6010b010ab615682f9055d2ef623e84bc971705e45de462182f62e2a2c6c6210b192fd6007800d02312fce0bd81b117a201f25c5c49500ba06ca142c06f07190a0614282f105012bd603a8b8a9557040c22183e68a2f2bd456682631555144e28b84510a252fc627c84890a212fbe1a082a68c2b174c30a418b82f200bc101818a97db032c04b80208a5f13e428a452b8a56116429741c782fe12c40e345dd867a2e422e8c64305da17742e84beb852e18f42e4c6250b912fa62948527054a0f925f3c2a307c92f960c081ed00412f1e02a8bc697c72d1c16d80e497c30a340d94bdf867a0d725eec01708c90e161b5838497b70dac030838697b309241854bd785ea0c141054bd582fe12b42324bd383662f465ab857a979f01ec2cfc59f179b18a42be45b98c4216e25e5c4b703622f265ab860e8b6b189c2da4bc786d60e145e2c07b0bd317a4313857a978707ac1164bc1941e097449a44fb88ca152c27d84208c470ca41a745758aea188a2a8c4270aa10dd61b48374977f189c2f4486d82f2062a08fcbbf10da047c4344bbf825a04944864bbd84ba11bc019818c977714342ae4bb98196039a5aec34316b92ede0aa833101e205825dac155066a02a40b145d9862e13142ab416b888a0d4c30386090bb103b60ab816a81d303a400780ec86cf05f401d848b04ea07540d3436586ce0bbc1b2438f80e60e3a5d9c4450ace2ec65a48602871f0dbc1f084af071d2ebe0bf829f03a207125d6c46f03150946128830a9757032c08d4ba986da05f402480208b1f18a42c74ba7920624042104ba5891a01241bd45e58c0217925d1c6290b3d2e8627c852c973f12945ce409982b602621c5c36f07152e761b7838c973712cc1174b9386de2e6a2c9cb930b252d5626c82328b3315dc2cc45fb96aa17ea5cdc4b307192e6625881c4972f05fc0e34b95819604625c9c6390c05037e06c80df00412e460f58232971f0dbc1c74b89971211122f1c5e30b0f18842c3461d863a0d8a2c8c61d0b21186631086188abf15242af4b8d8c5217825c5c4b3038915de2bb85fa8b6318bc2d84b898c5a18125c3c5e50c02168a5c2c503062a155231bc6370c7216fa5c1c1eb045d2e06254852896ff2d243154b7d86360d725bdc2db06b92de616b8b44846f0ac4180823696ef06040c1830a96e72dcc1a84b7583d608425b9c3570acd2d8e1938b6296e32d941a84b6f96ca0d3a5b6c191063e082a2e0c62f0b812dae1358b6696d309245b3c1eb063e0c2a5b2c62d0bad2d8e122829696c30b4c0a74b5f81c205425aec157020205aa5adc48906f92d662ce8b578c4e16922edc643069e15e62bc85da96ab187c31f45b38ace089e113863f0c3e16ca5a9c4410acd05b60ab816c96a30ee41e8462d8c5e18b25a7c5d5169b18e42c94b4b8c82166e304859a969318e431b4b4785aa2d1618c835c96870c7c1064b4186a60d5e31b86390ba90d56219844485cb0d5c1728354967f055421b832b02c1) (ReplayFast.packedGroup 6 0x145968491055e184c5dd84b71652119c60e43ad842a2a3c014802b16062ca412cc48d183908fe23f8c1c800b0854547825916560e6459782591656125c10a8a8f00aa2c5411f8b2908fe0014584821b036216ac1578c1d00f6009454e4005847e2ca412c8b2b042a2a3c02a800514d2299c03683ad0263012409843ad88fe307454e8b15042a2a3c581802900f615f45d1820f03fa1fe40c387e108ee07445988b1f04ba2ae41a4c04716b508fe59782591656125c10a8a8f00aa001458a8a6500562f1c03d83af076215f42bd857f171a2e8c5ab8bbf0b7202ac1c38b09047e2c0c23c87f905130ddc1ba8429076e0eb42e78408847f08fc61e8ac2847f129c03681cd0386085c5d78b1f15de0d2c11f425998ea0012098c1cd18cd02ae24c8bfc800b2c545978215151e2a9c10e8005163e04c45ab858b00122c245d78ac316a20ecc0554131800a2c7c12c8215151e013c2bd807b00f20a240988ab8851308545478289073e2ca2144c47f008e0dea12cc215151e008c014802716062ae4123c1d70902081e13981a6800b08545478005004600a40158b03165212041bd40ab9656025603a8b9e80131264304400784be31ca002cb15165e299410e8215151e31fc0278c7d0afa15ec2bf85b918f6162c00280ab0012001c04a8ba3047a08fc187834b069211042b2863b0c8216c42b8859b040e09640b0818d051211241234c7f842a2a3c58a8b2f043a013c012809318fa15ec2c58c7b015531f610a8a8f027a01e263dc215151e2c540278b2f076631ec5958ac3173e04a403a8079161215ec24c8b570c1131ee1d98b2b18f301cc5cf4c7788f20dd263ac4a5050931a624c802518d131ce23b818c98e304e45774bbd894a2ef2634c22518c301ec5e881b098af12cc0e14b5198ae2bba3fcc02f03fa21b201ac03504ba0632374c05d051606ca225c48b034d0fc620583e6842b112c1f88069042a2c0c01d86e9034e1f062278b9c8dd32c541f8806908960854581803b0dd22e7425984ab16122cbc10d80c30fce1f0422781a48f830c7c5ba46e987e201a43748c688e0703845a846e987e201a42258215160600ec048836f073a2ca4246837d0186069c0d280e1063e300410883b906022f942e3c0fd0199112e10a8c6116050fc61f88b2b042a2c0c2258391174a2ca2225c2151606112c0ec803b0902069c18f8b150b8e2a9c03180bd01222bbc10882fb16f21ba458f870186961fe2374cb2b02862b0c1f483db0f39171e5338a69042a2c0c2e38b090896076401d8481034e0c7c58a821901862dd43f345c783b200ec0338c66889708545818c61042a2c0c01d81a50902122c2e38b2c87e32cb410a8b030a7e2cc42a28367163d0856060821484832e8c6354215962a2a9c1f88ac300ca030c54e8aef005e07f42258b2b173e2cb42fe859d0b422d5c2dc8be904822c241a5821488972a9c0618a9d162a07f40178185041e31c402d844b18722cb2225c5fd09260e5c2ce87e1177e023c1c383f70df9085610a8b1e87e303bc5538185162a030c54e820f15de07f4093815f00ae2ae41f8808f028a2c7c1a587c1184e1f7a1f8c6e90dfa05a4221870307e21c0202bc09303fa00bc02b8179019202742c285890ade168c225886c98e32ca401b8479162a03040618aa7153a024c0fe886d0b0f16842c3809c826304c45774c6f878e0dda5c3c3c703fa2e1a636cb8d18d7184425b4b87873a2e1a634cb9f165931860ea81d918c12e1e23c886d170e0dda633c4a7090207140e181a716d20692632c31b06ba0bec1084c63891a0692630cc6116590ab615982ad05161fd2630c545163d171e29f8b3084b715f42bd8ba316ae063443681b103660c4c12d81e9065e15c42e3829698bf08ac2568b96987b017c61e4c5d85a20d722c6c05b185208742c640af849209ea056c1f308c9001605780050159316e06680208fab057c1ef87d498af015c62b45e3867e0d8a04fc471012600c4100809f0bc60dd262cc3cd01d5315e0af80ae98ab09dc1e64c5389562e3a303c4c10c0d314606d80cc88eb11d41bb47c78dee200407987c6989711b43144c39807a11fc1bd4c27867e059a60cc03507d520e61e38bf2905320e407b882898070dec1bc848907a12d6e1e58b5a980301a41c54bf980d22d8a210c995132e108211bc341046d15ce2b985aa97e72eec23680350c222e341bb4be980b230e25e5c49503612eee23684b68b233004604400b8b22002a5d6c4b3171d2d8e2528b8e8c7312c45f4462f80a62fca314c4951795189e23484b68c4b125c60145b580c216d230fc04f187118260298c068c0f0db45fc460180c230622c0c36b0b0117fe0308c268bfb05e45d645f78a922eea0b1c15502c506260bc8188831f05e40c7418782f2061a0c6c17903190ad615a8b6282cb05540b2416182aa05820d6c17b03590e1e1b58386836305ec0d841af82f606ba1c4c36b071117d61ce8c4a8be7182430345d38c1217da2c1c5d30b0515ce30085728bdf18042f745898c0216222e7c61f0be9170e31285c28b7b18bc2de45718c5e15c22e6c62f0be5171631c85c4848f18a4123456f8c4e15ba204c5ff081116f62fe840885db173c17645718b9a0bb2123c5bd048d002e2b8800a8adf15bc00545738ae6002a614c05b185130260308c08982b0e6460a428586de)) (q (ReplayFast.packedGroup 6 0xbf4208822d114a0864276855f0d711a960ad81570176085c63046a3834a05f42298020874f0bd41828211074d1a8619583508cff05640ad86a10d4600822fcc1570d4a1a8c33f80a911e60ea445243a782b2056c32e865f00410e160ac815b119e0e14010817d133a07f417a8305042219721c2c2f5060a084434389c3119e13640ad815706da0dbc50f8a370062127c0308385133a07f423c886d074e16721c2c9c306de28dc030849f06da287c018845302b6055c0d281a9070a292c0ec8891072a01ec2bd83a796ae301c0d88c0511fd0e164e1836f146e018424f836d143e00c4182815305fa0e4c2368cb5198617942f7837706ea0e141c38429074e0edc21c85bd0bf20ed40538219045a198a661c5ab17d2330606088fe996b0db450f836f146e0e4c25a89c300c200c444881e504e609d403d892d14c215f45c682228d0f05640ad817f00420db41b78453196a233c50f8a3700621a1c4ce81a5039607344488a4b0742015465fc493196f11b4224468783fa197a0e9c36d143e11e40fe803106de28dc34381d311220e5465b469f86de28dc1b68a1f07261a7a65ac36d06de32ac0ff84730d4632d446188c7006e13ac4658493072632f612085fc996b0ea465a4cbb89d6286a65bc05515dd32d61b684ed145d32ae229836f06da32ac100865e9957056446188c7116611c40d281c90396073445f8863119600ac1d08055092612dc3088613171a0abc1bb807d0786047409980e7114d1a5e46988cf08d20bd418282111176056417e815b116e08bc10d869303fe22cc0be8ba90042230c1b788c700c20e4c314469382b2056c34b8693004132360ff88b28793056c0ac8ba9118600ec0228863114e0e845f984b70792184c46b82af091601fc09988bf0392068a2fbc42f064217da0d1c2750345322e0da82d303c93226242848307992dc62138b710aad044e08681130041321e0f882328a17133c26584648a0f141c2858464968b0d0c221811501d9213622c844f0a2921261a1810102cd1d66221810302d11b76221810301d904461a1811102cd08d636e8c890e6d06ee16981bb03b908c611a82fb04611b7664387370eb21b72113c4db044e15a23acc7590e9120de2138b848eb31d6416d88371952212418c877690930b6c62e835d05f21ddc3cf8cb50f421e0421b842716a218ec316842b0aaa32343cd48378f3e322c65d82db1952317419c8437062605544248b450ba218ec31e81e90b8217242ba8cab106d21264268827084e2e143158b4910922d4a645c43704ae0b6c17882ef063a1e84213833919162e143c0862b1692159428c851d196d32ee19e8b7a99730c742af436186320b5c1b04cb78f3a04241554b5386722d4a65ac3170f4132ce19e8b78996309dc28845d18a3e09142e8856484cb07dc1324b95853e01c45ca46dd8dba1cda657c569169605925aac0a716a90bb62e482ec995b06d41174cab848a0ccc28182b90a3e099c2a38295030a12d40d581de995315ac1b24ca785ae0d925a2c4351689176621685d8994b06f45f74ca389a213342324c8f8876323a650c32d0ac9321e643873698bb0cec62e4c9f9692327621a8b509933028c64c4c9b832209ea64cc0a100412dbe5b78554992f18ac5a48c9588822d422e1c3150b85321e6438c8899270eec0664c9181860842647c51d0ac932263c581750f3d18c63158b848b8709a42e186310aa9321e36e8c89190e0d92644c56b0dba322416882d70f02322c3d04c898f42322418d835d06761e04645c44116a218ec316879f084e2e143bb484989b62122644c31b06ba0be46448c8a991b038427f827e99171e6c070827b03221d22644c3f90f3d321e16d8748990b038413f4c8380da008236ec6dd02e61e7a2ccc5990769320619c85651696058a2fdc43d074a17ea63fc4db0acd31f631d862d170917ee2b385fb076931ee1b88ba50756026c107442b885614042aa4c7396fe15522e9c5d30c8131c619e836298cf0cf41194bfd8a4615925adc43d16a30ccc5a2c51f0ac92cd616d8364966302e41194b2f811e0312596c4af07190b2619d82c916892cae02281a0965303bc28c82aa963f06d4116438b80e60e2a2f4c0530732127c03e85e9070d1fe623c87f8962b120401d81a49613013c03c4035826600d42cfc59f00fd2c0e24f81b095df2f3c3fc4ac380da317a2f0c029179e29a22d7c06f188d11d60138c3f0bc22fda111c3c908e9087e23584b6840b11bc0148495009e15f42bd8ba316ae17f40c6861f179606cc1228313043e088c2e585af04092ae6013839f18dd061e12e818686fb12341be4aa78b3e0632123c045048d2a76221816c951f01142458279034d0de6021837894d311bc3fc4a6586762de2002c00509da2cd2204c493073600a41d6c46f08910856015807c800b2cbc0028b2d075a2a74204821516062c542e7c46f092209043fc4467804a0ebe027807a842b0ebc2bd8b57165e085454784671612014c0558b1488cf0ebc157861308122cbc0028b2d09222eec25b8b2908ce11ac2a2804916622c7c13a81c9034d16c60e48c3a875f102410a8a8f075e01fa2c5c02500f50df6024837c8893185403d4409842a2a3c00283a316590eb60028b2d042a2a3c1d183ac8763184c157807e875f08546388a8e875b0eb410a8a8f017e2a9c027807b165e) (ReplayFast.packedGroup 6 0x311c04f81d30456224401d899d0d720bd41828211030e287c4678a5d0ff216842dc867f198108f611a89768457027c17a83050422074c0c38a1f119e008c11e899d008a24b41c18a4b07420e9c115857f14b908ae343822b0d3e270a2bfc49110710e9e04f82f5060a08440e98187143e008c467823d133a01141c18a4b074224b447f804f08e90e0e27a8a6a847b1fe42d182af047a292c5cf8a3700aa0e5403d423d8ff2168c15783a108ce01ec2e788ff00a62974343822b1385061e0118049007a011c35c899d112224b40c3823c80f301440908078847b04d403f8b0907320e8c47f8a3718ea292a0c3c8cf0afa15ec2bf8ba316ae2efc2dc886d14d2061c2238477149628145308383146e2ef40e889c3047a014c60382170d0e23fa1c1c055073204d460a87e1070e1bf453382d307ae17b21c0c13500fd027e0e982f5060a08441d3809f0702161c100865f007a18646238a17197611cc249839707050e060e983a7013e161c623888907020ea430c847303162e8c30884eb111a124c1cb84b68703027c1d381d305ea0c141088587188e222410085b70c320e0443845b7872220621c1c24103150e0662388890402055c11a80c50d0e1d7410b822b07060e0443c81b116b2062a2c3c02310c600f401d803911861ae445988a70b0e17f42d185e517ed027e1d3809f0b6e311c46345e78bce16ee2c1807e8b6f027c1d381d3004611242c3c4eb1195027e1d381d300460bd418282110b7616dc02a809f089223ec3438217045626fc24f81b10d4a169c1ca8ba31436062c024899888930154234839b0926112204fc2010046024c30a809f143601244cc85870315027e1ca809e8c2b11a41cd84930c2a119a2dbc023188e080451987e30afa169c2db823d042e201c02389250d0e23dc5f48b091376048409984ad172e252414f89fc900f285c1d483a110311f8e234841f02b2105c208841b02b62e345d1818b08422ea450b83a907420dd234fc053092a1a9230dc15b02ae08ac05d45bb89d60e9a04fc3a9013d0f2630d85e506e90e9e18283a7042e074c17a82110b76008c1e487e310c600f401d88c30d7222cc238869e8fc7080411e85b70c2e2e8c617818b0c331864024803d10e91866442803b13210f264698895040200f41e48a228b770c1417e83a7045e08cc10b81d3004616ec35c861908e61a7e43686978b4216e411e45bb860a0bf41d3822f0466074c17a8211008a056c0ac8ba9042e008c0ab86970fc6201c34f8201047a16dc2dd8617055e30bc03c8921023a0484099894513f2203614f8bf48d3f230c1ca869e900f056c0ac8ba9100e01ea3f1c8d3144608041d487e3032e06d40e4880d102a0ae4504469782b605645d48696900f15f42bf8b8d0b7208f410088c3114e11c455c469780aa1a7c34b866f14751a7e33788c68d2f080411e85b70c2e30bc50b866f89660a1230cc023083e105c208841b0d7222cc4d08619047a16dc2dd8617055e30bc4c8804712221a4c03c80550cdd1a4e0ac8157023a04cc090898d12720a7c08c466f850a108230cc48f0966129c4ca899900aa11a41cd8448874f0e9c0ad8157017603121d8c05301550e9e17a83050422074c1d383b10d72186406088a5043a1d4a30cc1d3007a0bd41828211074e0ec435c866f0316168430c85b9185e19fc06088f28cff087411e466f807a26441e4c3a901161f8a1d8c6b91342234c011818b0b460abc1d8803d008e2254498841f082e104420d815b02ae0f2458484c581762e9a1e4c12d12f10ec6469865f14450e9e17a8305042205640ad8ba9074e288c33788d2874f056c0ac8ba903a6011401d82f5060a08441d884c51186218c4538471074e22dc0e1848f094e0f2446544c5840213141d4880709b6206a262c201110a13144db81c30966129c50b8a1b07361f82262c21b0fb10ec6022803b02b605645d484c5040219bc4428921076226dc10d849900a608f42d281b08763056c0ac8ba9039207344fc8a1b026612441d183b10c4d19be100865f87521d6a262c0450076056c0ac8ba91186218c4538471074e22dc0e688cb09220f221d3c21b0932014c0d885a7070b2e3455c41d385ea0c14108815905fa056c1c281d302fa06145d484c50cde00841b783a70cbe080465588d31186231c45b8697045e086c46581d910c60e54358465f86de0c1417e88cf14ba287c51b865f045e270c10d86628cbf125c01881cb039a2244525839500aa32da2fccc331775074e1c282f5060a08440ac82fd02b619fc0e9822f02fe008435c865e83a71ae40ac815b0d2630142fc8a5d133a086c4e1817f00421a7c0e98a4a8bf31a4c0ad8157017605640ad86b302fe00841b685f8980b1a4c0ad815711a6087405d88a48d731ae464688ce8d7307f4100899c8d671acc10e8219138d1ace20f84170822106c47486a384362e9a343c15b02ae02ea33fc2f5060a08444f3867f11750e1617a830504220e144f388bb0cde19fe4c4820302b2056c33f83a913b60db4010845506f519be45d89e702b2056c0be8ba90042276c1d4866e898b05640ad86a2870b0e1417a830504221a1c0ac815b074e07fc10088b302fa0084100836f118e056c0ac81ff11662ea446188b7060a0bf4602822d114a1ae410c84c50d653016030849f0182218c01583950d491ae645b830505ea))) (q (q (ReplayFast.packedGroup 6 0x196e51d89530096271a329cb4f06a118564f1839b13bd183603a8c568bdb110464a8b4b176d17a634b8a6881ab011c026887d10c605e4433806d01aa17a444882010bda13a445045ed90f221f42d288948bd317b406a45a5843630b405540d5808e05e4433888d00de03540ab823510e103561cb88888017002c06a4179814e0312025c12b07b617a2023c05b0096063c0bc808b008d16862d2839d0b41169650b8397143516861c88a32808f016c278860d02b60564329802100b6012c0c78179008e0bd417e85a509ce13cc32d81cf03960d7c30a85a10d39196e18282fd045e030435986628b4b056c0ac865300420dbc02d804b031e05e4023830505ea0bf40fa820b0396197c2d28a17136e139c1178a230182086c32d88f28cbf139c1b78a33137e0c1417e822f149e030410d88fb0cb70ecc35a45a586de0c1417e84e7045e030435986b1072626ec47b8a3b17d2169433f460d82b60564329802106de016c02588c7031e230c0ab84f111960e4c306465380b6012c023830505fa05fc273822f01821acc330418f890a00f41bd41798cb205e40258047060a0bd40ab818f0076082c32987450c320e7411a46538096063c01c802302f2011c32988af12d62e1c4874653807625720c7c15902b6196c010417980b6139c0bc80470ca6197c0bc8a4f008e0c1417e823311f608740c7465f8182012a0c7c179149e232c0258047060a0bd40608c57038623ec519818f076600ec105899903fa2022329ca4f060a0bf44df822f04361d1a120ca6908de0902328c8cb03fa266230cc619118516862d089808c37261410c88e68c3307f44c8461583fa26b2262c41f060a105c17e84110836056c0ab822f0989183611a88ae8bf304f448e45ed89de22822c4c07b17a202aa2acc0530c1a02aa025c04b0ab202ec062404b809605e44468a330732055c2c445b7804a00ac46145a18696284a2cfc029004a22ca2c6cb570c1223ea2c4c23512e5161e02a8bc518291566273805a88b7311c1d1888907262212025c04b0746116a297c21d0a5e1d1a22dc45b00b502ee18282fd02b6055c05d8b9b050914be5c981e08983285c4c8840980aa102222dc4f31141115e030862887970ecc2c6404b808e016c0ac815b00960f2c4318885175221d42e7889509ca22821e5c04700b605640ad85450a7e14e422d8ba908ae0f2c46b8a0d134a17842e78053009e29bc4e589050542317a22bc8db135217842e78053009e29cc4e7861b120d0f2e0ad815917520db41e58c0d11be26b42f085cf00a6115a1e5c15b02b22ea41e584f31426237c4d684c10b3e29a2260c15902ae04740958135121a0a8c08c445b8822106c4fc8a27145e116c515404b80b60dc42a2853f0a72012c208841b11022264450889d08b7120c60684f90ab232c41e7409d813a12b425489ce813b29cc25889c68097016c2a2809d00962e343088c370a7214fc1b884110836116c1e68c89079e139c5398a77141213e42ac8cb088b7016c273845a813b00ac29c853f08da15f41578b8d0c260ddc61b83c308b617e42498495013a0dbc2728a7f08ae29ea22dca7314ee3034537427780aa0e1a025c02b08da0dc42fa837707d60f0c025807f0272259a025c07f00f6047402580531396306c48a404b80f6015403f812b023a05640ad817f0982072413b89250096116a13bc15704ed13060ab807f00f604740958055098209de5ca80e904ee255a260c9251876243222dc36f0041115e24184f9181a29dc4e980e789822f5204eca43148e303451f404782f2278c023854513ad011e0bc89e300b6011c2c3896302ae08d2023c04702f2278c07389b10a5e055c621887d07460272073c457004604741598153092a116c49f8143028221f448c83a300a601fc23a89db009214e412d8988808f05e44f1815902ae011c08c82a30a5d011e49f80470b120564208841b02b6276c0738919079e0f1c09186530ca20082073c1590822106c0738c5501c9162649f817913c6011c0ac815b06da008429c89f30c8a048c48c8be10a7e27ba2c3c39d13b615be242837a808f24fc0bc89e300b6011c4d8845b88b60e8c1ce887d007a276a22dc49508ae12dc3088613171a0abc22d887d025601fa023c9e3008e310c297c53913e5011e2b789df0966278c22b8023127e105c20d887d074604ac02389db0a5e16161f38b8e8a5f30440e4807f131215f45c68ba307d60ddc0c689ef0786095c241852e808f01441d18457004601240238989123230fc2be8ba3031a098c4f7853913e613e42bfc2a10a5115be49f89e3082e106c1bf8493072e0f6c61e83e50bd62e3422d887d02561b8a22dc03d0072276c2fa891888af11b423789db009226221c1c055045704f403e41d384c619920c7c15902b6116a0c3c45709ad05e6278805a813f0a343f5409d846a258a02dc1d300b6279c45d809f13b600f443e817907320e8c04e4179807a21f40238919026a01244c480d18b3e062a04fc05b1176279c0e9841108360dc41d4809f040626240228919079e0f1c3d2409d813a278a04fc05b1176279c1d482f5060a08443ad409d973e277a02dc1d305ea0c14108809f119e061c50f822b112200ec35c8383198228dc01d899d08f205e401c892d06d2008c049805b013a02242c285890da615bc2d180d1031d0e9e0ab823c8707) (ReplayFast.packedGroup 6 0xe02d84f1000500d600c8bdc8047125c24f89c6801305d4368400380ee016c18282fd0012000c622861f00460e6c1d08a17006a0034020845b144602ec119852f11e500d61b7805b02b61a7405289b7017e07d4104849511e62644304802916b217f2011c0030012016c62286fc8007002400189e30046286c0158035137e0274519804d093e014c03d84c50b1a15ea026c003006a26fc029800913c6008c50d802b00ee016c026807b133215f42438663041206a45c681e504e609d4494822314a502760018035137e014c00489e300b6056c04e800d009a16dc4cc409d86de000c004815902b602744cc815382fa0104010409d801200d400189bf13c6014c0118a1b005601ec2be8b8d08f2013401f8c6f125100d6001800913c6008c50d815702a60dbc34e803f008224a44cc8479006a02745008051129a203408e807f070a15f204ec0030012278c0118a1b02a60dbc34e8041133211e401f809d1251054e02d815b1466054c2c4899882a701540118a1b009a00fc494847900aa0276015807b0afa2e34637404d8046286c0ad82890cfd008e02d815902b60db402180a503ea08244cc8029004626fc0bf869d004228cc026806d00e201ec47d894d0afa15ec5d18bbf10da30a42c08477149e295c04e8606804700a4029807b0afa15ec5d18b5710da111c30480bf11f5000e004807700b6000c1b78205004600ac01480270d3a31140a9420580b6139c0048003040a0dbc1c0869d008600fc02083ac87030024102805b188a26dc05f805300f6276c35983ca840b000c004805b02b60dc41028381001a013403784e7014a07d4104807b0cfe262430d83ca8703016c273820508da0dc4001836f00120e044d88053083e00fc23a8918883f05640ad8021014a05f40fa867f13110e0605f86b30702013c03d83cb8af60abc5ab861317961d6a1c0c8e90796014c31442058012000c1b7869d008200fc236805b040a0e0461b84e712610e061c0857d171a17d21e5c41f082e104420d80bf174d081600681570c22184c5c68ba3055e0ddc03d807f00a20474102890d101a17e2102c2050d250eb60ab8991124211bc5118491096e18443098ba3055e2e2c03f807913f204744068944840b034c0c64153932224842438663041206a413981e480071ae4004815902ae08140bf856f0006054c51d8491075a30dc23686110c262e34157837700f601fc1e1804d00a204744a48119053e27f40998bb912490eb602d815902b6285c1b680430042196c02683ac82a7016c0ad805509262f1c03d857d0af60abc5c68ba3177e184c1c383cb02a618542fe828983ea02920a9c4390136054c0218041144626842368c77074a0a221e5c05b076630dc20483cb0086010426043cb817e167a001c17f00b605640ad8023000600ac01486150cb60f2c2cf806d00420db42db84c08cb7107c20b84110836056c2db84208c2b056c2db89a08b3f056c2db88e68adf002402d815b017e15bc0118614840b00242cf8053040a277c4f58625017e23b230ac029131216de10480a4898b014c00680230d4908162cf80530012026c0a985b70c2a0034011804100f6268410284c48c2b16dc029809b00b6054c0ad80a5017e082448089a10052081403d45b780a6056c05585a50b5607d4157807b004602922cfc00900b6056c4dd8409130a1626104804101490026023804d0012167c036806b0d7218542c485b7116e26ec49d802509261a1c03d45b7808e167c03686b9001218542c4806b009a125432d85b7004a009c45d88c711561d1446988a708ae2f4c23588bf17c2235a32dc04700d6013403d857b16ae2f2c32d821b13be012c49f465b808e01b4035865a8b13011c02689e3119626fc52780250b111d1646588ab116e236c1cd86008d0f15ec5df8c3c8ca311b41ba4619893e1822303c60714a518561cc83a31465167e03b80c48adf18544ef88ed13c627ac24883b3178d002603b804700ea00240f082fd00de0c14116804d001a016c273856f0b3e26fc4c289b1116e18644db459f808e01342cf89eb149e26844698a230c330e842f0459f8b3e2f5c023804d08ce16ac157807b0d0e08943ec861f0c320e84328461f93c60e844ed4467893202ac0d8822511d90026023806f00ea01cc026805b09ce2e9400489eb13b626c447689e311760e8463440098e8a002448088fb11d2312c479400988ce15ec1578b570c261d6c30f8009149d1d6e4df89c7186e26da3a2cba507461bf61cf8a1a8d0f23ec1d088f288cf01fc23386868d73139c02d46638082198a343c8af024a22aa331c487041206921d3c0bd008d08f61d987d482f308941d988290f99016e02d83a702f223fc03780630d0d05e61d3805b02f2254403280730d0d05e633186b9047a287c02d800d010a05e411f837b091a07820bcc05b0cc602140bc4663814e1ae44e1830505fa055c4f3822d0432198c3e146b9874e016c03a80670d0f28dc1cc8890847b055c11e8687073e224235ac21902520a2c5848bd103591a1e02d8069072228da02dc05b0d6a292c182815905ea056c0ab80c3112225dc11a83a1143e2ea402186868d6b1ad44488b9f146e055c023823f143e0e5411e46b58186016a34fc0c3008d1a760ac815b02fe01d40104687841a029233fc479006e2f3c436466382be25da32fc44102c5)) (q (ReplayFast.packedGroup 6 0x109c21287d28d272ddc349830a921b087410c8ad2905b05f40c1846308aa20b2482c62d0bb1164e222859302c5006e009801a8e272d245a681eb06821c4a41fc32d0bb6323a38ec245120d1c36245851088a31c74386883e802b069c00a845104a922fe16c8197011a07720e0c1c10c3601c40a348ab82aa1d02318c8ab0c75101e2038630901b03ec45f40f781ee0eb23a3c3410e8d1c361a3870c84d30c34134444d82f611340d74407862a08865a48221080e2d4227dc4af09f5165e40685970b922412483c1e9062615c2482c51f102924062168b84902b091415b881488bf116422f475b868206d419c844107961d6c154470d8e3a0b1c38648cf86460c2a414c4bb1051211e42388cf107d211e16182b9108d13460da834109a1099e122826691ff0cb45b942538a96094c18548fb969a2d24389443b887610f442f48f7861a235a110c245044123ce06987b691db064c04681e691d305f40bf81de91cf0cfc5bd40f581ea0eb2471c4950365237e19f88db86360d8a110c51f0441235e19688c28ae717545a48c8e86d70dac2b9471d85860b1438e48d3894a1192467c2bd107904561a1811489f313e4426852891970cfc1c24237836a08da2b9c0610ae61312463c22f05a60c041e548c385860d4245fc24f079522ee167836490370bcc1ae43ad8666148c5f583ac85fb2124080881b05f922de0de822c9167093c18548af8902069a3a3cb4d16921d1c18087129157170413348a7864e0d42389c3390e25048e122863b0c7a17042e4826902460a5a452cc7d1929228623e8510913b084410688998082112a01fc041007e09ea428c51f10a1225619e838486c30cf42b583608fab065c3ea472d88820ce40b047238642143421785608cbf0ce432f45c58b8a00ec13d43fb87fa1cb41fd87228d6b1ad43ca489186322f7a446c4d9014e08c2444c18102fe08ba2e2c27b0b8a0692442c1b9046122062a68bcc90fb21e4038822c85230ccc220841b0522058230fc54b0c3d21e6119822d095a071243ac7870bda1d021a9c30f06a51d1e2208339169a2d243a345c584f6122c13f4227887a089a110c32f1692171411085ca822b110c08a816e90e312bc2944869867e2de240dc81b0555219e20c840f079d0ff61fe87b6820b0414652426f860209bc106426b8a920c7c135820d082209d42b0475b8a3203bc3ad44f78ad6134c27b48518a3a2142268c33909a1218e12482a6841f13cc107483981da01ac0b64833959e2a841128ada905b143c13e48298972119240dc4b100da070a40cc4a30a5113460f5822d1706029c26c84d10cbd071e0f381df00ce071a268cb4b16a50676268819c902b03c414b480d88822eda404c3110aa9201e0f5832109a6158413a820c8ac70c3c3b142218442158a3f4c0e105011f8e0c8820e8fc3128423247d581ba09ea3e6c43d18fd1f1e2b68ade8f87010c1e7475b88362d2c0b0474788362ca40b0474583061a4a389cb5316aa197a385c0a704650bae07f8c4e84430bac11082948dfb05641258b668deb066c06e82808d730af43c346b5858e0af438946b38502119c1e940ad86020bcc18280ac8d4b035c01044fd849a13f234ec42d0f511a4e12580208cff08bc33f8232815b2ddc056830a8d0f0cac19387d08c4b0ca4312467f80da071232dc19103c11896193882c8c3f0934185426b863e09aa30ec653176d006e00d811a8c37019c0e0461583d60c7c0018b6b0415181e0cd820e84d70834135830a8bf315e41a8429983220a6413d45b7858e0d422d0c31f03220a64141459f83e20dc20cec31f033a16360f5820c8727137426f846482a70e4c0a9458980a61ad22c3c4950c4d16061888b708457014c115438387320e0a0ddc3990b0d021e04381ba80f3009c03c456f88823202297c059180d106e220841a875b0ccc1d644c580c22c0a0d1c48b034513061cf8c0a88eb017c2c04209890e0822233c04918c5116e0ec8b14888f01d45d64439867e1b7220fc4250889106e19c8564882f0c84070850d04fd0f2e0da8bee875b10ec5fe42e5858e0b921d3c2fb05de0832005c093005a002a1c2c56b0c390e065d8856486e30d0458f42fd82020d0c153429b82da08d214cc30105e206441064097845e08cc04b8c8285130c4421542238322079a104c041041206a20a9c02b197d049e14d82e9053103ce0298bca81ab0194065813f0235016e0ac815b02a5008e5e481b08007049c02d830505fa000c27382328007016c27880f30006008c093886710fa035402d888d0d72225410e8491044622241b7869d188a00fc4428869073a20e2111c397076620ca079c0030046049c433805b10f2016443c80d510fa31142738885112a03cc102c46d073a18a2093c003004602fc06a404d85b60772011c02300c60e9a011c05b060a0bf4026869f00d2019c042822d024e0dc42d084e300461acc3a3412785fa0c1402d804d0d3e019c1168083010a0194034818f13b623cc4db8945040a086409386f4840b25ac1c8896e809b1a7c182841705fa106c0ab806900ce01940428083045a0f943f387c7127e24ec10c88e280470bf4033830500c608b403489df1362008c02640f389e2223205dc0610c49027601b847910d901364ef806113d6055c031806511da119c49f83b3044a16ac3e687e90bde021c1c480f30e15) (q (ReplayFast.packedGroup 6 0x25b205dc0bb03aa0e3c4c6813a8177075405d819902750a3e1cb839d143106661cb8984827702ec0ea81cb03b2280c4e089e5027628d4030849f03320a1c1468a59051e12a452880ab0b5617bc29583d707120ecc4df419987c2296c27689e513820c1c17f822f14a2086c0cc43e1938228d418382ff06060aa41478525095208bc52889e50436280c17b82ff06ba25d41a583f510610a3e41a813f8722287209dc1d913ca072c4e081d5027e04ec4e08a03129e0a2c18182ff054e0c1c14785af045e0662147c9c11406253c145830305fe0a9c18383e0827f07640e589c103aa280c18382ff06060e3c52c82a9051a04fc14783e1845a06664f28a0305ee0bfc0cc428f827e07640e589c103aa280c1c78a59051a0c0c17f82a913ca0c1c17b85af045e06661ae89750696209209fc1d913ca072c4e0813b8436086452885af11f902ee0ec813b017604fc51a40bb8276076405d8b57039627044f28bbf00c2127c2628c0912ae02ac2978217050e23c41eb8bff14a104fe09d81d901762d5c0ea8a03039627044f2813f129e152c06088fd0432016429781ad0102123c14383e114b104fe2a6805d0dd20a2c055848f035a26c4528413b81762d5c0ea81cb0a9a0bfc18185df02760a9c09f849517d206642a584150832250c4728063051e256424d894b07ca018429880ab0952255224dc4af05090a3e20a84190a320a3424d83e7035e252c10d8c5312a9066602e86e90c4206c40558a0b1422085c4d4413f83960c0c17f81d502760a9c05d85df177e152c49e813f134226f402f8475070e27441eb8531095225e209fc13b039624f40ea89b506060bfc1538415083204fc25789d107ce0f74147884a827f0dbc2a6854b02fa119424589988277072c0ea89810c222e3409d848f092a04fc4d0413b83aa02ec2ef8b570a9604ec0cc8be903660a1c4788991095e0f861f0853093232efc5ab80ab03660a1c0d882170a5615341eb8387138523c605d8b5701562efc0ea8991142223c450585af13fe26562918956932302ec5ab81d505ee0bfc040835d12fe0d2c3c541998276072c0ea80bb0bbe2efc0cc89bd070e0f5c4bc89bb132125e64bc80c111d526460e581d5132906660e581d5136a0e3c4c8413f83960dbc01d854d0a96103c20c817d106a11944dc848b0332273460c8917027e032c62c413b936e0e3c09d49c3935228f209dc1cb03aa177c4e182f705fe0d744e3834b0276023c38b49cb8a7629124e3c97100c225824e1c9ff00c226d24dbc1d51319209e25584e0817707540ec80bb13ca177e2a289d88177183c2ef81d5039607644c08a031382209c51a849b03b2072c0ea860f130227042ef8827146a127c0308a59136e06c42d585ef12ae0f5c05d89bb895226ea05dc9c114a202ec4dfc0c111f926ee2a58526936f076452c81cb1382153410b821b14a226a625484e0906b15342a5817d06da1234232482783b2072c4e081d50a9a0c1c20e8309082a0bfc207841902fa0dbc4d48a1d104e296427d848b079a29541e283eb0062233405e822d11fa086441a482783b2072c0ea836f140615342a582ff060605f428c82a9104e1194245853714a926c610b84e0904f2704146830705fe12ac41349a986de2704501854d060e10742a58309082a0bfc207830302fa123427d846514b20aa4255828d104f08bc528821b104d26062a6841d06121054207817d13020dbc313848d09f62632313c627136a27ec24a8bba8c4f0dbc2a6841d0a960c2420a840f02fa189c27d8465095626a44d6c53b145926a661b853b14e9267652f8c371441189e243848b0c4e12544ccc5411399189e313854114c526064c089991339269651c84f3149126764ce89a1892612544de499d8c4e2eec51084e5146126662a6854b02fa0db42468465095226324cac9b5132314ec4e8498d8a8a262629c8a10930326044c2c54513fd260624989810c4e297c2798a789303124c61b84b708d2260451084f3146126062a2818f140d25e65df8b5717d2272461489bc88d711b42358a2892ef127c2978b59013921b60ff886c92e7128425681e080471254011496f81da08d2453c2bd114d2266015847106ed0f5613a88988073019401c83d492d700a403d496780a601ea4abc49f17b50f261d48031079230ba1c0c4350701254e12482cd1909254618d8c5c929b0b0c41f48c3861a230a406c33902c9054e02a8152870700a41c147cd85a6203221dc43508751a76213869c860b0cdc3e642f5860a000c26182f50421096e019825a812f222404b45d186661742156c0ef0559094e0ac825292232444334401380260034052473d87f21cf21dfc0d7077d25262598464928b113c5c743818702111249fc435194105ae21a832d02d524ee0be893a87770cb45d9424b8776092a37ac4d30e4509be18f819b0dea09bc13d493b8302083249cc48709ad171e2618002877f0efc2e3466b87fe19aa498c3ff0f2d24b61ff876892530ffc3a4492588fa120413e426f863e09ba490c3210a0e158236dc17d0db524761bd801108c9092e1258c509233115423084d68b8f092c2e34187889e061a48ac3f30f2524460ba86568847109c21187b88f3b0fcc3ce46db82fe0772004c0090db61cd4004c17700111b6e0b986da8d4b00e4352809086030c041798282921f01ac03688628fa7) (ReplayFast.packedGroup 6 0xec048811d01320c1c17b82ff060610640be8021018e030c06081a104ae1a94066814301f6171443c82110382063c01689bd119223e450c892702f601641b4800a805b0e4446288f513722774491802d012605ec10c836a813307342a08025007601a4048836f060e10740be80c30182026401081a1077e30020d0c025060e0bdc0d081a7090e08420e6c1cd02660e8c5d28a1c8a7714ec29989fb04b228a22c1c53314e115060e68ba5110d14c6060809884f301642d241cd873a073213bc36f004a0c1c20e82f702fa030c0488099042200841df81a0839b04cc1cf888f00d21f040128133073e223c034803b06de05f423a81a7138204de0bd8257012204741b48307083a030406188fd119a026402c80210d4a031c495800b878e002a099c17d0902234a05dc21b0fc900960128bfb026e04cc01281cd0176222c1d18a34826f09e401281cd026614c451a81c913fe09dc10a8a3d026e30da10ac4ed149104a60288129042914c601281cd039209dc0be8475091609e4246802b1406295409e85e707d512362a2853f141d09e62468133004a07240e6817d143227ec50e8475091609e2246c133004a07240e6817d091a20d423a84b113fe272c51a41378c260abc03f813712e111d62a6854b06de252213cc541145109de09980250392073405d854d0a9605f4447888311160dbc259853108c904ce09980bb08ea221c13b8025039a223c24981c91106152c2a485830a82226c386850f04f20f0c5f9886a8b0700940e680bb0266223c0e488830a63122c4124475804a073405d8133111e0724441883509621b3213bc025039a02ec0998397111d04ce1cc8132830f13b452d4133804a07340e48187140604cc245854314a904ce01281cd0392061c501805506fe152c20a841904ee28740998a550a6e18e452c4133805600940e681c9140615342a585490e1a143c0c88279078624ac099807d0afa2e3444c84d7149909de01281cd0392280c41a84b10a7a29620c3c545004a061c41a84b1039226220c3c39b0926015401281c9030e27ec5dd802b0d8e184a0c3c153027a0e6c2498475030e09da23ac5bb0be1061e1eb80250736061c4a389ad0893152c25882a50a61061e1eb854b08ea30d451640eb8a9630d2012c0eb004a02ec43d8187137207540a989bc83ab0dbc2a6841d06121054207817d0a72274427d848b0891061e07581d5004a061c4de841506da05f4246840f0a9a107418484fb13a2096429989cc830f03ac01280bb10f6061c01389170692112629f89cc830f03ac0ea8025017621ec41a81d70a96152422489c50a7e061c4e6865b0e1911ae2a5887081d702ec075802508d614fc44d446b84b20752075c0eb16ae183c01281d5174a096424a81b307422eea0d9c53f145106c623683a1181d049629f8a4081d700941d181d50a9615240d88025174a03ac30982af0b16014c0ea8025174a032c30982af0c1e2efc0558be9092a06cc14380f3042e289447a81250c42251c035821f1432255c1eb8bab00f6009c491421f8a9a209a092ca250a9a26a451640eb88d6125425b40cb892a014c4ee825913e2087c23686110c262e341578c0f183208541e1891b023a011413980eb01962504092896484b3152c2a481b184ea1c320d6c0bf11a900960ea81d7017605f44f2888f138225b412c81b106da012441a848f095612a451a8a590c02253c2c185ab0c1223f401281ac8b0717bc60a41b183aa075c05d888f143a00ac12c896d138206b42d582af12cd06b6029854d035a296424e81b10366085c27084ab146a26542f8858312cd06b62a6854b09522e042708287042e06b212cc96d03aa075c05d888f1382014c4f28a51015616ac1578259143a162e015896684b3270402989e514a202ac2d582af0b160964466402580d6009401388cd17da24aa4b6c1d503ae02ec4acc88f174a0e7c50e49558a9a0c1c17f84ab0b5e08b4270493d873228d2363c2af00f51ac62a585270a520f5c143859083ab075405d81e483ab12e40ea464f8a3a2a020eac17d0902234c36386b103aa15342a5883508ca193c361c4f51491193e17f8303127a00ac1ca864f0552255418182ff0552147c361495593ea274424f86c3057e18bc540821b09d229d2327c93d072a152c2938529021204f432745918b22255a49ec4f514611b1e36380bb111e23c627a88a291a715342a5836f11a523962a6841d061210542078a2d14320dbc27d48258a82226a374c4a9112d1b3629d889e8d631ac44fd88350d8e12e450146b18176079405d88830d9a27fc1ca817d090212e44ec89b50a9a0c1c2a582ff08ca1ba41178a0b04361ac2374c4e914291b362a6854b02fa0dbc3638a030902234a363c0bb096a07921bac3a906e908561d082148bbf2e3426041d58176079425c81d487c30a4c1ef83e08a4728c41ca88a283ab05f418182ff054e02ec0f28481027615342a5883508ca105420c836f07da0c0c17f82a703aa177c291889f148a0e5451645238a460a3414989428bbf21ec4de83951371148e28e86c683ab105420c836f07da0c0c17f82a70d861b342918a1113a20a2c4ac413b8a96206205dc1cb03aa02ec09d8b2d06060bfc153841508320f94295413b936e04ea292c3e718010f8610d882a8013002437283b38e8205c43ca4389942a14ec54041998696))))) (q (q (q (ReplayFast.packedGroup 6 0x2a32094c34502d90496124831f193503365a4830481970a3410d81ae818f019c615409988de12da048c50d12a501ee23880cc809f013c55d83dd15d1013e1ed83d9157900c601b837680032e940004025942a151452d40238a8a281a005c217043d0006048800b0062130c0008023004a28d450e888f08e20264061817b0195009609980c71115008e0008091004628d404886c2804704cc000802314a22874015803108e2002c012830705fe27941e488cd009e01ec30680bf046501ee50189e514a2270424c821b027a18ba027c001026627940118a51143a09640278a551382014c05585df0b4d008e0008133030d00060008023144a13b451840238002008c048807b024a261203dc07b024b032c44b84ed1145032e005841505fe312403fc0c1053625ea03dc25901220492011c0010046024410a8a3c80470004018846900f60964011853f14e1008e2a684ab09c2085c027800b03aa014c011407b86de15342a5817d00f6123c232848b091901ee0188469001631b40188469001612dc30982af0016130409f813d00fd000601884690016124400080990252032c4ee887f13b200ac09b84b7171a184c157853f0bea08ac4f8802502fa122c547807a827f00944fd8a0f0bea2a3c48f4137892211a40058c6a819704a404c800b10fe013c06589b2825302444f04099801601d620a82ff02dd000601884c3004a04dc000803b00d2030404c8277128a0692000c137092200c4234800b02fa000444384b70c1e2d5c03a89b908ea122c0d94075843603ca027c025082a10642598c2500ea16c41508584800304dc0188469001600941e48129009e21941ea889b00022e343088c368003002c01283eb0a66000444f862915ea21ea027c00b08d20f2426c84c3004a00ac61b86110c262e34157804f0016009418382f70422068c46c8c19115209cc59541298062002c23483c9026e009461b86110c1e184c5c68b57055e05e40af8865118200ac0948651115a04fc10b821b0c1a22e209fc031098600940be80f3117211d45cc848b027e14d446c4179801630dc3088b8d092200c4012840f083222645f9886b151e0f343ff415f801630dc3088b8d004a057c2fa83c510d62a3c44d415f804a002c61b802b09b204dc30982af009d01ee23a8916809f0c1c17f80bf12ce01ec119804f0c1a23aa09bc03108d202440058a190792232461b86110c262e341578137111600ac05f807b009e23e209bc0911432009409b815f0bea2a3c493415f93fe286417b82ff081e106452083cd12e20d741e2834b0ff504de0488a1900160d9c5208c1902f2249a018c091134a002c012854d0a9605f41b7813302be28745268663090e233423a846513ca00c44e0848f0956294410d8309111e00ec0348137034d0c260298c6082bf0dbc2a6854b02fa057c2558465090e13b4536419f97f625520b7c0c1053625920afc19f02de057c1b48a5e82bf002c61b8611171a0da40af419f812205f451084870a7623920b7c36f0016153420e8309082a103c0be816f133a30dc243847509f6189c53a82590b0505be0b789e909e627da0b7c611171a002c012819f14be198c46a80310bea0fac0b7415f804a17d429f815e833f0dbc2a6841d0a960c2420a840f02fa067c25784fb1946122c29f8a62833f183c5ab836b06de0094183854b05ee105417f841902fa18342598c2500ea11d4651819f171e084404b810f07cd0dae18382f705fe08bc1b584f304222714061821b01e6224a1b5c00b004a03ec4ea43698a9a152449c40cd80620dd2048c091019a06cc20c840f079a0334005802502a60da43ff83c5078e226c0bc893486d31234066c0cd001600942078419143a02441e68a55078a1ffa0bcc02502f209cc2438099165508f60338207853e030443c861a839b25bc4c141a18a9612c42bf4091891602420bdc3c9119905e60228206819b05ec29a80cd02f6146424080910a7a30542f58b8d001628a45078179048e0f1c49a4179913213c40bc417b801605ec0d041c189e200120d0c37f0a96105420c8a2d094618e435889b882f71064207848101220f341bf800b004a15342a5841502fa05ec251863908ca068435889cc83430f14347417b89ea2a020bcca630a6a0012048c0250a961524547809082df29c4547893282bf24bc5478a62827f28b400283a911b903ee10d87e6819b13c447880c788b6026618382f719210246433850e8017002c0488ba5018e02643618090818f13d429140918122002c4ac4093927a223a048c09900160e8c00cc3971115002e005806300ca019c04c8091072e0264005806300ce0194061830700320bdc049894f08b613c4108409381220bfc20a816f0a9a152c20c817d0126270447589610902119425184a107da274411e89c88127024417f8307045a15342a58415060610640be809311fa23bc24084650946128415883ed12120f84481409381220bfc183822d0a9a152c0be80c702be024c10c822513ca27b424087e0818f0bfc20a816f0a9a152c181841902fa25d424084650946128415883ed02f225ea049c2ff060e08b417f841502de1cc2048c2ff060e08b420a816f11f226f44a589e112e208640af8730801700ec04c8025060e0bdc005836d08a606940618211051e13c409f8a3480170c1c20e800b005b030c298400b804a) (ReplayFast.packedGroup 6 0xc617b84f305d100b61cb89bc804b01d400c8007082a0bfc012803100ce00b409d896080cf105417f813b12e100c643d888b005b147428f8590804b0004012887b10ee227c445846f0d62115c374402580020094018802d08de11b42348993031e267a018c0010a96105417f898712c225bc15180c3170222e42e789c8805b000420e8415081e106401684210d62115c25489a2805b152c20a82ff005a25c44b782a301862e0446485cf147900b620a82ff0d62115c254807e804b00044e889ab148a0184237862909da29d200cc075005a2fec03380190342227c0008877082a0bfc439896f05360a7c56188970b9e21940128031188a221a012c001060e0bdc10680370049019e5fd83a3000e068403382ff082a25bc14f807509e601a420a82ff0536000418382f7041a009405f803480d300044d584091489019e0d080c6805b068420a82ff005a019c034828f12de031e29c897e80cf019c0e7830705fe081a03ac00b00ea03ac4d9402d87b2073c063806702fe0c1c20e82ff0606106401e823d005a316a075c1a10a7227d203ac001035601d40f080fb00ea21fc0148053092a218407582b3082a0bfc4b283a3027225bc03e86f70a7203bc0a0825b123501d603a83970a72278459689f48277030414d40fb8002262a075c00108de262a065c9050bad02762078419180501a620a841918860f9c2234065883a1054207841904321a8a02fc493013100de000887703fe224a01ac001006e00d44cf403783fe07f44684031912e000443b803708da15342a48c370c222e345d18031013a06340fa84d70906141444d405188e200dc0ff8cbc806b080445a400b89ea001e01a8a5b0016001c20a841900a204ec5f3805e80a3002c20a841907c62a040328051006a296c0058a49000e01a44ad8a8105fe0c0c1cc80cb1146275415881db05261fd2034c051006a296c0058a49000e2ebc4ea851f1812169c5d183990316228a032c03514b60f5c327805f8a96128c293405180a20f5c02f89d501d6193a02fc03514b6014402f8a7909420f5c2a5818680bf017c26c81ab060e0bfc4fb822f01f5017e1ec84d9035600d452d854d060e152c17f89f7045e086c357882880a300d452d800b1492001c028806914f2125c02f85f10b5a01944ea8061015627da040c4db0ff9019620a841900c9017e4ab838713aa017c5d7895a80d300d40404065975e06841f64051806a296c0058a49000e20040e889d513ee01844ab85f10b5a02ac2758a78806b014400381a113aa002c524806514f20e5c00089af08de00d2032c00b1492152c20a841900ca275431c805080cb01441cb845a806b115c4fb40258a3e204a005c00b1502105417f830308320094518803512b60f9c1ee844713aa0ac4149884b073a0e7c52d8bf9114500d60058a810a7231e452d402580160094252803480a314e45404035806a2a02012c00b1502009401ac53914b500962a6854b08fe00d45ce400b882a0bfc1c781cd0016296c2578c4d0a9a152c0348035114611fc1cf8a30801712bc005838d1145002e1c7895b000e00044d7802900a204ac1d1807d0af62d5c0d0846b13aa0a1c4714007800e2854012813b035d001e012806502fe071c5248475142a00044d7800b114600a423e847f14fa28c400385a30bca13020e3c3d900ca05fc0058a15000226bc2a683070a960bdc18181c714b6129c232847d08fe11ec4928a7d0a4629b44fb820d04be07fc40541c786fe01942a5841505fe0c0c20c81c70c720aaa0e3c065054a0e22032c287142a00044d7800b11460bfc18189d505520a9c1c78a49181216ac157838280172854183841505fe0c0c20c89f70016018c033806900ca242c11689d51492256c15382190516071c54083ed07be20aa005c00b13aa2fec2a5841508320d7c31c83e286bf2924065835f142a11240d7435f882a0bfc0e640cb87b205fc2a6854b072e0e4452d8a31094e11fc232400b942a002c4ad80cb149217fc2da85a71746062a065c2ff060606ac153846b12b606ac0008a15082a106454083e707ba2d8c0ef82ac80172854005838f035d002e50a89f70016169c5d181ab05ee0bfc1af8307149212040658a79045e086c0c5882f0696260a0c5c001135e0e5c1c88a5b146208fc0c788e1031629b20e3c0010a961f9440c81c6890328540d7c53d1501032e25486b1072e02062758a5a801715340058a4900c213140558081042e29e44d48a8080170e3c540849d051a032c0d7800b14f1116e25486b0807f0f641a081eb04922da437e815b05ea00fc010890f116d114e0fe85e887d70f6424380e680b70f6402d804687c31cbc0b986d287b70b9c1a843d98cd619e21e6c30516962ed21e4c0b910910f1e05c834517210f1618682c106a10ea61a28b3086ef110c094436d814e0db21bac33d17050dbe59b8b0b04362c621b6c90d10650ba618382e886d72dfc2ec43698636239a094c0b902510ba6000820c85430c8c269855a84ef0b0c2818311170a170c31a82e90bf109ce217856b09a632e212ccb7f16a508ae269858c843f15ac2fb421596ca1a820eac2d506c906ce196830d0ae6235a0d2c31116dd068e19d82a6830f149c327417b8662165a0bcc33f153905be19e8bc282bf11cc436413f868a1b7209ec39907460e7c593413787220e5c5454133873a)) (q (ReplayFast.packedGroup 6 0x50658d81ff160904b622a8011003e118c0be804d17c614440a0818b030e04b455781ff156104b60a181ff159a04b4542414395be04b4543414182fa2c6c0a08b0482770d8c08fc12f0302060c09d830b0cb204ec1ae814302ae004400b801f009a0b3c5f18119023e19120a1c17d12ba258c0a0c1ff0cb904ee1ad86db0cb104e609d8503027104be0018b77063204bc0a0835b0db6063436d868b08ba05fc2318183028505060a0817f02fa078432c41bb817208b20a0c31908aa118c28886770cca06b4200817f02fa2a4458d8b33160a2c34014855909c62ce2097c00316ee0c640a0812f06b6199422a84630a2219740dd81ad02fa2c120ddc1ad08aa118c28881bb12322c4a0ddc45508c614440fe80c3153d04be1b28011003e118c0be812f031a23a404784ef1142039458e8afb03a62aca0c6c36508aa05fc0c084630d161a442888503160e2c4458e84e5045e2c8410d8688825f11740bf8463030604bc474868b02870b1415c86470d1a063461182a8825f0d9422e845508c613bc450812f011e12f2097c011003e05f4072812f02861992097c17d025e192c12e8261160105060dd81410cb1050e5598ab704be2ab20a0c31908aa004400f8463028605fc0c0846302fa23a41b28141114213bc05e8ad915c22b245688aed045a2a8c12f82190d5506ee18c845502fe004400f846302fa19640ee814386b62f8c288817d028501360bf817d009905061b284ef08c605f454a8ae115920504450869904be2bb20d7c36509ea23a20d6c5030cf5068e0c08183063624ec2e3830a8343244433b419f81de0eb20ccc08f0db506360bf81830345062e34c85030d51061e32585030ca9059e34585030d21050e28b86648283050456481fd15b105061018201158904ee36085050d9d04e628086be811b02340c981dc822714343814069846601a411640fb826e2a2203ac001060e0ba410584e500e903ae329816081cf0d1405c816681bf0c344a640c78472188a05dc1eb172208b45ba83eb041502b626d85fa813f2d345da409d87b2247204bc3d91241024e1ec874481030f64349407f87b20baa03bc3d9015901d61ec809680d30f64073406787b2328a032c3d9072501761ec811280af0f6406f403787b2142a01ac3d90a0d00961ec8c9880470f645f2402187b22f5200cc3d908c9002e1ec8020800f001c00580190046152c20a84190c722632011cbfb000f002c25a8019000e000418382f7060600d40f18023006e015c01283a310ee226c1ce888709120d242798c1d04f621ac44988650426097410187da80af0e8c4414037874621ea012c00106060bdc27f827d096a078c17f83a310ee097c1cb802511160e3c153886f05161faa011c00b0032000401a8549000e0bdc181898d091a008c1a4827b17e1008e2a28001131e276444189b513f61254029820500a2282c2728022806b0064000800b096a077c0038075006a00e417f82f706ba017401b854500ad00de000830305ee09ec17f840f0a9210643f887ed055200dc032405d85ee0004181801904f60bfc1ae800b00ba01a43f6405d857a015e4ec839d00ce00f404e403585fe0bdc1ae8001096a077c20a8303054e03b401a807700fe27644da894300ba030c27684f300ae1694505407f80fe0d2c000830705ee13cc10687df0186015a03fc9b30516250203bc7f10f8a05d43fb403585fe0c0c1538001096a077c18382f7126e25944b08969018613cc145820b006a1f7203ac2ff0032000400584b503be1054181807500720a9c4b787f3126e2584145896880eb006400082f7060609ec3f7806980ca152c2078549083214442898489079d00de2898bf1079d009644f888305fe0c0c01b887a8017002c0124067833227ea032c00100ca263c4d38261122501965e0825f04c6247a02bc001006a262c45e820313d1009600c8007004a2794501897506960bfc17b835d0002266c18380c3119a082c0fe8756806f0aa404f4025804a00040f38a0313ca0bdc17f809312ea0d74380402585fe0c0c01b8bfb004a0aa201bc00103ce280c612802513822964146800103ce279418382ff035613b4528822f017500962a582ff06060e3c25782a70a510066003800b0032009444780c113ca0094447800113360c1c17b841505fe23f406188cd041625d40b681fd005a00044cd8143028a253c02b892a804b279401281a114b22fec51a8001133600a40dd4025938201dc00081e1133600a418382ff09da08bc528821b0ab2100c3f340198016001c00080750032009403b81e1074613b418382ff045e1f9c01b8081139100de000805300ca086c4d185e1035900c6029896a804b0094003800b00ea00640cf8031060e0bfc117800105ee21ec0f08897043613cc10680370fb100c6003801900ea105420c8b2d0062050c2924031833e0304061800100622584458895f00ca114a018c41505fe030c060816d060e0bdc000820b005a13cc01a402d87c21d8a012c00700ea00940188019005a0e5c4458a4509da019c4b889bd060e105417f8419045e28f410d87d900d214ac20186f902860f92034c41505fe0a8c16782d301da201437c81710f9100b60038075004a00c400c89a100020c1c17f802d072e265c237806709da13cc1178a3d147212fc10d86950a3e146c22640678002265c0ff84f31471) (q (ReplayFast.packedGroup 6 0xc656e802f80622a0c0178ae901562b9c6188aeb08de31240c78af1000a086c0ff84bf038e2a945f485a70b52185c5d185b90992131c0af8189047610b40198276838f00c40dec0c1150502ae0188a83015603ce0608aa4815700c454180ab01862a5a055c05900622a0c0178ae90ff216745ab80ab00c331245784031837a2bac0188ae7005200bc574806101e506f60188ae708f2014c24a83a100a218a4002812f89ce2bc2018c053005e2ba40188aeb025e02ac5f48af10b5e2a92097c0290b4e2e8c534815f152e311400240f398ea2a92030c21900c2057c00280f309e22baa079c495074203cc5ab81bc80c3014c2ce8b5701562fa457884eb15d500c60178ae918ea2a9411f8a9703fa09e40e7402f80c2071c018802f15060e54573823f152e07f427585a515e100c6018802f150500c60e38061039a2a5c0978473006200142718af0839b00a40e381d10af60ebc0e641d180c22d5c05581cf89d62bc20e3caeb039e127c12081c6839f0e5c57541c795d60e5c54b849f038e2a0c0de8b570c32073605f8aa4837b11bc0de41c788de127c0d781bd8c1e12da0d7cb57017a2fa4552402f893e030c0608a97154a07f4017852f12ee169c5738ba3187217f4575403180622f441d8418d8a8a2b8a0c1c2750895046e007800d023505660ac802505e902ee1a081eb045a06f42a48323017600940ac88b281770c8c2a4834103d60bd412880ba826f0e6409b4131800204c2048c3210121059e220880c80eb0bec03a41238572048a0a2c1ab0559050e06e826e82770cdc113412f805e2bba04fc331102901de16c87d480eb0c1c03b401f86760e12008c09f0c05001e32e80eb000e1974008831b035900460d68011003e1984638833d00ea050a003c65d000e03ae191818c800f03ac32e8669063624ec2618003025e13bc0c08183000e0c2c1ac88e90cb104be18d893b09a6130c46f83630cf6071c19d8667035e19ec22a84630a22051464a812f0275051622a84630a220cec22e852906ca0acc0b38144838f18ec316866d085a155c18a8665035f075432c41ad81d619a20d2c549119d04b609686a083470c3c32e418d89a624ea0c5c3230455050e19e81a28283327c2ea413989d60782075c0eb0c8a100433b412d8baa2d345a480e481d70504333812d0a3e03aa096c14108ba118c29440eb828603ac0a08667057a19ec1938347030605f457f8139025a0ee4070828104f613fc18f865d0cee2aac21389110b0207fc0d2412d8cf6115423186730a1e04b20a1c1410cce0af4075845d08c614b433a8521164a0d1c2b6413988aa118c2888665035a2c8a075c0eb027219d2075c1410cce0af433d83270622050c07781030cae03ac33b4187992e0a22075c347122210dc07541438cf619dc213814305b219620a1c1410cce0af433d83470cca0b740d682450b86033c0478148828319ec0a08657027219d408481870cca050c33b418782fe060c0be82cd10c60bbc13d80e11059050e213817506220b0c10a8b84828304e45a2867482730fcc33b412d8a022c8a08fc4271011046611c834c81cb197c4468b52813b1974322866104720b94026c5d516920c14338401d82fe06041a281ba802f118c00e833b08ba14a4072804d067a0cfc192817f002e007c04e82d505ae046408f867d08821a24323851f01e22afc10c821b195d047e33e86470a3e03c4560409d8cb205f400e82ef009a060c13d827d09fe039419f832508aa118c04e84b51952143c07086570882147c2b2863d0aea151c15f864481cb007419d8666809b007419d804d0d1a04b400e804d067a0cfc344867d0d0a1a2c0aa8441062e0392026c01d06760cf40a186ad0d761a6c09c812d0a9e047c22a84630a2205041ac88e9028205f42778187058a0134326418795fa2c440ff8b1c82830c5c0bf817d16362c340a0821b04b2154a0a1c12d0a9e047c00e833d0676117422a84630a5214440a186ab0572051628f8b2306b22cf20a1c45508c604b42a78511023e007409dc46306761174294817f0a3e2cf41b7835909d223a209cc01d067e195a096c01d067e195c00e812d067a1982096c01d067604e4096813b02860f343624143803e0cec00b833f0232118c22e8529064a050c325851f01e22af20a1c155048a241c2cb864882770134096801d067604ec346404d811e013209dc01d064a1a2c0aa813a827304b43328155003a0cec192813902862cd409d868c8287007419d832506b2066409d856b0d9504ee12289070d0904e60aa81390e3a04ea096c441003a0cec192863b025a1aec28f856909b61af2096c01d067618ec2208155025a3274333412d8d4e04b4364413b8d4e05cc32441398d9205cc326411f823e007427f82ef0ad6157421786650a0a19ca096c1e90626174208fc01d03160cfc19d833d025a047a097c5030d0104b62818664823f1b0434186cb0d6e0c4c0aa844101cb07a42e8401d800e007204ec2d511d1007604e8011003a005c0c08183063a0c2c0528046813b047c09d81430632039432e812f08c2117422a84630a2204b409c809d07a504b622a84630a2205f4061812c8287047c0c0801703061a7c18540e58022007c0a280e4827706bc32c412d825a080c1008af8825b2a640ff8a9a823f04bc08f813b06ca0c64096816708aa118c0be85110d0a) (ReplayFast.packedGroup 6 0x2437086df0daa110c5a286d900c70af4194851f015a0c14053863d0c8605a42e4857901de018a0d8c01d042106be20083ff0e2d06b628f870e834b13cc1064015802a21e20d1c31b09a613dc0eb820c8047008c10541a1993a1c420ccc4ed06e905660f5831b0bba05bc27281c90419003e007819302b1065621384250e4d00460088354822710bc089418f863e0a620c6c3f90f7106261fc87ac83070ffc1fc879a83030ffc3d0417f87f21e420bec3ff0f15058e1ff873680cf040c2218067155500ae0f5802a82bf10944984117886e164a087c117021e002a0acc25508b207120a9c40d07e104ee28c813a820f182c2bc88c281fb041c07e414589a62dd209ac40107f21ca2098c24f034904be1fc885c82570b5c6544121870a134c2b582a105f6083459a836504ea227207ec0fd0015047e19a8111815202b2079c51f17d63272022c0450351034e28280d304d103ae385816281a3176c5ad40cf86e60eaa064c1911685030e18287ae81830cf418d81eb053a2df205ec2d5044502ee15d861c8157029c0b7409d886a0e945da80a909b6166204cc32d061e0c1411c8b4080ff109c03f409789b60eea04ac5d50c560d442a1811e80ff2e242ec407d867205545a68b490522172a03dc24905961d6a03cc603083d01ce1de84fc80df14d42aa406d816a02c4005406b816a0442033c49b07c901962ea88f680c70a5c09382e704320d3a030c5bd0c76323a02fc3110d4101765a6859b0baa1904350853d1941016618888090a6e1a8202bc0cf029101560ca84bb03cd0066284801880a7109c63e8c9c80a30cb4188842706a214f42a18c73127d013e0808849028e02c405a8032809b0cdc26d8bb2809702e41184007800e02ea024c00702b100fe003803e807b001c04b403b800e01fa01cc00700cd00de0038064806b001c02e4033800e015a018c007006d00960038034803b001c0124019800e0062005c0070015005e19b85b2800f005c00e8007006219a40d6867701d6068c32282c706a217545a480330346191416383510baa2d2421a8567013a1364444403381d6327404e83410ccd00c6334801d000e19640cc82b305b200c433b8665061a05041a8403185a6199a00ec01d0cd2005e32c8017063605f40c0820d02fe00c427881e08063030c018401d868e06b41a38007034203ac32e81a3003a198411c80330cce0af400e8661009a0d3a019c01d0cc2118422e8463168a19c427085270cea136c28e8b16800f001c00b8032800f07d40034033865a19a2018c18102fa2e8400b402f884e0d52015c345034900a60ca858c804f079401d81de800b00a4575802715ce0e740148aeb031a00e4574803d004e2b9c0148aeb006600140158acb00a22b72015c03915d200f40138ae700522bac236802f1506012c5798031171a12dc30982af03620f0c0158275109a0122025c02f1506009c57385df0061012614283af154900f60148aeb092a00f201cc02915d6009c573802f02a62a0a018c6110afa009c573802f150600ac0148aeb186e0ebc5788aa50b5e054c574402f8e9200bc56a803115d22b740148aeb0926009c57381cb15960144002803389e62bda018c03d005f009c573802915d611b4017800515ba00c45748457025d00c656e80f3004e2b9c0148aeb08da01643148060805f009c573802915d6125423684b70c222e3403d8a970c1e06bc56e402989ea2bda013c029150600cc575802718262b52013cadd0062009c0198aeb00522a0c0248039009e0fa455e802f1596091c0a28ae2809300cc575802915060764025403180522a0c618803315d500a6013803315d600a4565824715c60d242a18af2805300cc575802915d20254024402980662bac1cc8055005200c455e812b00fa15f42bd8ba3177e30f424b8af115ba138c0af8004806300c456a802700662bac5d78ae300a60d24579405388ee00a41c1825f154d012e0188aca8067009c1a48032809300c456a4027804e2b7201ecbfb15a9009e0258aeb004e00f4565804906ce00ca024c18d15d500ce29f8af2804f00cc552804b15d62aa454180270092014c57483a315aa2a0c575828500c612ac57840539506012c575839b00922b540298aa9004e018c57884e7000a017c2c34063892a086c184405f8c260abc61f404980962bac01e8acb009214fc2a28af315c607240c1403d80662a940258aeb007a017c3088ba314d202fc54b405f95062bac031805f15d1018e017866f15a9017e1cd805e807b00bc56a8aeb007a2e8c308866f00c62ba201eca69017a2a5a019cba5159600bc56a8aa9006600f4002815f174618440258aeb00d6018e2498397013100f65d28acb005e2b540258aeb155200cc031821d15e212b410b8485188a2a5c53485a3055e0dec006803d03862e5c54181e700f20a7c55e406388a6018c54b406b97f62ba2031cc45000a057c0ff869680972aa40258aa515ba018c5748c311506009c04a8ad5005e2b2c0248b9f06fa01cc1e18abd024203242c4807915c615f40eb858f188222ba031caa9047e2a5c61c8ba5150602ac565404b95520304035806300de01b455e8a8315d22b54013804a81832e7c5748add01a22b2c0608a8312fa04c456a8aa9026a009c029839900fa15ec5ab83b1039d0346554823f18ea2a5c57481bd015704d41cc80d10381)))) (q (q (ReplayFast.packedGroup 6 0x12c03580e706e2042c0f8800b011603140208138822b1e542b180b5036a114409680b90096045426c843b11fd04b605a8451022306d42b1812d0e8102d622880b500122d143ca80c18ac61dcc3b187bb047220fa05ac7950ac602d45a2816f029e05c205ac773018202d43e740c1818204420b8c823036620ea0b7c811036620820a7c32d06a217545a48c8f01322d1442f409f848a0554176809e81ef0adc07b41478246159209ac08f16c104460b787ca81fb17b43c340f7858a20f205dc32702e202ea06fc3770f7503063b980c10e81019e04381ed01ad011601d804500cd02d61e6884280cf1b9419184d30efe1dcc37a87b700ce1d0406f87590dba0efc05a82fb0361037e1f787ba80cf0ca408887b080af019c3ac404584ae01144238625061a1e1c3b982450a3e08842ea834f0f620e9426d8305087a18f431f85c90aee0a5410c83b4808b1b943a7808f05a6305c0ca87ba80771b9406f804500ae00ea030c4f309da00f40f983a8807715243c380610efe0c8435c874102ae04fc07383450f7603bc1d682430e9e01dc18581f1007501863c3877f06421ae428f841b0c7a17243a7808f05b201843dd80f7048601dc0a7808f01de03f409380b3035608c427581e481ef0c9c14b80ef029d018607b83ef0486105c3db40578ec6095c423874f011e1e1c12280570e8204fc073819f0f75015e28f832d061a0554220841b0c7618f432185c10b9215e415a834f01de015c09a40458dca037c1e488ab065a1d0422080450efe02443db8429028e1eec03083a50f61051e166824902120f2c3a7404584ae06543dd81090e9e023c16981b51916051c0ee84bb008906561fa879e81bf1dcc06f87630d72064e06381738baa2d2418287b082df0f3440f413b8162023c06b814681bf1b940b78763047207a406f877f0e820924166810110920d0c15580a702761ec206fc2390e822d1406f416f82de1d8a06fc0df0f7505be00b87b081831ec416180c1176905ae5ae88490862071a0acc1eb02b1020e050801d01fa020c0a7415981ce0f241a280b901f203fc038801d165d02360da87cd03920b4c05b80b3011a002a06bc0d701ba002a0a9c0d70015050615c84068153174c05440cf86d6323a00bc1e90472110400b40a988520e94067401789b602a400b4035888600d209ac5d1048a0992098c4410656147c15e856f1942029c31e8643046217242bc81ab07b60a52030c3b700c1046611085d4822f07ac0db822904a60072014c32309aa00a2086c1eb068204c207dc13d01f503b60f8800a81832d3c1878329023101a60f88068807f15245b4803f0822201a038c0b910fa039a01bc61f006d01be0738129082a02e41a2815711be2df40b78b910182056403884df03890146188832d00a202542eb8b490c5a01bc49f40e58282229a03fc03102d501360cb81e6806300c42218129009901e600e814480631004368803100b30ffc11a4031809a100403c8059067210dc212844517660e0408b860309b2029c5a6872d01de1464018851f0db1016621b840100fe01e42008425067210dc02684450702180c302860b0c5a15e40728713026a016438240e5867210dc222860b0af218143168381035a016428f871480f301342008895086e01e403fc07f0dcd01e6369833d086e07ac03c407389be2212034c34117b100c63a3823705c62d245a6834111f61cb420d80e503e603bc28c81bf004a01cc01881530079000e37e826b0986135400186150c3e007405b806880f323ec03c404d81da1dac026810d1196043402680ed0f561e8c182863b0c5a0cfc41b8779168e1d2a086c10d01da1b7a086c0ed032a05cc39c40ed837a013407688cb021905e62b5831d0542134c1398211041a0f542458275035e068a076c0ed009a10040e981d102f2029c05686ff0e560dac0d040ed809a03b446f810d88020742076c1d70802013418d81d1067e110c41c80ed02f20d74086806d003a064c170819b041d07460e886d083af10040e9c04d168a0b2421281d10dd61bcc5c2862b16920c1437841d1823e1b820e7c2fb070906560e7876b032a073c02681d11196100439341d18f460f3439c4195839e06540e781d1168a109c19b8435088a2ecc30184db1692327442741d1839e074420086ee83a30f342008724839f10940e781bd086a0cdc2228bb30c06136c5a484010341064e0c9820e839f10945a281bd086a0cdc1c08bb3088a146426c8603039e0ffc20086ec839f2d3432f872d01de0fa45fd836c839b180c5a483050e75072e01284fc801f10041ff83f90e410036006800e815b0cdc05640f3866603ca069c2c701a505161918144839307ac1b8403f863e00fa0e3c0a7002d070e19184d30ac106be22f851482d30c443d541358e321c7c03f86fa812f147c1c0404d826a01340b481af012e06562008708812f10043928195012d06be0268169037a10040d786e083830ca40e04135826a05ae20086de826b01340b48135084a05ac3b68433088a182c2bc86d50ea60c3c19685b682d710940d7875d061e08e40b541c184720d4a09ac425009a05a40e0832d0dc210d4222860b0af20f143bd86f5026907060268169035e06f620086d4835f109404b404d88021c6c383871902d210940264177857a32741ab80c6806b00d407640c7861e031a0b4c1af02ee) (ReplayFast.packedGroup 6 0x15401b8021061e03943c4403780b601541878033004a10dc07083210a1a17dc3918113006e139419586b307a60acc23386a106020a0c2ea82f9169a03aa02ac05b0066009402e805500a21d9202ec5f70e46024427281310ea9016e0198cb302f900de026808f05b2152419085f70e46105c27284ef099e14ac17c809f006d013616c8249036a1f3408288bf001602cc2cf4025812a001439e8061061e10dc02d83210a9200cc1fc805d01ca2cfc3c180ef059a009403d804c80c3016c019836102fd0136026814c80b7108c019818d196601440bf404d84920b340264055884e1d92026c5c5004b092408280d702b601a2002c033000a006607380ff01f20f2405c83450112023c00c40058066039c00282d907920d14094840b082602e443e80c503e2004c0c140058252102c05c800506420134039805500c20094265855e809b00cc07380ff01f20f2405c834502a2037400c4005806601342b68ae507920d1436e852b0a7a001202ac55d09e61582026c34516f200ca01bc1e503ce06dc02d803703ca002c04980810372220403a83c1039500fe07d813d026e04ca01bc08b009900c61a2815703d6067418f8037078d0066076887880230fcc496802900221cfc3d3811f0f5d0046008802900b1004600c805500620b5c1df8425063224b4014807f086e0cd4095835d00220be401f807d01c22d7c0a5827f011203bc27f808302c231942ca806d013501f62128011031100fe01882d706320d7417c8a65025600fc03e809587f21d7a03ec425002207a43d985d9062e18ac03e83f90f0501fe212807e80ab00a402c892d00aa00a439c403f81c200fa03fc435039a111200cc019125a00a403f80950e7e05d421280110f5d025600c879280ff00643d34055879a1e8a00cc0a3014a24b400c8175084a00441ff87988033028c052892d016a02a4060807f066a05d40b48019169a030a00cc0e10baa0d4415980950322063c047822300aa1fa426684b90031030e0ba8bb507fe216204ac095100503060b48175125a0cd40608b4d176a1e8a060c5d50382025440e40a9815224b205ac07f022602a60ba83cd025d0296051892d0f1e047c3c640a38052016401480a3015202943e9805081531d0c052c07f02261cf2051c0290e69026e1ff885a80f30224005404585ae038418c8b7905f200fe05a8b5e805300fc0228439005201e2022c029008900fe014803f0ee901b631684c30aa1010607180ae805300fc01988690052245201fc03f0ece00fc036877b008201e61f9877c80db00fc022c4010dad01063ac8779014e02b201fc03f037a00a41f98770807f00cc01e80290082011401f86f500930fcc1fc87b4807f14ac1a3856d007e0af428f8b2505b20fcc3a6404587e61d82020c177007f0fcc3c2403d8686092442482cd02020bf4035813a8067100403f83f30dc500b6085824a8057030c1b587a6805301b406e806d020602240a44021884e014200ac0a50189001e051860680071d3c01680070322000c02284d301921f8c1d381ed014600d401e4003800e00b41918549002a00840f58891067a000a010c015018e00b200ac741008a005408e800901f90056003802d007e0b24022811d001200cc3a04007800e225400380150efe15ac01682a104e6011408e84f901d203dc022802d04e623cc3c3851f01822ad200ac02d000e0cec2b588da800f00b40248045023a001c3c380150012037c3bf4015828a062c020800703d60c8c0ab83a901720d1401584dd045a005408b8029004101263ca877f005a01140248625061a1dcc03c842f038613fc3c387b10a3e048c1824079808a01243b982c1061a1e1c3db824501a608842df40498f2a011402483b3168a00f2024c77f0ee60cb402281730789011601683230dca048401686e5008a05643a0802d0092011401f814501361bd43c3851f08361ea43db87b101521e7a024c02d0dca01140c58185000e211c0ac8049085e1e5401681c309fe03643e887d70f9e10f403c40d98f0e1dfc220802d038613fc03cc30d0a3e099c31b8ca0809300b4372804502b2001c423818b030a1e543a0877f061a11043c387b70a3e091428286311941001e00380b700f2012408640458f2a01143d440c78ad60d94060c1cf02f101b63ac83bf00d900f61fb87ba80671dcc1e687b0805b1d8c0168033043e15ac65383fa806700cc3ca403b89da0ea2019c03b005a00cc2fb83fc806700ec08e8033018e1ad401e837703261dca01ec0c70f0e055c01683210f76030407a812901720d14121840b0e9e220403984f30079031e5a282c7018204b43a7403380661e5205ac08f0b8900ce019811d007500ce3728033001221d2019c6e5006600243b9874f058e0442019c6e502e608e418782c70c45004e00980a500661f0a04fc0b3190d019612780d9192500b601680650ad62cd43a74065805a04743ca803b80761ea2016c0651196027c3e580b5102e2044372802d02f5027e0638065063a15ac465877f06661b941898c710a3e1dcc0f4809f0e81037e0bd8740818f02d43c340658ec61dfc3ca8065016a1e1c12286b50dca031c07a80df0ee5031e1898119018d01963ca80b500121ad416f8ad7022a1a1c45583130f0e09142e58064822b07e40fd81f715262b841048ac6816b007c3a780b5022a0024096c1b50172)) (q (ReplayFast.packedGroup 6 0x138200bc00d00f1004600d802f0032015c00e8011009a0172008c01b005e006402b801d002201b4000801700790076000800300aa007c004800d00b6014c00e8304803f000401e801f001a014c04c805a803f000400d802f0032015c01e806d003e08e4029807b00b9007e00080030f8d006e000803d004201b400d801780a6005c02d401b8002007c01080090032015c036801b0212008c3158b4916a61364014805c8047000c01380548043000412b801900ae2d14027401f800200f41618001007a000c02a804700c5006e12b8001009d0066024801f000200f415e8001007a00340298239064e0a1c03a40018032015c00d82b9057e00bc0348003000221a402a8067003f01b464a801d8c7618b4013401b804201b419f80190006012402d843d00360004034801f0039006e00c80570062014c033801b03d201745a3802f00a210142e840218032015c0108245005e000c02a82e7088205745a8863b0c5a10ac0308039004601a400080448073006402b803100a611040108245005e2d44320859b0c7a1724039812702ce017410c822505aa07542768b0e80430124220815502ba006402b803100a60cbc0398b510c7618f42e48297004601a4000806700360082018c049006218ac5a4801900ae2d6c02d4031804e019c5be82b3000201a400c805700e60ccc006806d00463254220863d0c8217242cd812702ca06ac05540278bb2018a00fcb4700b9006600f801900a900165a283f7000900660258053059200bc34e8b85003218aa011c05701e201b200ec07300b6015c0178503087a0c5402c401b862e019a00cc0cd00b5005616980388027000c2b6400b81160214005400f803a008a006c013001a0064007400d802600341bb80e70172031400d837905e601941c580770bc5004e006802700de0d1405c816d0816104c1bb80e70076031400d81f1002a004c08d401b801a009c073803106ee01bc05c838b075201c427582db007e006c00a403b801a009c1bb80b9068a05b4205841301ce006408d80d507a20f3c244837a806300341a2835d06ca0bcc01d400d808600c41bb8003007a01540318005001a019a021c377009d00fe03280c5008600fa03bc4f5007d01661998146808f0cb402c4029868200a2006c32d019d0006000808f00b90006000800d017a0172006c4f500ed00064a88003063600045ef80490d3a0142000c077063601f40f581a500fa0b6c03b835912a201fc276800103d60c6c633867f008e113c185800d034d01fe03e819900ed01f64a8807980921a74001805080ef2cd402e4071867a01c203ac03d00ae016c18880d080e7147c02b404b859200bc031804900ea2402013c02700e60cf4025881b00f101d601380730a320cf403b82f300f218ac5a4807480f3039c5cc81ba80ef18ac5a480730a320cf41ae804b00eb106c036402791760b3c0da807305920cf41ae8b7d183e0bcc1b88cad016612a427481df004e06a40878c20809702e46138075053e0bcc02584ed18e101d61a080b9184e0a7c0dd407380e60b3c02e407385920d040398bdf05e20bcc18e82ab0752319c07780a700aa00bc03681670b2a00ce316803280e713b41b24059861e032c1a8404980060152020c31f03360102012c52b004a2cea01bc049006d011e05b80bf008d00e602c819100720494050808702a5001600287ba80db00143a04069800a1b92033c0050ec50196002879e80c700143d44061800a1eda02ec0050e9d016e00287b080b3064418f8b6d00ce02ba02bc0050f0d00e618f82d911da050c03b84b9049a00e202ac0050f7d014e002877280a300143b987870f7e05043bf404f806e00f60028794806f000c01780050f760cb4647863b0c5a00143df80338d3a2e12017c0050efd00ae38985d4800700140014029836a231a012c00510a100860f48570800b00cc0028929004a0ffc39b823500421e5c19c84d1084a025c3c04025925200141b48159004a0ffc3c087690f321e5c3c5806308861e72012c101026900863b487990e6e08d404e8796801b066c006400f801e0fea008c3c900790016008800500420ffc11a8777106e18cc2f9802f0f3100860108929166a15ac0c0402182fa00ac014815f004a10dc0108444804b0014012402b82ea00a60088162804b0ffc3bb40218656041a008c3f30022009401080490f0a0f240154011804a0044029802880571d84015877080230fcc01280210092001409480e7086203bc0088055101d004602a801110810096010804900a20fcc012805900ae013c01b40598792015e42988cb10890096010804907e601441a3878510920f2405387610f5e00943b8404f909201ac08082d10162019403c804e80a3008402483f3000a015c3de805111961e4a028c0510ee1015e1bb80e70efa03bc02ac2b9048a03ca028c1770ec101261dc805680430fe43d280210eb204fc053876f015a1eb201bc849168a029c42a8831015a215a012c1e909b602b40b582390f1900861f987b4800b00cc12b8005005204a420a840b082602e400c83450dba055c02480e116be0f441368271061607c400980c4800b0164002401186d62d42002c257002200840128005006e1cbc18780550fa601443a14055806602440728732806f0084019800519661cd2010c02500b600dc0108033009a02443a8403780b6) (q (ReplayFast.packedGroup 3 0x14c02d800300aa0c14019863a8017001c0088067011a0172003c001007a000c02a831100ae016c002806d087e02ec034801100ce018c34e83a516b6061c452863b00c200bc2e6862d01c215542ab84ff098631ec1e94005800e016c0068053060a18ec3168001007a000c02a8311085601840058037000a01a2005c05b001a014c182863b0c5a000c02a8001007a0c442158061000e0044033831f005a01ac02e82cb03220104007400780b6003402983050c7618b426d8001007a000c02a83110022019c02e80130856018400b81910d3a15542ab84ff09861f8c00380c90b420e9c05081ef01b600d4005802512e6) (ReplayFast.packedGroup 2 0x16001c00880670002005402e40018002001c0058249000a01b402d800900060f3415980530eb60172005c02f000a000401e800b00d200241608003800e0014036805b000601540088067000200f41e6805f0056014a005c02f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20148 : (runProg 6 (evenMask 217) (s20148,get4 s20148 0) p20148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5376 u20 20) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z6510,Z1111,Z1111⟩,(R u60 (R u44 Z2261 44) 60),Z3756⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z5986,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1357,(R Z6712 u64 64),Z1357,Z1357⟩,(R u113 Z2552 113),Z4202⟩,⟨⟨Z544,Z6154,Z544,Z544⟩,⟨(R u93 Z1493 93),Z7558,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u60 Z2958 60),Z4960⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6346 u64 64) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1771,Z3357,(R (R (R Z5128 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5494 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,Z6552,Z1161,Z1161⟩,(R u109 Z2328 109),Z3854⟩,⟨⟨(R u72 Z276 72),(R Z6026 u64 64),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,(R (R Z7070 u80 80) u88 88),Z1395,Z1395⟩,(R u113 Z2602 113),(R Z4334 u102 102)⟩,⟨⟨Z567,Z6194,Z567,Z567⟩,⟨(R u93 Z1533 93),Z7727,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u60 Z3009 60),(R Z5014 u100 100)⟩,⟨⟨Z930,Z6386,Z930,Z930⟩,Z1834,Z3491,(R (R (R Z5155 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5619 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z6592,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,(R u63 (R u45 Z2398 45) 63),Z3885⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z6060,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1425,(R Z7341 u88 88),Z1425,Z1425⟩,(R u113 Z2708 113),Z4462⟩,⟨⟨Z594,(R Z6248 u88 88),Z594,Z594⟩,(R u93 Z1590 93),(R u60 Z3067 60),(R (R (R Z5068 u14 14) u78 78) u112 112)⟩,⟨⟨Z983,Z6428,Z983,Z983⟩,(R u109 Z2128 109),Z3564,(R Z5193 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5906 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z6678,Z1323,Z1323⟩,(R u113 Z2517 113),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z501,(R Z6100 u64 64),Z501,Z501⟩,⟨(R Z1463 u124 124),(R Z7439 u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R (R Z2839 u103 103) u127 127),(R (R (R Z4913 u14 14) u78 78) u103 103)⟩,⟨⟨Z747,(R Z6300 u80 80),Z747,Z747⟩,(R Z1655 u80 80),Z3209,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),(R Z6460 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2235,Z3633,(R (R Z5317 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5423 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1140,Z6518,Z1140,Z1140⟩,(R (R u45 Z2312 45) u61 61),Z3763⟩,⟨⟨(R u72 Z178 72),Z5994,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1363,Z6839,Z1363,Z1363⟩,(R u113 Z2556 113),(R Z4258 u20 20)⟩,⟨⟨Z548,Z6164,Z548,Z548⟩,⟨(R u93 Z1498 93),Z7625,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2982,(R Z4970 u102 102)⟩,⟨⟨(R Z905 u20 20),(R Z6354 u88 88),(R Z905 u20 20),(R Z905 u20 20)⟩,Z1791,Z3378,(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5524 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,Z6560,Z1192,Z1192⟩,(R u45 Z2334 45),Z3868⟩,⟨⟨Z320,Z6036,Z320,Z320⟩,⟨Z1408,(R Z7200 u80 80),Z1408,Z1408⟩,(R u113 Z2612 113),Z4362⟩,⟨⟨Z573,Z6210,Z573,Z573⟩,⟨(R u29 Z1555 29),Z7761,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z3047 u124 124) u127 127),(R Z5029 u103 103)⟩,⟨⟨Z934,Z6394,Z934,Z934⟩,Z1943,Z3501,(R (R (R (R Z5160 u14 14) u78 78) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5664 u100 100) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z6600 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2492 49),Z4062⟩,⟨⟨(R u1 Z408 1),Z6068,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R Z7406 u80 80),Z1440,Z1440⟩,(R Z2757 u56 56),(R Z4494 u112 112)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6258,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1611,(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100)⟩,⟨⟨Z1017,Z6436,Z1017,Z1017⟩,Z2156,Z3575,Z5208⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5962,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z6684,Z1330,Z1330⟩,(R u49 Z2523 49),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R Z508 u78 78),Z6118,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1473 29),(R Z7459 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 Z2871 120),Z4922⟩,⟨⟨(R Z772 u80 80),(R Z6308 u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 (R Z3237 u61 61) 63),(R (R (R Z5105 u14 14) u78 78) u100 100)⟩,⟨⟨(R u29 Z1044 29),(R Z6476 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2239 u108 108),Z3642,(R (R Z5332 u20 20) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5438 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),Z6528,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2317 109),Z3794⟩,⟨⟨(R Z191 u100 100),Z6010,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1376,(R Z6882 u64 64),Z1376,Z1376⟩,(R u49 Z2576 49),(R Z4306 u20 20)⟩,⟨⟨Z555,Z6178,Z555,Z555⟩,⟨(R u29 Z1504 29),(R Z7640 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2994 u124 124),(R Z4994 u103 103)⟩,⟨⟨Z920,Z6362,Z920,Z920⟩,(R u44 Z1820 44),Z3417,(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),(R Z6568 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2382,Z3876⟩,⟨⟨(R u72 Z328 72),(R Z6044 u80 80),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,(R (R Z7237 u64 64) u88 88),Z1412,Z1412⟩,(R u113 Z2616 113),(R Z4384 u100 100)⟩,⟨⟨(R u44 Z578 44),Z6218,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1565 29),Z7846,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z3051 u127 127),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R Z959 u20 20),(R Z6402 u88 88),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1994,Z3528,(R (R (R (R Z5167 u14 14) u78 78) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5693 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z6660,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2508 113),Z4094⟩,⟨⟨Z462,Z6084,Z462,Z462⟩,⟨Z1445,(R Z7418 u80 80),Z1445,Z1445⟩,(R u120 Z2773 120),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6274,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z1629 u64 64),(R (R Z3179 u61 61) u64 64),(R (R (R Z5086 u14 14) u20 20) u78 78)⟩,⟨⟨Z1024,Z6444,Z1024,Z1024⟩,(R Z2185 u108 108),Z3596,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5970 u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1346,Z6692,Z1346,Z1346⟩,(R u49 Z2528 49),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z518,Z6128,Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z7484 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u120 (R u104 Z2878 104) 120),(R Z4929 u103 103)⟩,⟨⟨Z783,(R Z6316 u80 80),Z783,Z783⟩,Z1712,Z3323,(R (R Z5109 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z6484 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u44 Z2247 44),Z3651,(R Z5352 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5464 u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z6536,Z1154,Z1154⟩,(R u109 Z2323 109),Z3813⟩,⟨⟨Z244,Z6018,Z244,Z244⟩,⟨Z1384,Z6956,Z1384,Z1384⟩,(R u49 Z2588 49),Z4318⟩,⟨⟨Z559,(R Z6186 u88 88),Z559,Z559⟩,⟨(R u93 Z1527 93),(R Z7685 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2999,(R Z5003 u102 102)⟩,⟨⟨Z924,Z6378,Z924,Z924⟩,(R u44 Z1827 44),Z3464,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5560 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,Z6584,Z1203,Z1203⟩,(R u45 Z2393 45),Z3881⟩,⟨⟨(R u72 Z334 72),Z6052,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u60 Z1417 60),Z7285,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u120 Z2661 120),Z4416⟩,⟨⟨(R u44 Z583 44),Z6238,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7850 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u60 (R u44 Z3060 44) 60),(R (R (R Z5064 u14 14) u78 78) u102 102)⟩,⟨⟨Z969,Z6412,Z969,Z969⟩,(R u109 Z2110 109),Z3547,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,Z6668,Z1309,Z1309⟩,(R u113 Z2512 113),(R (R (R Z4126 u14 14) u20 20) u78 78)⟩,⟨⟨Z489,Z6092,Z489,Z489⟩,⟨Z1453,(R (R Z7429 u80 80) u88 88),Z1453,Z1453⟩,Z2787,(R (R Z4909 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6288,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1639,Z3195,(R (R (R Z5092 u14 14) u78 78) u100 100)⟩,⟨⟨Z1031,(R Z6452 u88 88),Z1031,Z1031⟩,(R u44 Z2197 44),Z3618,(R Z5313 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5978,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1353,(R Z6700 u64 64),Z1353,Z1353⟩,(R u49 Z2532 49),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨Z539,Z6136,Z539,Z539⟩,⟨(R u93 Z1489 93),(R Z7509 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2921 113),Z4952⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6334 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1760 u100 100) u102 102),Z3339,(R (R (R Z5118 u14 14) u78 78) u102 102)⟩,⟨⟨Z1098,Z6494,Z1098,Z1098⟩,(R u60 (R u44 Z2254 44) 60),Z3682,(R (R Z5363 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5388 u20 20) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z6512,Z1114,Z1114⟩,(R u60 (R u44 Z2262 44) 60),Z3758⟩,⟨⟨(R u72 Z172 72),Z5988,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1358,(R Z6791 u80 80),Z1358,Z1358⟩,(R u113 Z2553 113),Z4246⟩,⟨⟨Z545,Z6156,Z545,Z545⟩,⟨(R u93 Z1495 93),Z7559,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u60 Z2959 60),(R Z4961 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6348 u64 64) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1772,Z3359,(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5516 u112 112),Z35,Z35⟩,⟨Z1165,Z6554,Z1165,Z1165⟩,(R u45 Z2330 45),Z3860⟩,⟨⟨(R u72 Z285 72),(R Z6028 u64 64),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1396,(R Z7077 u80 80),Z1396,Z1396⟩,(R u113 Z2603 113),(R Z4336 u102 102)⟩,⟨⟨(R u44 Z569 44),Z6196,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1535 93),Z7730,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u63 Z3018 63),(R (R Z5016 u100 100) u112 112)⟩,⟨⟨Z931,Z6388,Z931,Z931⟩,(R u44 Z1838 44),Z3495,(R (R (R (R Z5157 u14 14) u78 78) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5627 u103 103) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z6594,Z1254,Z1254⟩,(R u109 Z2421 109),Z3886⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z6062,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u60 Z1426 60),Z7390,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2734,(R Z4476 u100 100)⟩,⟨⟨Z599,Z6252,Z599,Z599⟩,(R u93 Z1591 93),(R u60 (R u44 Z3068 44) 60),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨Z985,Z6430,Z985,Z985⟩,Z2136,Z3566,(R Z5194 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5954,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,Z6680,Z1327,Z1327⟩,(R u113 Z2519 113),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z505,Z6106,Z505,Z505⟩,⟨(R Z1465 u124 124),(R Z7442 u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u120 Z2867 120),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨Z748,(R (R Z6302 u80 80) u88 88),Z748,Z748⟩,(R (R Z1656 u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5097 u14 14) u78 78) u112 112)⟩,⟨⟨Z1039,(R Z6470 u88 88),Z1039,Z1039⟩,(R Z2236 u108 108),Z3635,(R (R Z5318 u20 20) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5433 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),Z6520,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2313 109),Z3764⟩,⟨⟨(R u72 Z179 72),Z5996,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1368,Z6842,Z1368,Z1368⟩,(R u113 Z2557 113),(R Z4262 u20 20)⟩,⟨⟨Z550,(R Z6168 u64 64),Z550,Z550⟩,⟨(R u93 Z1499 93),Z7630,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2990,(R Z4971 u103 103)⟩,⟨⟨(R Z906 u20 20),(R Z6356 u88 88),(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z1813 u100 100) u103 103),Z3382,(R (R (R Z5138 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5526,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6562,Z1193,Z1193⟩,(R u45 Z2335 45),Z3873⟩,⟨⟨(R Z323 u8 8),Z6038,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1409,(R (R Z7201 u64 64) u80 80),Z1409,Z1409⟩,(R u113 Z2613 113),Z4370⟩,⟨⟨(R u44 Z574 44),Z6212,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1556 29),Z7789,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z3048 u124 124) u127 127),(R Z5034 u103 103)⟩,⟨⟨Z936,Z6396,Z936,Z936⟩,(R Z1946 u40 40),Z3505,(R (R (R Z5163 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z5666 u100 100),Z87,Z87⟩,⟨(R u93 Z1286 93),Z6654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2493 49),Z4070⟩,⟨⟨(R u65 Z434 65),Z6078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1441,(R Z7409 u80 80),Z1441,Z1441⟩,(R u120 Z2762 120),Z4506⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6260,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1623,(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u102 102)⟩,⟨⟨Z1018,Z6438,Z1018,Z1018⟩,Z2182,Z3589,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5964,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,(R Z6686 u64 64),Z1335,Z1335⟩,(R u49 Z2524 49),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨Z509,Z6120,Z509,Z509⟩,⟨(R u29 Z1477 29),(R Z7477 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 (R u104 Z2872 104) 120),Z4924⟩,⟨⟨(R Z773 u80 80),(R Z6310 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z3305 120),(R (R (R Z5106 u14 14) u78 78) u102 102)⟩,⟨⟨(R u93 Z1070 93),(R Z6478 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2240 u108 108),Z3644,(R Z5340 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5444 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z6530 u64 64),Z1146,Z1146⟩,(R u109 Z2318 109),Z3799⟩,⟨⟨(R u1 Z195 1),Z6012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R Z6935 u80 80),Z1380,Z1380⟩,(R u49 Z2578 49),Z4314⟩,⟨⟨Z556,Z6180,Z556,Z556⟩,⟨(R u29 Z1505 29),(R Z7679 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2995 u124 124),(R Z4997 u112 112)⟩,⟨⟨Z921,Z6364,Z921,Z921⟩,Z1821,Z3460,(R (R Z5142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5543 u100 100) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),Z6578,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2384 45),Z3878⟩,⟨⟨(R u72 Z329 72),Z6046,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1413,Z7243,Z1413,Z1413⟩,(R u113 Z2617 113),(R Z4388 u102 102)⟩,⟨⟨Z579,Z6220,Z579,Z579⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7847 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u60 Z3054 60),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R Z960 u20 20),(R Z6404 u88 88),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1996,Z3540,(R (R (R Z5170 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z6662,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2509 113),Z4096⟩,⟨⟨Z475,Z6086,Z475,Z475⟩,⟨Z1447,(R Z7419 u80 80),Z1447,Z1447⟩,(R u120 Z2775 120),(R (R Z4906 u14 14) u78 78)⟩,⟨⟨Z618,Z6278,Z618,Z618⟩,(R Z1630 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z1025,(R Z6446 u64 64),Z1025,Z1025⟩,(R Z2186 u108 108),Z3613,(R Z5283 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5972 u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z6694,Z1347,Z1347⟩,(R u49 Z2529 49),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z519,Z6130,Z519,Z519⟩,⟨(R u93 Z1486 93),(R Z7486 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 (R u104 Z2880 104) 120),Z4935⟩,⟨⟨Z784,(R Z6326 u80 80),Z784,Z784⟩,Z1723,Z3325,(R (R (R Z5110 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1083 93),(R Z6486 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u60 (R u44 Z2248 44) 60),Z3672,(R (R Z5353 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5473 u102 102) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z6546,Z1155,Z1155⟩,(R u109 Z2324 109),Z3816⟩,⟨⟨Z247,Z6020,Z247,Z247⟩,⟨Z1385,(R Z6979 u88 88),Z1385,Z1385⟩,(R u49 Z2589 49),Z4322⟩,⟨⟨Z562,(R Z6188 u88 88),Z562,Z562⟩,⟨(R u93 Z1528 93),(R (R Z7686 u64 64) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u63 (R u60 Z3000 60) 63),(R Z5004 u103 103)⟩,⟨⟨Z926,Z6380,Z926,Z926⟩,Z1828,Z3465,(R (R (R Z5150 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5572 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6586,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u63 (R u45 Z2394 45) 63),Z3882⟩,⟨⟨(R Z352 u103 103),(R Z6054 u88 88),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1419,(R Z7298 u80 80),Z1419,Z1419⟩,(R u120 Z2667 120),Z4422⟩,⟨⟨(R u44 Z584 44),Z6242,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1580 93),(R Z7851 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u60 Z3061 60),(R (R (R Z5065 u14 14) u78 78) u103 103)⟩,⟨⟨Z970,Z6414,Z970,Z970⟩,(R u109 Z2116 109),Z3550,(R (R (R Z5178 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5766 u100 100) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1315,(R Z6672 u64 64),Z1315,Z1315⟩,(R u113 Z2513 113),(R (R (R Z4128 u14 14) u20 20) u78 78)⟩,⟨⟨Z495,Z6094,Z495,Z495⟩,⟨Z1456,(R (R Z7430 u80 80) u88 88),Z1456,Z1456⟩,(R u63 Z2807 63),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6292 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1645,Z3206,(R (R (R Z5093 u14 14) u78 78) u102 102)⟩,⟨⟨Z1035,(R Z6454 u88 88),Z1035,Z1035⟩,(R u44 Z2198 44),Z3619,(R Z5314 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5980,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1354,(R Z6706 u64 64),Z1354,Z1354⟩,(R u113 Z2549 113),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z541,Z6146,Z541,Z541⟩,⟨(R u93 Z1490 93),Z7517,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2933 113),Z4955⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6336 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1761 u100 100) u102 102),Z3351,(R (R (R Z5119 u14 14) u78 78) u103 103)⟩,⟨⟨Z1099,Z6496,Z1099,Z1099⟩,(R u60 (R u44 Z2256 44) 60),Z3684,(R Z5366 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1119,Z6514,Z1119,Z1119⟩,(R u45 Z2301 45),Z3759⟩,⟨⟨(R u72 Z173 72),Z5990,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1359,(R Z6805 u64 64),Z1359,Z1359⟩,(R u113 Z2554 113),(R Z4254 u20 20)⟩,⟨⟨Z546,Z6158,Z546,Z546⟩,⟨(R u93 Z1496 93),(R Z7565 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u60 Z2962 60),Z4964⟩,⟨⟨Z883,Z6350,Z883,Z883⟩,Z1788,Z3372,(R (R Z5132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6556,Z1167,Z1167⟩,(R u45 Z2331 45),Z3861⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z6030,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1406,(R Z7080 u80 80),Z1406,Z1406⟩,(R u113 Z2604 113),(R Z4340 u103 103)⟩,⟨⟨Z570,Z6198,Z570,Z570⟩,⟨Z1553,(R Z7732 u64 64),Z1553,Z1553⟩,Z3045,(R (R Z5021 u102 102) u103 103)⟩,⟨⟨Z932,Z6390,Z932,Z932⟩,(R u45 Z1873 45),Z3498,(R (R (R Z5158 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5657,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z6596,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2459 u40 40) u64 64),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z6064,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u60 Z1429 60),(R (R Z7399 u80 80) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2754,(R Z4482 u103 103)⟩,⟨⟨Z605,Z6254,Z605,Z605⟩,(R u93 Z1593 93),(R u60 (R u44 Z3072 44) 60),(R (R (R Z5073 u14 14) u20 20) u78 78)⟩,⟨⟨Z986,Z6432,Z986,Z986⟩,(R u44 Z2150 44),Z3572,(R Z5196 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5956,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,Z6681,Z1328,Z1328⟩,(R u113 Z2521 113),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R Z506 u78 78),Z6108,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z7443 u64 64) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u120 Z2868 120),(R (R (R Z4916 u14 14) u78 78) u112 112)⟩,⟨⟨Z750,(R (R Z6304 u80 80) u88 88),Z750,Z750⟩,(R (R Z1657 u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R Z1040 u88 88),(R Z6472 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2237 u108 108),Z3639,(R Z5328 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5434 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),Z6522,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2314 109),Z3774⟩,⟨⟨Z181,Z6006,Z181,Z181⟩,⟨Z1369,Z6850,Z1369,Z1369⟩,(R u113 Z2558 113),(R Z4266 u20 20)⟩,⟨⟨Z551,Z6170,Z551,Z551⟩,⟨(R u29 Z1501 29),(R Z7631 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2991,(R Z4986 u112 112)⟩,⟨⟨(R Z907 u20 20),Z6358,(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R Z1814 u100 100) u103 103),Z3385,(R (R (R Z5139 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5527 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),Z6564,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2337 45),Z3874⟩,⟨⟨(R Z324 u8 8),Z6040,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1410,Z7210,Z1410,Z1410⟩,(R u113 Z2614 113),Z4374⟩,⟨⟨Z576,Z6214,Z576,Z576⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7835,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z3049 u124 124),(R Z5037 u112 112)⟩,⟨⟨(R Z957 u20 20),(R Z6398 u64 64),(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1948 u40 40),Z3506,(R (R (R Z5165 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5670 u100 100),Z88,Z88⟩,⟨(R u93 Z1287 93),Z6656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2505 49),Z4074⟩,⟨⟨Z455,Z6080,Z455,Z455⟩,⟨Z1442,(R (R Z7410 u64 64) u80 80),Z1442,Z1442⟩,(R u120 Z2764 120),(R Z4568 u100 100)⟩,⟨⟨(R Z615 u108 108),Z6270,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1627,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5082 u14 14) u20 20) u78 78)⟩,⟨⟨Z1019,Z6440,Z1019,Z1019⟩,(R Z2183 u108 108),Z3591,(R Z5227 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5966,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,(R Z6688 u64 64),Z1337,Z1337⟩,(R u49 Z2525 49),(R (R (R Z4154 u14 14) u78 78) u102 102)⟩,⟨⟨(R Z511 u78 78),(R Z6122 u88 88),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7480 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4927 u100 100)⟩,⟨⟨(R Z774 u80 80),(R Z6312 u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z5107 u14 14) u78 78) u103 103)⟩,⟨⟨(R u93 Z1076 93),(R Z6480 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2241,Z3645,(R Z5341 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5445 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z6532 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2320 109),Z3800⟩,⟨⟨(R u1 Z206 1),Z6014,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1382,(R Z6941 u80 80),Z1382,Z1382⟩,(R u49 Z2579 49),Z4315⟩,⟨⟨Z557,Z6182,Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z7680 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2996 u124 124),Z5000⟩,⟨⟨Z922,Z6366,Z922,Z922⟩,Z1822,Z3462,(R (R (R Z5143 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5544 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),Z6580,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3879⟩,⟨⟨(R u72 Z331 72),Z6048,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1414,Z7246,Z1414,Z1414⟩,Z2628,(R Z4392 u103 103)⟩,⟨⟨(R u44 Z580 44),Z6224,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1567 29),(R Z7848 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u60 (R u44 Z3055 44) 60),(R (R Z5062 u14 14) u78 78)⟩,⟨⟨Z967,Z6408,Z967,Z967⟩,(R Z2001 u40 40),Z3545,(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5719 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,Z6664,Z1304,Z1304⟩,(R u113 Z2510 113),Z4114⟩,⟨⟨Z483,Z6088,Z483,Z483⟩,⟨Z1450,(R Z7421 u80 80),Z1450,Z1450⟩,Z2778,(R (R Z4907 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6280,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1631 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z5090 u14 14) u78 78)⟩,⟨⟨Z1029,(R Z6448 u64 64),Z1029,Z1029⟩,(R Z2188 u108 108),Z3614,(R Z5286 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5974,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z6696,Z1348,Z1348⟩,(R u49 Z2530 49),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z522,Z6132,Z522,Z522⟩,⟨(R u93 Z1487 93),(R (R Z7487 u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 (R u104 Z2883 104) 120),(R Z4938 u20 20)⟩,⟨⟨Z787,(R Z6328 u80 80),Z787,Z787⟩,Z1735,Z3333,(R (R Z5116 u14 14) u78 78)⟩,⟨⟨Z1095,(R Z6488 u88 88),Z1095,Z1095⟩,(R u60 (R u44 Z2250 44) 60),Z3675,(R Z5357 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5479 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,Z6548,Z1158,Z1158⟩,(R u109 Z2325 109),Z3823⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z6022,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1389,Z7029,Z1389,Z1389⟩,(R u49 Z2590 49),Z4328⟩,⟨⟨Z565,Z6190,Z565,Z565⟩,⟨(R u93 Z1530 93),Z7724,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u63 (R u60 Z3005 60) 63),(R Z5007 u112 112)⟩,⟨⟨Z927,Z6382,Z927,Z927⟩,(R u44 Z1832 44),Z3488,(R (R (R Z5151 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5593 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6588,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R u63 (R u45 Z2396 45) 63),Z3883⟩,⟨⟨(R u72 Z380 72),(R Z6056 u88 88),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u60 Z1420 60),(R Z7305 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2678 u100 100) u124 124),(R Z4438 u103 103)⟩,⟨⟨(R u44 Z585 44),Z6244,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1581 93),(R Z7852 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 (R u44 Z3062 44) 60),(R (R Z5066 u14 14) u78 78)⟩,⟨⟨Z979,Z6416,Z979,Z979⟩,(R u109 Z2121 109),Z3555,(R (R Z5181 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5789 u102 102) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z6674,Z1321,Z1321⟩,(R u113 Z2514 113),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z499,Z6096,Z499,Z499⟩,⟨(R Z1461 u124 124),(R (R Z7432 u80 80) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u120 Z2817 120),(R (R (R Z4911 u14 14) u78 78) u100 100)⟩,⟨⟨Z724,(R Z6294 u80 80),Z724,Z724⟩,(R (R Z1653 u80 80) u88 88),Z3207,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z1036 u88 88),(R Z6456 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u44 Z2199 44),Z3620,(R Z5315 u20 20)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5982 u88 88),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,(R Z6708 u64 64),Z1355,Z1355⟩,(R u113 Z2550 113),(R Z4190 u20 20)⟩,⟨⟨Z542,Z6148,Z542,Z542⟩,⟨(R u93 Z1491 93),Z7519,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2942,(R Z4956 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6342 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1762 u100 100),Z3352,(R (R Z5121 u14 14) u78 78)⟩,⟨⟨Z1107,Z6498,Z1107,Z1107⟩,(R u60 (R u44 Z2258 44) 60),Z3735,(R (R (R Z5374 u20 20) u100 100) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5422 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1120,Z6516,Z1120,Z1120⟩,(R u45 Z2305 45),Z3762⟩,⟨⟨Z175,Z5992,Z175,Z175⟩,⟨Z1360,(R (R Z6828 u64 64) u88 88),Z1360,Z1360⟩,(R u113 Z2555 113),(R Z4256 u20 20)⟩,⟨⟨Z547,Z6162,Z547,Z547⟩,⟨(R u93 Z1497 93),Z7585,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2979,Z4968⟩,⟨⟨(R Z904 u20 20),Z6352,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1789,Z3375,(R (R (R Z5133 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5522 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1172,Z6558,Z1172,Z1172⟩,(R u45 Z2332 45),Z3866⟩,⟨⟨Z300,Z6034,Z300,Z300⟩,⟨Z1407,Z7165,Z1407,Z1407⟩,(R u113 Z2605 113),(R Z4350 u112 112)⟩,⟨⟨(R u44 Z572 44),Z6200,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1554 29),Z7735,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z3046 u124 124) u127 127),(R Z5027 u102 102)⟩,⟨⟨Z933,Z6392,Z933,Z933⟩,Z1931,Z3500,(R (R (R Z5159 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5658 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1278,(R Z6598 u64 64),Z1278,Z1278⟩,(R u49 Z2490 49),(R Z4058 u20 20)⟩,⟨⟨Z406,Z6066,Z406,Z406⟩,⟨(R u60 Z1432 60),(R Z7400 u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2756 u56 56),Z4492⟩,⟨⟨(R Z612 u80 80),Z6256,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1606,(R (R u60 Z3074 60) u64 64),(R (R (R Z5074 u14 14) u20 20) u78 78)⟩,⟨⟨Z988,Z6434,Z988,Z988⟩,(R u44 Z2151 44),Z3574,(R (R Z5198 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5958,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z6682,Z1329,Z1329⟩,Z2522,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z507 u78 78),Z6114,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1469 29),(R Z7451 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 (R u104 Z2869 104) 120),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R Z771 u80 80),(R Z6306 u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1658 u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5102 u14 14) u78 78)⟩,⟨⟨(R Z1041 u88 88),(R Z6474 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2238 u108 108),Z3641,(R (R Z5330 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z6524,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2316 109),Z3793⟩,⟨⟨(R u72 Z184 72),Z6008,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1370,Z6876,Z1370,Z1370⟩,Z2575,(R Z4288 u20 20)⟩,⟨⟨Z554,(R Z6174 u80 80),Z554,Z554⟩,⟨(R u29 Z1502 29),(R Z7639 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2993 u124 124),Z4991⟩,⟨⟨Z908,Z6360,Z908,Z908⟩,(R Z1817 u103 103),Z3413,(R (R (R Z5140 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5532 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R Z6566 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2361 109),Z3875⟩,⟨⟨(R Z325 u8 8),(R Z6042 u80 80),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1411,(R Z7214 u64 64),Z1411,Z1411⟩,(R u113 Z2615 113),(R Z4382 u100 100)⟩,⟨⟨Z577,Z6216,Z577,Z577⟩,⟨(R u29 Z1564 29),Z7844,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R Z958 u20 20),(R Z6400 u64 64),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1989,Z3527,(R (R (R Z5166 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5672 u102 102) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z6658,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2506 113),(R Z4084 u100 100)⟩,⟨⟨Z459,Z6082,Z459,Z459⟩,⟨Z1444,(R (R Z7411 u80 80) u88 88),Z1444,Z1444⟩,(R u120 Z2771 120),Z4666⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6272,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1628 u64 64),Z3158,(R (R (R (R Z5083 u14 14) u20 20) u78 78) u112 112)⟩,⟨⟨Z1023,Z6442,Z1023,Z1023⟩,(R Z2184 u108 108),Z3593,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5968,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,Z6690,Z1342,Z1342⟩,(R u49 Z2526 49),(R (R (R Z4156 u14 14) u78 78) u102 102)⟩,⟨⟨Z512,(R Z6124 u88 88),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z7481 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 Z2877 120),(R Z4928 u102 102)⟩,⟨⟨Z776,(R Z6314 u80 80),Z776,Z776⟩,(R u113 (R u65 Z1701 65) 113),Z3317,(R (R Z5108 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z6482 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u60 (R u44 Z2245 44) 60),Z3649,(R (R Z5342 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5449 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z6534,Z1148,Z1148⟩,(R u109 Z2321 109),Z3811⟩,⟨⟨(R u65 Z221 65),Z6016,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z6944 u80 80),Z1383,Z1383⟩,(R u49 Z2587 49),Z4316⟩,⟨⟨Z558,Z6184,Z558,Z558⟩,⟨(R u29 Z1509 29),(R Z7683 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2998 u124 124),(R Z5002 u100 100)⟩,⟨⟨Z923,Z6368,Z923,Z923⟩,(R u44 Z1826 44),Z3463,(R (R (R (R Z5148 u14 14) u78 78) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5549 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,Z6582,Z1200,Z1200⟩,(R u45 Z2386 45),Z3880⟩,⟨⟨(R u72 Z332 72),Z6050,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1416,Z7284,Z1416,Z1416⟩,(R (R Z2651 u20 20) u56 56),Z4414⟩,⟨⟨Z582,(R Z6236 u80 80),Z582,Z582⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7849,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u60 Z3056 60),(R (R (R Z5063 u14 14) u78 78) u100 100)⟩,⟨⟨Z968,Z6410,Z968,Z968⟩,(R u45 Z2084 45),Z3546,(R (R (R Z5173 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5726 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z6666,Z1307,Z1307⟩,(R u113 Z2511 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z488,Z6090,Z488,Z488⟩,⟨Z1451,(R (R Z7423 u80 80) u88 88),Z1451,Z1451⟩,(R Z2785 u102 102),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6282,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1632 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z5091 u14 14) u78 78)⟩,⟨⟨Z1030,(R Z6450 u88 88),Z1030,Z1030⟩,Z2189,Z3615,(R (R Z5287 u103 103) u112 112)⟩⟩,⟨⟨⟨Z141,Z5976,Z141,Z141⟩,⟨Z1349,(R Z6698 u64 64),Z1349,Z1349⟩,(R u49 Z2531 49),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩,⟨⟨Z531,Z6134,Z531,Z531⟩,⟨(R u93 Z1488 93),(R (R Z7488 u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4942 u20 20) u100 100)⟩,⟨⟨Z796,(R Z6330 u80 80),Z796,Z796⟩,Z1736,Z3335,(R (R (R Z5117 u14 14) u78 78) u100 100)⟩,⟨⟨Z1096,(R (R Z6492 u64 64) u88 88),Z1096,Z1096⟩,(R u60 (R u44 Z2252 44) 60),Z3677,(R (R Z5358 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5483 u103 103) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z6550,Z1160,Z1160⟩,(R u109 Z2326 109),Z3830⟩,⟨⟨(R Z270 u8 8),Z6024,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1394,(R Z7035 u64 64),Z1394,Z1394⟩,(R u49 Z2591 49),(R Z4332 u100 100)⟩,⟨⟨Z566,Z6192,Z566,Z566⟩,⟨(R u93 Z1531 93),Z7725,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u63 (R u60 Z3006 60) 63),Z5010⟩,⟨⟨Z928,Z6384,Z928,Z928⟩,(R u44 Z1833 44),Z3489,(R (R (R (R Z5152 u14 14) u78 78) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5603 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6590,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R u45 Z2397 45),Z3884⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z6058,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u60 Z1423 60),Z7330,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2682 49),Z4442⟩,⟨⟨Z593,(R Z6246 u88 88),Z593,Z593⟩,(R u93 Z1582 93),(R u60 (R u44 Z3066 44) 60),(R (R Z5067 u14 14) u78 78)⟩,⟨⟨Z980,Z6426,Z980,Z980⟩,(R u109 Z2122 109),Z3563,(R (R (R Z5185 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5823 u103 103) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z6676,Z1322,Z1322⟩,(R u113 Z2515 113),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z500,(R Z6098 u64 64),Z500,Z500⟩,⟨(R Z1462 u124 124),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u120 Z2820 120),(R (R (R Z4912 u14 14) u78 78) u102 102)⟩,⟨⟨Z729,(R Z6296 u80 80),Z729,Z729⟩,(R Z1654 u88 88),Z3208,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R Z1037 u88 88),(R Z6458 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2209,Z3632,(R Z5316 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z5984 u88 88),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1356,(R Z6710 u64 64),Z1356,Z1356⟩,(R u113 Z2551 113),Z4196⟩,⟨⟨Z543,Z6150,Z543,Z543⟩,⟨(R u93 Z1492 93),Z7520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2946,(R Z4958 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6344 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1765,Z3353,(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨⟨Z1108,Z6500,Z1108,Z1108⟩,(R u60 (R u44 Z2259 44) 60),Z3738,(R (R Z5375 u20 20) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20148 ok20148)
