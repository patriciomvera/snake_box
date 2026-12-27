import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1044949469739221024) (lf 57349)) (node (lf 57727112241189) (lf 954875276826345539) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 900814488709169196) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1130533262801600592) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325703) (lf 3473761) (lf 8707800052675719594040) (lf 92919001325703)) (node (lf 96218744414351) (lf 6715425574329711493144) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 9298059832039456702516) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1153011673687425032) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182836929063844724740) (lf 13087637548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7584096337) (lf 1130481580922486792) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9076861010750892507148) (lf 1974385) (lf 1974385))) (node (node (lf 84122707067016) (lf 918841537910636588) (lf 84122707067016) (lf 84122707067016)) (node (lf 833265998702641304) (lf 8264925063722461151272) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794709) (lf 1130531059885998102) (lf 794709) (lf 794709)) (node (lf 135805995245751) (lf 1153022669609173012) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335443) (lf 3178801) (lf 140753461166112) (lf 1335443)) (node (lf 57728185999369) (lf 1080980471888609364) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 8855446056262632734764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 140754334629998) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3285391) (lf 1153030369411907652) (lf 13624254603)) (node (lf 385065) (lf 9298077831044803428376) (lf 385065) (lf 385065)) (node (lf 42336231399437) (lf 8855337980866691924032) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295670933) (lf 13691805772) (lf 14295670933) (lf 14295670933)) (node (lf 135802505339063) (lf 117660629778496) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309199059) (lf 1130484879725854732) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 1062927584633028622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 918829992434565166) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 7379562412976084877352) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 135247849324571) (lf 1810635) (lf 1810635)) (node (lf 860217) (lf 8781478923887937257494) (lf 860217) (lf 860217)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1153055656032239652) (lf 10000375941)) (node (lf 1044936279962452104) (lf 112160387203096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035937878814244998) (lf 9298023799943902789678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 8781289765007005958152) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 3359103) (lf 9003056051943247773766) (lf 5301985295)) (node (lf 12148170899) (lf 123156577386536) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 954873077803106376) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1153035862943596552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 138552156323916) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 137998239006734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 9002839848374808018958) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413499013) (lf 1080962877555081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548469) (lf 9298077839840896450600) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 140748494503968) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9076861025044543668262) (lf 9597689991)) (node (lf 130303739125925) (lf 774702704026288152) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 828737101985218568) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435924489) (lf 864780748853870616) (lf 9076897076931306881104) (lf 5435924489)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 8265105227498765598796) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 828739301008474124) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825410071) (lf 954855490918711336) (lf 3825410071) (lf 3825410071)) (node (lf 4362543145) (lf 6420241649148895789096) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1130504671472320532) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 8781713106670514438158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96218610196615) (lf 1080969474624847936) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575905) (lf 7895990184446622285868) (lf 4362575905) (lf 4362575905)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 141303352131776) (lf 140749836845088) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1107999865461932064) (lf 1106053)) (node (lf 31338833174537) (lf 1080976068271767619) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 9298059827641410191404) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 140754334384208) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3162467) (lf 1153035866164822072) (lf 110511187370117)) (node (lf 131404458746023) (lf 7822239225953552613400) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 8265096207105371308084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 8560036922513145774088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268876947) (lf 12080930868) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 1130493675550572552) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 675618011578810382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221203) (lf 1008900885470511148) (lf 221203) (lf 221203)) (node (lf 499739) (lf 7084360464600666636328) (lf 499739) (lf 499739)) (node (lf 794697) (lf 1130538756467507222) (lf 794697) (lf 794697)) (node (lf 135805928128694) (lf 828744798566613014) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 101716168335497) (lf 1080981565829988419) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 7896017207143898185774) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 5239505895649074839560) (lf 7852630117) (lf 7852630117))) (node (node (lf 909820592747806859) (lf 3252619) (lf 9002947964452679057476) (lf 909820592747806859)) (node (lf 7583670313) (lf 8855392002071987912728) (lf 7583670313) (lf 7583670313)) (node (lf 59929625468997) (lf 963875879145553984) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 9002893888271801679880) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47832447000599) (lf 14228414548) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309182611) (lf 1130494775330652172) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347153) (lf 140747018076174) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9076734915458884042774) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9076626837863919976486) (lf 13221666949)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 6789068426640514777096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3473791) (lf 1153051260267364422) (lf 95667109314694)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 7896161336625625464904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 9076861008551869251592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026202252887867526) (lf 810740302842593320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 16107044942) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098995421161226388) (lf 1130511268139532302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 9002893891570336563214) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113757855906) (lf 963877534855512118) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2072765) (lf 7896161319033439420456) (lf 2072765) (lf 2072765)) (node (lf 14832804045) (lf 1130537658029604902) (lf 14832804045) (lf 14832804045)) (node (lf 210014640652350) (lf 936839987327189024) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 7674728341350577111096) (lf 10134610055)) (node (lf 846771849111306380) (lf 8855211858086892765208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047094345) (lf 8855446057362144362542) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 1044909887320227848) (lf 16577847527) (lf 16577847527))) (node (node (lf 663561) (lf 918841536568459288) (lf 1153052362060709992) (lf 663561)) (node (lf 103916265447589) (lf 11677581358) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465229) (lf 1080981565829988430) (lf 5436465229) (lf 5436465229)) (node (lf 7449960527) (lf 140746883858444) (lf 7449960527) (lf 7449960527))) (node (node (lf 31337759285257) (lf 1134999476013858856) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951430) (lf 1130531059751780372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1103514964915290292) (lf 1153052356020912142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127005875364007) (lf 918844286085726280) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 7379508371979579588652) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600452128) (lf 1130534361507938372) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3219847) (lf 1062957271447273504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1108013059601661984) (lf 1597573)) (node (lf 2751766537) (lf 1135019269370642508) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115941660810297348) (lf 8855355984270085161004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1130538761970434152) (lf 1892515) (lf 1892515))) (node (node (lf 900812293645844612) (lf 3228009) (lf 9076861034940148318264) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 864774696573861912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302231115) (lf 8855337975369133785142) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 7231952413996934955016) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14295408787) (lf 12886237248) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 131955422757064) (lf 1130512367248523272) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584194665) (lf 9076473702282449567758) (lf 7584194665) (lf 7584194665))) (node (node (lf 14765162636) (lf 1135001675037114412) (lf 14765162636) (lf 14765162636)) (node (lf 11584834534455200006170) (lf 8264952085320225423400) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 138001057775648) (lf 778333) (lf 778333)) (node (lf 974965) (lf 1098960780235374614) (lf 974965) (lf 974965)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8560118002699601379364) (lf 4630618117)) (node (lf 128105521160357) (lf 1135039060579942512) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 819750794927980590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 639585916024897544) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472331) (lf 3219847) (lf 9076861041537218084932) (lf 13758472331)) (node (lf 532521) (lf 95668786282536) (lf 532521) (lf 532521)) (node (lf 100344827885064449117683724) (lf 9298113881832055013440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 8560181037701221892104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 1130517865075179532) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587536) (lf 6789149494732342476814) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88255274414894044227608610) (lf 819754099167117364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 7822320299542938452008) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 1130533259848810532) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1711436585662906428) (lf 882795691481792544) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 7674737338654227218470) (lf 2617319431)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 7896125293534955274286) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 6051207670890045292552) (lf 7047274567) (lf 7047274567))) (node (node (lf 2214715405) (lf 10939990040) (lf 9003056057440805912656) (lf 2214715405)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 9298239987019668127816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9076897037348888281096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619768341) (lf 864783498371137576) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655833) (lf 131955623329876) (lf 3825655833) (lf 3825655833)) (node (lf 7986667591) (lf 1130533258372415502) (lf 7986667591) (lf 7986667591)) (node (lf 8389566549) (lf 9076689875064563744782) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 8855401018067335692328) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1130512370469748792) (lf 1810637) (lf 1810637)) (node (lf 141304224686305) (lf 1107976775717404704) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 7674737348549831868472) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 7379481339386699038744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 8264961099116549947444) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1107960283042938888) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 1008913529116033048) (lf 1153052362329145452) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223439) (lf 9298122900026426048596) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090799) (lf 9076626823570268815372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214797321) (lf 810742501865848876) (lf 2214797321) (lf 2214797321)) (node (lf 101717107875993) (lf 8855211866882985787432) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553853078) (lf 1130538756333289492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974963) (lf 6789077440436839301140) (lf 974963) (lf 974963))) (node (node (lf 8486322024707362447522) (lf 954873085252239432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922744) (lf 7379517379178834346028) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668572) (lf 1130517868967493702) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 140750642249760) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1108015258624950304) (lf 1597575)) (node (lf 57727112224777) (lf 138551552344142) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 8265096202707324796972) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1130538762238869612) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3244397) (lf 8560181070686570725444) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8855337958876459368472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 8855401025763917086774) (lf 15772246155) (lf 15772246155)) (node (lf 1080992018976014504) (lf 9002839845076273135624) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117108257235077) (lf 13422362691) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 882783596853854222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4362346521) (lf 878301994572759086) (lf 4362346521) (lf 4362346521)) (node (lf 2056381) (lf 819747496393097256) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 138004279394336) (lf 778267) (lf 778267)) (node (lf 974905) (lf 7305649325995941199894) (lf 974905) (lf 974905)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9002902910864219226148) (lf 9463472261)) (node (lf 1044936279962468516) (lf 98966247473176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127007083520135) (lf 7379562416274619760686) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 7305550239107557474312) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3441021) (lf 8781587036667273412678) (lf 112711552835717)) (node (lf 1466419) (lf 112161460944936) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 9298167925027583557696) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 8560226073697495678984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834823) (lf 16107462768) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1130537656284774412) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 1153012773601722382) (lf 1990771) (lf 1990771))) (node (node (lf 95119098552453) (lf 918833290969448500) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559213) (lf 918826688195428392) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 140754334023716) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 1062939679260966944) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 8707800042780114944038) (lf 4764852231)) (node (lf 7315234853) (lf 6420241640352802766872) (lf 7315234853) (lf 7315234853)) (node (lf 4899528713) (lf 963865983540903982) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 8781325793804024987656) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 878296495538143256) (lf 9076861048134287851600) (lf 5435940873)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197523471) (lf 7896161338824648720460) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 7674485122781442850828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18143619768329) (lf 918826688060915747) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638497305) (lf 138552827412566) (lf 31339638497305) (lf 31339638497305)) (node (lf 52232641372183) (lf 140754333843470) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 9002947934765865107470) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88859811084653856798556166) (lf 954870336271843392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 1130534360702631992) (lf 794719) (lf 794719)) (node (lf 141304157569248) (lf 1044936275599491104) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2751668233) (lf 3539291) (lf 9002902921859335503928) (lf 2751668233)) (node (lf 7449468967) (lf 7895990173451506008088) (lf 7449468967) (lf 7449468967)) (node (lf 114912455614601) (lf 900818886755680308) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 7231862342004387381256) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161207443) (lf 11275624488) (lf 9076897093423981297774) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 8855446079352376918102) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796782) (lf 8707800028486463782924) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101715094462613) (lf 878307491996762156) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 7379481348182792060968) (lf 106115288604825) (lf 106115288604825)) (node (lf 794711) (lf 1130504671606538262) (lf 794711) (lf 794711)) (node (lf 974903) (lf 1098959680723746836) (lf 974903) (lf 974903))) (node (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130537660177088582) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1071965570347876384) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 1062963868517138464) (lf 155653)) (node (lf 3825541159) (lf 954875284275494988) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 7822320301741961707564) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130534362313244752) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3490145) (lf 8781587028970692018232) (lf 110511187370119)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 6789149491433807593480) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981059645284720658) (lf 11678277678) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298487368) (lf 1130484879457419272) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 9076897039547911536652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165338640532) (lf 94563235029036) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495894168) (lf 8855220874082240544808) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510256153) (lf 1130533258909286422) (lf 6510256153) (lf 6510256153)) (node (lf 135805189939383) (lf 7674737328758622568468) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1108019656671526944) (lf 1597587)) (node (lf 101716168335525) (lf 1135023665269669972) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1130538762775740532) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3309935) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 532527) (lf 954846689524039704) (lf 532527) (lf 532527)) (node (lf 59928820162629) (lf 918839882334961728) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 1335374) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 1071934784021987342) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351843) (lf 918841538044854318) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 7527136365566029725736) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 138005219033120) (lf 2056413) (lf 2056413)) (node (lf 1693418338862825528) (lf 9076626829067826954262) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7305739406784581795878) (lf 11074117765)) (node (lf 1400875) (lf 10201186328) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 900815588220796974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 9002650693891923230728) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863536651) (lf 3383707) (lf 1153049061244076102) (lf 43433863536651)) (node (lf 16308936883) (lf 131952670539816) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 963880277192065096) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 9003056017858387312648) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 819738705199775878) (lf 16913031292) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813337) (lf 14227767374) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 1130493675953225742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 9076626824669780443150) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 954855485617061928) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 828753594659684384) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1153052357631524902) (lf 10134560903)) (node (lf 130303739125901) (lf 7822194189957278826520) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028805) (lf 8855392014166615818286) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 882780298318970888) (lf 16577798375) (lf 16577798375))) (node (node (lf 270349) (lf 878307490654584856) (lf 1153055658985029712) (lf 270349)) (node (lf 134702591025331) (lf 105564793733166) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523156041) (lf 8855401037858544992332) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 936825693675978764) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 954870334661230632) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543129) (lf 6641602578033813061672) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 1130511268542185492) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 9076861011850404134926) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338443943) (lf 1080971125838446656) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362543137) (lf 8264925065921484406828) (lf 4362543137) (lf 4362543137)) (node (lf 15034212566) (lf 1130517868833275972) (lf 15034212566) (lf 15034212566)) (node (lf 1157563658807279808) (lf 891820483057057824) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 140751447654432) (lf 1138821)) (node (lf 57728185999399) (lf 1080976073842098252) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 918828887218683948) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3342691) (lf 9003056044246666379320) (lf 110512261243017)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 9298167918430513791028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 9002758780282980319240) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 1130494775062216712) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211049) (lf 6124994650483552600078) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684796045) (lf 1080958479508570156) (lf 12684796045) (lf 12684796045)) (node (lf 516147) (lf 7379508369780556333096) (lf 516147) (lf 516147)) (node (lf 794649) (lf 140754333909014) (lf 794649) (lf 794649)) (node (lf 135805122822326) (lf 891795194289324054) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 128105521160359) (lf 1080981571400237142) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821735768226848834) (lf 8264952088618760306734) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 630578716770140168) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3424633) (lf 1153035866970128452) (lf 1155085)) (node (lf 532525) (lf 8855446045267516456984) (lf 532525) (lf 532525)) (node (lf 51132458639373) (lf 1008911876090347584) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478797) (lf 9076680864566774104072) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418967) (lf 13422411848) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 1130504670935449612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314385) (lf 7674584203072756809742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1351717) (lf 1080971124630487086) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 8855301938875533361192) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1130511269615927332) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 9076861016248450646038) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 7305793449980110340134) (lf 13221798021)) (node (lf 11745452171) (lf 131951596797976) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 8855337970971087274030) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455))) (node (node (lf 11678113930) (lf 3506559) (lf 1153052359779008582) (lf 11678113930)) (node (lf 8929043885775664726162) (lf 100067101294636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 8855392028460266979400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 1153051256106614792) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386017198214) (lf 878300894658461736) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543159) (lf 16912449614) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1130512367651176462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566579) (lf 7674737325460087685134) (lf 8389566579) (lf 8389566579))) (node (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 8265096200508301541416) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1130538757541249062) (lf 16980353237) (lf 16980353237)) (node (lf 210014640521278) (lf 1044926379994693664) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 8560172056890246201400) (lf 11208351879)) (node (lf 1062952877763674276) (lf 9297933715856727310360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436416009) (lf 9298167915131978907694) (lf 5436416009) (lf 5436416009)) (node (lf 16040911047) (lf 1062924286098145288) (lf 16040911047) (lf 16040911047))) (node (node (lf 663585) (lf 954846689523949592) (lf 9076897090125446414440) (lf 663585)) (node (lf 103916265447573) (lf 116559910174766) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434569) (lf 1080987063388209230) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 7674584201973245181964) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677893641) (lf 1135014319756378152) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 774711500119310376) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 1130533258775068692) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 9076897040647423164430) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 127005338427527) (lf 918844288233209928) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 7896017206044386557996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 1130537660042870852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 1071964470836232224) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 140753058463776) (lf 1138823)) (node (lf 7046766629) (lf 116561319460942) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943859833552900) (lf 1008900880974069804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 140754334580840) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 9076897063737167347768) (lf 7379454317793297612932)) (node (lf 1071952929991475342) (lf 8265006119719660945432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302214667) (lf 8265060179407863906358) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 7305739390291907379208) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268876933) (lf 12885450816) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 123157516910646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131956429430988) (lf 1130517864806744072) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194641) (lf 738668406630514702) (lf 7584194641) (lf 7584194641))) (node (node (lf 14765490324) (lf 1135014320024813612) (lf 14765490324) (lf 14765490324)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 138001863180320) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 1107967979624333334) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 7305793448880598712356) (lf 2483200005)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 6051171642093026263048) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3375485) (lf 1153051260133146692) (lf 112711552835723)) (node (lf 925737) (lf 100066832859176) (lf 925737) (lf 925737)) (node (lf 100344827939109294114947084) (lf 8265105220901695832128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8707754990291166740488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238889312262) (lf 15033720928) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852433429) (lf 1130531059214909452) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011731837136) (lf 7231871352502177021966) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88255274378863047984037892) (lf 878301994975412276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 1711436585126035516) (lf 891802890870751264) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 8560181054193896308774) (lf 4764803079)) (node (lf 3020251173) (lf 7084306412609045069848) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874311) (lf 8265060175009817395246) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 6789077433839769534472) (lf 7047274535) (lf 7047274535))) (node (node (lf 122893) (lf 10201096216) (lf 1153049061915164752) (lf 122893)) (node (lf 64325255864341) (lf 11543363628) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806791) (lf 963882476215320652) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 1153055654153191432) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745439023113) (lf 900812289282998307) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 138552693194836) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839052823) (lf 1130534357884059662) (lf 5839052823) (lf 5839052823)) (node (lf 8389566517) (lf 1153030365788028942) (lf 8389566517) (lf 8389566517))) (node (node (lf 30239724216359) (lf 918841539252813888) (lf 30239724216359) (lf 30239724216359)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 2072797) (lf 1130517868027969592) (lf 2072797) (lf 2072797)) (node (lf 141304224686273) (lf 140748628738080) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8560181064089500958776) (lf 13356032135)) (node (lf 1062952877763625100) (lf 7527055291976643887128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 7822284277342989189172) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 140746615422984) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 1080947480969371672) (lf 9076897092324469669996) (lf 10134659219)) (node (lf 134702859460757) (lf 138550143057966) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965263) (lf 8855446078252865290324) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058031) (lf 7674728317161321299980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825475609) (lf 819749701120606252) (lf 3825475609) (lf 3825475609)) (node (lf 106115288703145) (lf 9297933724652820332584) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 140754333892628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 1153003977911222292) (lf 7986896983) (lf 7986896983))) (node (node (lf 8486285992611741450374) (lf 963880282359513160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441906360) (lf 7896026213243641315372) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 1130531063107223622) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 936857579513495584) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 140753326932000) (lf 1204363)) (node (lf 3825541129) (lf 963886881576763476) (lf 3825541129) (lf 3825541129)) (node (lf 117111747289221) (lf 8855392013067104190508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 140754334613612) (lf 1990819) (lf 1990819))) (node (node (lf 80396297311661228071944203) (lf 3309933) (lf 8707755023276515573828) (lf 80396297311661228071944203)) (node (lf 3154485289) (lf 7896125281440327368728) (lf 3154485289) (lf 3154485289)) (node (lf 1053954476615417994) (lf 9298167919530025418806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 9076626821371245559816) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 7718215763) (lf 1130537656016338952) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363565) (lf 891790796242812942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509830169) (lf 864786796906020910) (lf 6509830169) (lf 6509830169)) (node (lf 1564851) (lf 7822239234749645635624) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 138004547862560) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 958569) (lf 7305739397988488773654) (lf 958569) (lf 958569)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1153030367264423972) (lf 10000343173)) (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023044231) (lf 7896071250339426730030) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734477) (lf 3473789) (lf 9002947965552190685254) (lf 13758734477)) (node (lf 3691421747) (lf 11274928168) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 9298239982621621616704) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 8707800026287440527368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 1130538755796418572) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 7305739393590442262542) (lf 7986913395) (lf 7986913395))) (node (node (lf 125905692598437) (lf 954862087988478004) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581245) (lf 7822338313941447966760) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 1130504672680280102) (lf 6241820749) (lf 6241820749)) (node (lf 141304224653533) (lf 1071946878649925664) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 8781587019075087368230) (lf 2617434119)) (node (lf 7315234829) (lf 6641602569237720039448) (lf 7315234829) (lf 7315234829)) (node (lf 57729259986953) (lf 1008901980485697582) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1153003977105915912) (lf 7986798663) (lf 7986798663))) (node (node (lf 270351) (lf 783715955561054232) (lf 1153051260938453072) (lf 270351)) (node (lf 93091568007182266614972436) (lf 131952938975276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100949364644900102929465414) (lf 8265096220299510841420) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 1152999579327774732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797335) (lf 918841537642201128) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 131956428636256) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 137998641659924) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1153035863346249742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120682653817520134) (lf 963877535526600768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 1130537659237564472) (lf 6376054863) (lf 6376054863)) (node (lf 141304157569216) (lf 1071957873766367264) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 9076689898154307928120) (lf 4899151881)) (node (lf 7449468943) (lf 8264925054926368129048) (lf 7449468943) (lf 7449468943)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 7305649318299359805448) (lf 7584161865) (lf 7584161865))) (node (node (lf 945853788350218387) (lf 13087604776) (lf 1153056760509939822) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 12080234548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965261) (lf 9298240000213807661152) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268718) (lf 8781587004781436207116) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 101715094462601) (lf 900814494413422636) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084382990303170461848) (lf 783718699374067752) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 712777) (lf 1130511268676403222) (lf 712777) (lf 712777)) (node (lf 7986667575) (lf 1107966880112705556) (lf 7986667575) (lf 7986667575))) (node (node (lf 2751782949) (lf 1135017070347386952) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1130538759688732742) (lf 876645) (lf 876645)) (node (lf 3457291) (lf 1098987168514752544) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 1071971067906097184) (lf 155655)) (node (lf 2751782921) (lf 963882476215304259) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130537660848177232) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3514795) (lf 9002947957855609290808) (lf 110512261111943)) (node (lf 131403384971407) (lf 8264952076524132401176) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 1008905279020580916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404841) (lf 7231871349203642138632) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83418980840614172431630340) (lf 11677491246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 138550545711156) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 1130485978969063432) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 1153055654421626892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640520) (lf 107213927071788) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845361676440) (lf 9297942731852075089960) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 696393) (lf 1130534358420930582) (lf 696393) (lf 696393)) (node (lf 135805928259798) (lf 8560181044298291658772) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 140753863868448) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 7379508373079091216430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 140754334679156) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3408241) (lf 8707800059272789360708) (lf 13624270987)) (node (lf 925743) (lf 1008889885857792024) (lf 925743) (lf 925743)) (node (lf 44535388872717) (lf 7896125303430559924288) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 639043) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 131954281152576) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 137998104789004) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 1098956382188863502) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368227) (lf 107214061289518) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 7822284270745919422504) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 17181925408) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1153022669743390742) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7674674288259443916838) (lf 13221601413)) (node (lf 11745468587) (lf 116558433779736) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 7822320302841473335342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3408255) (lf 8781713137456840015942) (lf 95667109314694)) (node (lf 12282388627) (lf 138549740404776) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1080973869248528456) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 9076842994153359736840) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963853893275631750) (lf 774711505823563816) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 14362001486) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 1130494775464869902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 1153022669206519822) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692565637) (lf 1135014320561684532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548461) (lf 1008898681950814248) (lf 1548461) (lf 1548461)) (node (lf 16980386013) (lf 1130533259983028262) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 882796790993436704) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 9076897053841562697766) (lf 11208302727)) (node (lf 130303739076749) (lf 7895981166252251250712) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 8265105211006091182126) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 891787497707929608) (lf 15638257863) (lf 15638257863))) (node (node (lf 663565) (lf 900827138058944536) (lf 1153056758496673872) (lf 663565)) (node (lf 99517816152213) (lf 109962840309806) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 1098955282677235724) (lf 7584211023) (lf 7584211023))) (node (node (lf 31338296188949) (lf 963877533915988008) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825541145) (lf 7084324435803647606824) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1130512368053829652) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 1153051256509267982) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100616656707719) (lf 1135012670153392192) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568160) (lf 8855220876281263800364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 936856480001851424) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1071984262045827104) (lf 1204357)) (node (lf 57727112241161) (lf 1135019267223158860) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1130534363923857512) (lf 1990887) (lf 1990887))) (node (node (lf 756688309476966532) (lf 3178857) (lf 9076843020541638803512) (lf 756688309476966532)) (node (lf 131404458745999) (lf 8264961083723387158552) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044949476249747592) (lf 8265006136212335362102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 9076545756577952743432) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 12214452278) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 1130504670667014152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211025) (lf 6789077437138304417806) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832279693) (lf 1080958476085649452) (lf 14832279693) (lf 14832279693)) (node (lf 516123) (lf 7527082322370501181480) (lf 516123) (lf 516123)) (node (lf 598041) (lf 137999715434528) (lf 598041) (lf 598041)) (node (lf 1112522164304265398) (lf 936831191234117654) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 128104447402121) (lf 1135024762163740739) (lf 128104447402121) (lf 128104447402121)) (node (lf 98530627489893313900199942) (lf 7084369475098456277038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3449251) (lf 9003056050843736145988) (lf 5167751181)) (node (lf 7583834157) (lf 9298167903037351002136) (lf 7583834157) (lf 7583834157)) (node (lf 59928551661581) (lf 7896161332227578953792) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1153029265873731592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777027746147745798) (lf 14228676692) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 8781388847497343172622) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 7527172394363048755240) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037532) (lf 747687700647411744) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1105927) (lf 3260741) (lf 7674728331454972461094) (lf 1105927)) (node (lf 15772016811) (lf 138548666662936) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1153002877594271752) (lf 7449944167) (lf 7449944167))) (node (node (lf 11678113926) (lf 3539327) (lf 8707908152260916215888) (lf 11678113926)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 9298113886230101524552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 9003083039456151584776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 819747502097350696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 1130517865209397262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329415253) (lf 8560181040999756775438) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412526037914533249156) (lf 900825489529700416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 8855392010868080934952) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 140754334040102) (lf 1810645) (lf 1810645)) (node (lf 210014103650366) (lf 1071947978161569824) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 1062944631225090188) (lf 6715398552731947221016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1071931485487104008) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1153055660595642472) (lf 1204243)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465225) (lf 1135030259721961550) (lf 5436465225) (lf 5436465225)) (node (lf 7449731119) (lf 7305739392490930634764) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 783720904101576748) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 7895981175048344272936) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 1130534358286712852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041811574325428) (lf 1153055654555844622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 127005875298439) (lf 109962102161480) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151800) (lf 8264952087519248678956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 1130538759554515012) (lf 141302345474257) (lf 141302345474257)) (node (lf 3449251) (lf 1098986069003108384) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1071986461069115424) (lf 1204359)) (node (lf 31338833158153) (lf 117660831105102) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 1080958476085739564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315))) (node (node (lf 900812294652502150) (lf 3178861) (lf 1153055657374416952) (lf 900812294652502150)) (node (lf 1071961176664260750) (lf 8855301930079440338968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 1008906378532208694) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 7674674271766769500168) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147957909) (lf 13087801408) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131956429430984) (lf 1130531058946473992) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584161873) (lf 747675606019473422) (lf 7584161873) (lf 7584161873))) (node (node (lf 14765490316) (lf 810743601377476654) (lf 14765490316) (lf 14765490316)) (node (lf 1548467) (lf 7084369471799921393704) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 138001997414432) (lf 761883) (lf 761883)) (node (lf 974953) (lf 140747554947094) (lf 974953) (lf 974953)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153029267752779812) (lf 4630683653)) (node (lf 128105521160329) (lf 94568200896536) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 8264961095818015064110) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 6789041405042750504968) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988677) (lf 3391869) (lf 8560226107782356140102) (lf 11610988677)) (node (lf 925761) (lf 105564391079976) (lf 925761) (lf 925761)) (node (lf 100344827939109294114897932) (lf 8855401031261475225664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630956) (lf 9002902895471056437256) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1130533258238197772) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 7674593210272011567118) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 14020088509751603462204) (lf 936838887815544864) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 9002902911963730853926) (lf 1543626759)) (node (lf 4094009381) (lf 8264898033328603856920) (lf 4094009381) (lf 4094009381)) (node (lf 44535120453641) (lf 8855355985369596788782) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 7231799291609604079624) (lf 7986864231) (lf 7986864231))) (node (node (lf 2214715401) (lf 13087473688) (lf 8781713142954398154832) (lf 2214715401)) (node (lf 64324987297813) (lf 116559775957036) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523106831) (lf 1008918473160114252) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 639588115048153100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301653) (lf 900812295390167080) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 1130537656418992142) (lf 7986667543) (lf 7986667543)) (node (lf 7852433461) (lf 8707800029585975410702) (lf 7852433461) (lf 7852433461))) (node (node (lf 88858040197222780681601030) (lf 105564055650368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516143) (lf 9298167911833444024360) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 891813885987192864) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 8707755016679445807160) (lf 7305658333200028598407)) (node (lf 1433647) (lf 783709903281045528) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 1080971123154092056) (lf 1153055660864077932) (lf 12013707411)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 9298167936022699835476) (lf 5436448841) (lf 5436448841)) (node (lf 131957436268774) (lf 7674737324360576057356) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3825410057) (lf 878301994438541356) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 6715398561528040243240) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272597) (lf 137998775877654) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 828743699054985236) (lf 974951) (lf 974951))) (node (node (lf 8486322021408760414342) (lf 963880284506996808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 1130533262130511942) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211529) (lf 1044943972181000224) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1099009158747635744) (lf 1335435)) (node (lf 7046897705) (lf 1008922877850550356) (lf 7046897705) (lf 7046897705)) (node (lf 8412670172896167502018) (lf 9298113870836938735660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1130537662861443182) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3162479) (lf 8781541999571487998020) (lf 9597722763)) (node (lf 385069) (lf 8265060162915189489688) (lf 385069) (lf 385069)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1153022668803866632) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925125) (lf 13691543628) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 12885540928) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 1130538755527983112) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107217) (lf 936826793187606542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6510092321) (lf 900815593925050414) (lf 6510092321) (lf 6510092321)) (node (lf 1564843) (lf 7896026211044618059816) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 138004682096672) (lf 1827037) (lf 1827037)) (node (lf 7852597305) (lf 7674674279463350894614) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 105563317338136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 8265006131814288850990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3506557) (lf 1153035867104346182) (lf 918828891447050372)) (node (lf 7717953587) (lf 116559507521576) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 918844280381472840) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 8781587002582412951560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 140754333827084) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 7674674275065304383502) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517145063557) (lf 954870335466537012) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 7896125290236420390952) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653501) (lf 1098968476816801824) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1153035864956862502) (lf 4764917767)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 1080959575597367342) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 738665108095631368) (lf 7986798631) (lf 7986798631))) (node (node (lf 663567) (lf 878300893584719896) (lf 9076870055333542608976) (lf 663567)) (node (lf 93091568025198314593222676) (lf 138550008840236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100948774286038799349235726) (lf 8855392030659290234956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 738667307118886924) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759301641) (lf 92364211552291) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 138553498501216) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1130493676355878932) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 9003056021156922195982) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105565935550638) (lf 7379481350381815316524) (lf 105565935550638) (lf 105565935550638)) (node (lf 778327) (lf 1130538758749208632) (lf 778327) (lf 778327)) (node (lf 141304157438144) (lf 1098979471933243424) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4899282953) (lf 3375457) (lf 1153030368606601272) (lf 4899282953)) (node (lf 61026049810471) (lf 8855220865286147522584) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161833) (lf 7674584199774221926408) (lf 7584161833) (lf 7584161833))) (node (node (lf 1220629) (lf 11544059948) (lf 1153056760912593012) (lf 1220629)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 137999849668635) (lf 6510223433) (lf 6510223433)) (node (lf 131957436235950) (lf 9002947933666353479692) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 101715094446217) (lf 900827139401121836) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992488) (lf 7822203205952626606120) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 712729) (lf 1130512368188047382) (lf 712729) (lf 712729)) (node (lf 7986896951) (lf 140747420729364) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338833174565) (lf 112155421147203) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 140754334302278) (lf 827427) (lf 827427)) (node (lf 3522835) (lf 1107994367903711264) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 1098992666072973344) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080976071694614604) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 8855337969871575646252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130538760359821392) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325701) (lf 3539297) (lf 9076734934150581715000) (lf 92919001325701)) (node (lf 105015105872015) (lf 7084369463003828371480) (lf 105015105872015) (lf 105015105872015)) (node (lf 936859236700815496) (lf 7896161325630509187124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108608430249) (lf 7674593206973476683784) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182981059645284720644) (lf 13087653934) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 137997836353544) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211053) (lf 9002677718788222386190) (lf 7584211053) (lf 7584211053))) (node (node (lf 101165338624136) (lf 963877534184423468) (lf 101165338624136) (lf 101165338624136)) (node (lf 516157) (lf 6715425583125804515368) (lf 516157) (lf 516157)) (node (lf 696345) (lf 1130537656955863062) (lf 696345) (lf 696345)) (node (lf 135805928259766) (lf 9076861015148939018260) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3326257) (lf 140753998102560) (lf 1089541)) (node (lf 128104447402149) (lf 1008923977362178134) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 810743595673223214) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 140754334695542) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3482023) (lf 8781587035567761784900) (lf 13624500363)) (node (lf 368681) (lf 8265096191712208519192) (lf 368681) (lf 368681)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8781532959386884407304) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 138551351017536) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 1107963581577822222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400995) (lf 954870335063883822) (lf 1400995) (lf 1400995)) (node (lf 1126004373065187498) (lf 7896071247040891846696) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560181045397803286550) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 11611234443) (lf 117657945423896) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 666607513789169672) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597698182) (lf 3441023) (lf 9076861042636729712710) (lf 9597698182)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1135017065582280776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 1153049057083326472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963870386017198226) (lf 783718705078321192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558569) (lf 15033172046) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 1130504671069667342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 7674728318260832927758) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641602578041397330052) (lf 900827140072210486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 1080956277062484008) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1130534359494672422) (lf 1843421) (lf 1843421)) (node (lf 210014640652382) (lf 891803990382395424) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 7305793459875714990136) (lf 13355786375)) (node (lf 130304812884109) (lf 8264916047727113371672) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 8855401021365870575662) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 936823494652723208) (lf 15638257831) (lf 15638257831))) (node (node (lf 270345) (lf 918817891968114712) (lf 9076861061328427384936) (lf 270345)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 1080980466318344270) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1107962482066194444) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 1080971124227833896) (lf 2214797333) (lf 2214797333)) (node (lf 106115288719541) (lf 7379472340983537303592) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130517865612050452) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 9076870019049658892302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 7084360466799689891884) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510223393) (lf 1130533261996294212) (lf 6510223393) (lf 6510223393)) (node (lf 3195139) (lf 1044942872669356064) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1099005860212703264) (lf 1335429)) (node (lf 3825541157) (lf 1135019264605519939) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130537662458789992) (lf 1892547) (lf 1892547))) (node (node (lf 900803497552822404) (lf 3211625) (lf 9003074058645175894072) (lf 900803497552822404)) (node (lf 855780147877691534) (lf 7527136356769936703512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044949476249731208) (lf 7896107283534492270646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080992019110461640) (lf 1153012773199069192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147925139) (lf 13087719478) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329734856) (lf 1130511267736879112) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 7305586271203111387150) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12617678988) (lf 1080971124496269356) (lf 12617678988) (lf 12617678988)) (node (lf 417835) (lf 7822230227550390878248) (lf 417835) (lf 417835)) (node (lf 12691792315561036808216) (lf 137999849668640) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 7986913385) (lf 1071939182068498454) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 7305739405685070168100) (lf 2483134469)) (node (lf 101716168319113) (lf 1135039058432458864) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 7674476113383164837896) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988683) (lf 3187075) (lf 1153049061109858372) (lf 11610988683)) (node (lf 925741) (lf 94569274638376) (lf 925741) (lf 925741)) (node (lf 100344827939109294114947140) (lf 8855392024062220468288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 7674737322161552801800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044238889312274) (lf 14362001475) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433477) (lf 1130512367516958732) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837160) (lf 1153011674090078222) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88253503491431971867082756) (lf 1135014320159031342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389140541) (lf 900812289685913640) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (node (lf 1711436585663037500) (lf 828752495148040224) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1153029267886997542) (lf 1543577607)) (node (lf 15771984011) (lf 6641584554839210524696) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 918829986730311726) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 675614713043927048) (lf 7986815079) (lf 7986815079))) (node (node (lf 95667109314694) (lf 116561319460899) (lf 8781695128555888640080) (lf 95667109314694)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 8855401035659521736776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1153052355618258952) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 878301994170105896) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 123159530176596) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 64329148440629) (lf 9002902898769591320590) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 9298113868637915480104) (lf 532543) (lf 532543)) (node (lf 16980353229) (lf 1130511270958104632) (lf 16980353229) (lf 16980353229)) (node (lf 1720439936224313406) (lf 1098969576328445984) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 1153029269094957112) (lf 11208417415)) (node (lf 1062952877763674252) (lf 7084333434206809341976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7047028745) (lf 7896026217641687826484) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 1098953083653980168) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 9076870070726705397868) (lf 1543675923)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 8855401042256591503444) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 7674674273965792755724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31338296188937) (lf 878297596391964716) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288719513) (lf 8264916056523206393896) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 1130537656821645332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 1153056754067488782) (lf 2023543) (lf 2023543))) (node (node (lf 6715398561535624495238) (lf 109964249645128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922748) (lf 9297969755648862617644) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709958095056) (lf 140754334285892) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 1107993268392067104) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1099008059235991584) (lf 1335431)) (node (lf 57728185999397) (lf 131954482479182) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 1135001672419491884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652502148) (lf 3195245) (lf 7674737355146901635140) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 7527172385566955733016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110232232) (lf 8560117987306438590472) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14295441557) (lf 13423108168) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 1130533257969762312) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 828740400520101902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120958896734348) (lf 819750800632234030) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 138002668584992) (lf 778315) (lf 778315)) (node (lf 7986815033) (lf 6789140491931134230550) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 828755251310133384) (lf 95667712540696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 8855256906177794457646) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 7231763262812585050120) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472325) (lf 3416479) (lf 8707800060372300988486) (lf 13758472325)) (node (lf 11216124835161132335144) (lf 109962437656616) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 114912724082885) (lf 8855446067257749012544) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1153030365385375752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 13690847308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1130534357749841932) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011597586640) (lf 9076545759876487626766) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 9298059825442386935848) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130538757407031332) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 1044925280483049504) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1153030367398641702) (lf 2617368583)) (node (lf 3020201997) (lf 8855193843688383250456) (lf 3020201997) (lf 3020201997)) (node (lf 7047028807) (lf 954858784151945262) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751))) (node (node (lf 122889) (lf 756694357796782104) (lf 9003074071839315427408) (lf 122889)) (node (lf 93091568025198314593337380) (lf 117659287601196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 1080976068271784012) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 6789041407241773760524) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677910037) (lf 900827139132686376) (lf 1677910037) (lf 1677910037)) (node (lf 4362543157) (lf 131955757547606) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 1130538755930636302) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 8781587005880947834894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120685952419553314) (lf 107215269249088) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 9298239969427482083368) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1130533261190987832) (lf 6510338127) (lf 6510338127)) (node (lf 141303419248833) (lf 936849882931986464) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122313) (lf 3490139) (lf 8781541992974418231352) (lf 1122313)) (node (lf 3154436111) (lf 7822203197156533583896) (lf 3154436111) (lf 3154436111)) (node (lf 128107132035271) (lf 9298023803242437673012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 6789140484234552836104) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 1153056760375722092) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 9298239993616737894484) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 9002902897670079692812) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 864785697394393132) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 7084333443002902364200) (lf 101716973658265) (lf 101716973658265)) (node (lf 712789) (lf 1130494776001740822) (lf 712789) (lf 712789)) (node (lf 974935) (lf 882786895388737556) (lf 974935) (lf 974935))) (node (node (lf 8486322024707295297670) (lf 1080973872671359048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 140752589652176) (lf 1130534361642156102) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293449) (lf 1062958370958917664) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1108016358136594464) (lf 1597579)) (node (lf 7046766601) (lf 1080980466318344259) (lf 7046766601) (lf 7046766601)) (node (lf 7822338331541218279556) (lf 8855401020266358947884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130538762373087342) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3244399) (lf 9002902928456405270596) (lf 11476770955)) (node (lf 7583686701) (lf 8855355973274968883224) (lf 7583686701) (lf 7583686701)) (node (lf 59928551710789) (lf 900825483825446976) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 13690830915) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 116561118134336) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150867) (lf 140754333794312) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 1044913185855111182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 900827139535339566) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 8264961092519480180776) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 138005084799008) (lf 1810643) (lf 1810643)) (node (lf 958521) (lf 8560117995003019984918) (lf 958521) (lf 958521)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 9076861023945032040484) (lf 13221568645)) (node (lf 1044936279962468488) (lf 109961363914776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 963880284776317062) (lf 8855301942174068244526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3539325) (lf 8781695123058330501190) (lf 1171471)) (node (lf 12282405043) (lf 117659019165736) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 9002947931467330224136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 16912769148) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 131955086458956) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 1130485979371716622) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 8560117990604973473806) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229469349) (lf 963877534721294388) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130512369261789222) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 1107975676205760544) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 1153049059096592422) (lf 4765048839)) (node (lf 95119232770189) (lf 7527046284777389129752) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 7896161322331974303790) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 747672307484590088) (lf 6912794663) (lf 6912794663))) (node (node (lf 106505) (lf 878301993096364056) (lf 1153052360450097232) (lf 106505)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 9298113888429124780108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 747674506507845644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910025) (lf 107213658636328) (lf 1677910025) (lf 1677910025)) (node (lf 35737953443865) (lf 138554572243056) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 1130494775867523092) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 9076842997451894620174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 783720898397323308) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 140754334187576) (lf 778319) (lf 778319)) (node (lf 1157563658807279808) (lf 1107986671322202144) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 8560226100085774745656) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 9297942723055982067736) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 8855337974269622157364) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965257) (lf 1130480481410842632) (lf 7583965257) (lf 7583965257)) (node (lf 131407344877742) (lf 1153035863212032012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 828746454143238280) (lf 918828892922937388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 7895990182247599030312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510256201) (lf 1130517865746268182) (lf 6510256201) (lf 6510256201)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 22542605918217) (lf 112163272900684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 140750776483872) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2442924c19916493cfe9248f3e828b03cc0a24f418c02180c37b4f3f9e7e1e6c7a052498f421e7c7ae524790c222dc43450d1946e066c5774cd589e6140427d8cd4a10b4214868879f20fd06ce0cf802f04ba06ca842c7a10f364212922c0f30249490e07580db01c63b62920c09d018948fe04e80bca47b1e943ee478b8b0229123c4c7890c1a1e2a91dc6d50fb148e60889220a46f292c0cd8b5a83ef069433881f6a46b0f648c652338b8e17ba918c39d04d548be1e2826aa45b0ff42e085c3084948ae61e82a5196d17de1cb839d07dd17d62fb859d0be920e64668391108a20e2914c315244f231c419c8ad106548963bc90e08a530ff43028529084a17340888546a4470ff432184250b9a15040c952218b9a064a90fc6010ded487690d921d033a28f290eca492437066c0cc8b22a4331e1c3c2832f0ad50c9e193856aa42f02740635215834e091c01252138cc21bd2908c30903b5483e1ec83e8a41b005c30e520b8cbe10be1fb842ea1271e6c3d09092a41319ac37a520787ee017c2185205834a19b430e52038df61fca900c2290cda01940f951eb8cda47aa405c80b23ff22c43fa4825915220928fec68103b247ee37d888c904322bc410485390a622bc3f94e8d840e087c74651f98f1e381a8fbc46d08a634428fac245051d47ce6ed82cf1add47c63a88d6ea3df00fc21151ed8f1e401a8f5c71b0de947a630e87a70e8616c2455c6610d211fb63f688aa881f0fd4207442b87ee10aa8f3c80923cb22bc4294fb7a3ca3f2c0fd8fb6a3cb084c1038faca3c7067c0d9416f80c6023a0b1c16302b205bc7b851df851e1be288ec6610d1d0b8e38d863d0f6e1b6436b87db0fb20ee42e191df0bde098c2d480cd22b644748a8876505c60e9a8f0c3f50c4a117c20751df8fb60ee4066915b223a4544122876505de09a2051c245014603128eed1dd01ca034c78e51dd9daa037477151db8ec21f028ecc5c9082a13228ebc75d0eb218728eac7770f8d474e1da86b30f6512d64418885108112c6258859309691f0e2e787c287e71e943e087c30e7a18f430e43f1834600f432282ef045e073204bc3f307260fc204ac097001202523f4c049083d1f9e00d8015018d001e00387e90fcd4746350849a8973028425c80bc888b01c422251cf8bd21f348e6d11510f911161ff85670cde11128e5c1a5064608ac0fa51c98c9a193c7b351c78c4e06ca8e2c0a3050203128e1c6370d21470616383a6a37f0afc1994f5fa37e3d7c3d08f42a37f1e643ca8f3ea37b147c2d851bb88e646c28dcc24504d11ffe45887fe913b22bc44e51b78c8e012c210484f90f6213a8dac8b11015293e19f8a4ea36711dc8d8c665235146be07a83a6a35b03cc409c04705ea04923f5c7eb102546ae05280c6887f0ffc21f51a987fe11028d3c66b0ce60a428d0c3ff234146960dc8024a24f006c0a1486ba24e21aa8d1c69d0de946863398440a33f19c40fa519d834a07da8cdc0f7028546660798142a32f14142f751958b8e44228c9c3c52205464608f81110049046608681190049463e3098764a31b091414a51038b9a440a8c5c5c90a894626337918787fe11128c2c3ff0ce611128c1c1a50ce607da8c0c3bb07dd45fe1de83ee90cf230c43348019142200244cc8a9113145f639e8762a2f71e943e15179916221228bbc67303e945d644c88a910951fbe3f7886aa2e722d443f51718ba245be1dd8194a2db213c43d8810a2d70ee48a45169909222c4437510b8ba2442a5fbc5d317ed459e42488b1111d2fde1e4819497e31d4c1d987b09087210c28485050b862fdc3ea8bf0a2cb0eec1f44c7f8d3a1b62604c82d115a22e25f8c3bb07d20cf463f916722260db4157910b032630245f48c0117e203f43a983b30bbe0f4c3bc82bb22c931fe1dd83e9067a442c60382a7176a444c1b68c7ea2cf0acc157910b16cd33463d3873f0b6131fe6628cd118fe32442ef81930ea60ecc1e98779057603f48b2c7cb05b2230646088c31051458e1228290a2c3198c347515f8c021e1a34cc79b0f3e3f6234bc6970c021a628aecfdd0f42403a8adc60d0c261bd28acc6010c061bd2604c2af1811447e2ef911ea2af19a43c35155a22a22ca8a9c5df0dca1f1a8a8c3b907d1453e1bc83e8a28b0dd48884bf78a1214142e18bf7221645128a6c0b70329452e0d381a9074d451e8a383e4a29309141375147a21a1f328a2c2b50556301a8a1c7a5078e1b543e25141a2660f9289fc1b7077e09a289ec83f105722dc415513b8802100c2d8513985760b6289bc2bf226b09141df83a6a26722d441f5131947e2bdc897c3c1022a064a896c19503220f04092512b86e20612894c11b030d448e31b868e9943190c21146fd90121bee4578814819b1bec30586fc8197032c00980cc97ef328488582af17ed222615a8b3290871414284888916651fc63f88842911314142849123056a2c623f2c7e5111217fa893c8a71191449604081390309448e1ec8b3322430a94572511f8dca1f3288ec3d90fb5446e0798024a233147c2a348b5916e22d288bc061018d445646188c0a2270dcc888c3b707d1443e2ff888d115e2222886c8c1118620f2885c0bb22130f140ca4efb9df21c1c77d51078bae17a2882c6130c060f242e9819322061f1408a8768a207045c0c951018116061a87fc495098d) (ReplayFast.packedGroup 6 0x475603091a8a38f0174934515d80a2480a8a6c65323f9441631093029187195c94548a180be2282294c00d0a510b8e34e82e2916f1ea488246998d324572456c3fd2629229e383928c9117014493b45fd80b617f2442c05f2569220e1fb926690f7017c96a4879833e471a43bc7a523b521d62ee91d490e717448a641b1833e06c20d7c19f035d06d60cf81b488170fd4205440d87ea1032209c3f5082507760d081dc83ab06840ea443187ee10c20ecc1a103b1075e0d081d6885b0fdc216443387ee10ca422c46324d903c642280f08ffb22143fe4865910a220a41dc88510c9209e41d88268ff320ec3fc485b90f6216a04dc8a70135218e4538862905b22b441647fb916e1fea430c8b710c120de46188369063230c41845ff911617fa2cdc8790b3521c643a859a906f21c42cd47fd90ee166a3fdc8730b350e4641b839081e31ff4078409b8ff6026a939c7b70c7a49ca98bc65f00be135421752d780b24b5a947c05f251d4abe22c92ae86030ffc18052538346494a0d9c62d0365482e02f920aa3a310048e847c38f4a1f0a3f4c3fd0fd145461ec9150a38b01ac8e241f3834a07ca0f8c1a503e1126e200849a839f068c0e741cd834607320e4c1a30391072e0d181ca83df06940f7441f87fa107a212c3fd08491a963d486a48f831e943e047bf8f4a1efa221c3ff08850b2e0d482ca8a57100c29541c78346071a3e2c7a50f8910861fe8420883b0ff420e519f80de467a96cc66f25b1472e03791caa30701cc8c151b787fa46da8a1c5cf22854c5625f8420a6270e841ce8332a623147c2b4530f8e021bd2941c22925d50b9e17383a684e703cc941426d84da0e5c139530d88ea46a2985c067230d4c2633791a8a4db00d493651fd840e47f2959c067240319ac8d451378d3a1b5a144c63f25650a0e1ed913683eb08a403281a5240219b4141828903e94c1e1668124a60b0194114929c903f20ec40f5303843a4b7a95fc20b257d4c06181854f029107d60fa92ff862e0e9a93dc66924f6455a97ec6690f0947f60d082790e1647f297dd1fb0d01473e2ec91cea5f3023497bc00b0191467e0d2832f233d4bd693c8680a5db0694192867103e14a760d2929ca4db0fd4312926ca30b0fdc976453f80e6461229cc53f0a714bce0d0827f03b110461fa841083b706840ed52bf8342194c95f52f187860e9a945c1a125ae09fc94552958c7a4a52975c1a525d54bbe014816b00fd4bb62a98430a4eb068493a5177834a0c948bb52eb864645da974c0a10b614b9e0369186a5cb1894326870b0d014a76338929ca5c719c43c252e18d3e16c296fc7110d014b76424807e9f6b03bc0ab81308ac705f47da455d8ac6157296dc81f0bfe20ec44552d987fe01c42b38442a53f17242a348b18cca11061ff8067088122a611b8694912f22c444b489f9152227a946c25b0c5612b495d40cf8036033a450c3110ab622849474fb58076024a41ac8c3106a0e42795c44701213bae332929e9cfb3bac73e80611e56036c7da410581de055c2988035020949de0d08205251939f693b8e7ca5af195c26c842ea5ab0c1c94752d38076023a968c73d0f0d3bae7da80db01c63cac90b8eeaa59f0ffc332847b08814b360d29176a59705dc049454d807602322a4c5490b3e153295ec05f25794b2609285cd22dd108e1fe8422a58f17340c852c58c6e198c34852c38b56169c2b448218776063a40ac82110294b061cb828ea5530f5c198839507d122be333822d09024aa2401c0350a6203bc2088131108e22bc40145fd8bfa17e495fc30703b54ace1fe804525650bae17582e1074d4af694492812423068490852bb8d361ada95cc319074d4ade13a80c8a56b0fdc1889267251e4a06940885aa5671314210529f8c724a7a2aec55d0b614ac609e8184a55f014c94452ad8e820e9a194c329065a0e9a955c1a503e911ce3328473255318e434a52a790b61bbc43d88a2a54b068402892118cba4842951c69d0db54a8613c86eea53f11cc347529d864a07d294dc3f5005a104294cc719252f198437c5271a4e21b5a94ac73d0f6e1d8a2b2c5650b6147fe12683a6909347fc4245293805a47ba948c73d0f094a3e0d0865f03b5472e33391caa51b09dc0ec528b90b64a040ec528987ee196c2a88430a50f153c3c45285a2f22152941c2f102494a0643d881ca4ff169c263527d8cd21e3493dc6130dfd49e68f2888ca4ef039c7da527584f20762939c6d924e3184c3b151ef87ea18bc29784108ae30ffc23a91ee8adf15bc2d28570a34301cc8d0526f8a3e15b2936c531082132861fe8ca0a4d70c4492f526987ee10c4096880710b1499e32d855b08611fde03f833990f61fda19bc33707360ce2932c039247d498e31b8694a4bf068492f5261801a00240a15203834208240ec920300fd497e329805b03b510f61ff843c914304c440d88079142201a180c06d08810bf6180839505f949762e0925b8bc217ba8bbc07322ed496608b85cd0a8d495e23e86390d1d052e0ba816b1ee9051e0a58015028d1db60d18043038d0d661ac834106a62a1a3b3c5c10bdd1b863b686050ecd1b7637086030db932c63a98755196149563ed85f4a4a7191c0e7525181f6009229cc5390b61493e39e8764a49b1cf43218764864317143ed431b86420c6c1d35249a492292a925c8d10332)) (q (ReplayFast.packedGroup 6 0x4184877934d80be197c93a522f8a6210427b1ce1900c60234047822d0906120483090d92162017c32f928d006e3d8c0da922f10114c0670c806326fa205c42a9387216200dc9a688510fd606d4848808d045a418402f865f251e4c04218509182ee05ec8485387890218e480c80eb01c64e9486c537d9c32018c8bc91b5269a42c424092b7011e06d40bb80331f0d4d3601b84110a5a14c47c3817702494ade03184812732023c11a8177212342441678f8684e740fc95b827327154ade013803f007600e48588f871e0214c412b928284e705ec31384570ca2386403193a9011e08a4830805f0f3643cc13990b108fe436438a928d256e1a02139d34d0a5a14c41398f86a69b00dc31392830822211c8bc86fb111e076414f8680a38f03b401e91c721ce1e84848822f27514ade7b1888d245f47949a6854f0861471e01e80ed00c608cc0488483245d3eae07590d89c33018c70c81f91f5640fc01e93a92122087410193b69f57084c0fd820f21ce41848e590908acb03b40318fab004e00fc01e803b007242c481f8f871e0214c412b91c704ae1594941c21308c64ef28e3c44708f64ef410990e69f5703b40318fab1ec6471c0fc8091275211ec848821d21cd471e1ff8063250641848e3844708ea11ec23c90b121ce436431286530e2a1a04992888f1e0245e404e9391108a40fc7c381a3223515968d890e68abf157c2b2528380c619cc8d49283212211ec9cb4fab81da02fc8e3847b21ce3eac83092832715471e031808f02f642449cb806323613eae223938881db03b49dc8f6281db4eec78080391f5601840768091011a111c8e3906100b64adc86385530cbe10c442a885d22f2207c9b3909102fa3e1c920827503b207ec9c3903f21ce0fc424090f3267a42c295bc44700c211d423d84792162439c86c82072719471e03093bb1e0200e40768091238e431c23c922fa1b203ac80c51c780c203b490c90ef27763c0401c8091088e02747d58e19084e01742a98657086215bc42a885b22f2224c8e390e709024ed433390b1207e07cc3198037081e0a0424e922f0179471e87780610cee1c2c9c38bd1263a1cc49d690b081db4eec7808fab01da471c8308229045a4e828e3c447277e40fc0fc91c7218e11d423d90b121ce4e3c3299390a38f016c0fc809d00c2154c32f843110ba207c9be40ed9f564eec78093bf207e018401c808f029e03b48488229046a05f483090e71f0e016c329862701de4adc86384570aa6471a95bd2b7229a4e8a95bd39b08d242c486c88ad0c020c02076c0610072023c0a781f9013a3eac3d0879f21ce43cc87b822d0c6e418402d8307256e206c40e880710b64ce4877865901da1a3c39590d9278246a486353c18aa6114421840ed8c1e18443328025218e03b4098c55302614ce63309338a56f4adc0ea53bf845e08cc9d053bd8c66478c8b68410a7371174231844b21b24e6c8735387843a084c9c353bb81c640629dcc0db20314ede8739061276b199c31d93b3a55607cc0e6828303954ec632381cca75f08d484853ad807e11fc04853ab8c8e072a9d4c06302f602329c4c47508f24e229d3c03d038d4e964568f00a747480487753a1a716439a9cfc06708f602429cec067259d4e6e8d990c6a73300fc2408090a72f1e848735395867a0cdc1838b9ca72704541e085d103254e4601b86270d02223c8bc91b5081e478c24e825124c94e3e23c871521b14e36329938d011a4e3c38a931ca71f223c44691790df621147c3817d02ee424495f8faaa71b00e4780871526494e2686c90b1271247ec7b1538b8f424242983c037082206d42969306a3f7194c8fd53898402082c9c3d03f21220fc43cd90f2a70b194c10681d889a3014410692ee8997132c2d084d0a69b1bec9c0928f00364d329c1c65f00be09e42699268a6b700d49ad53818cbe017c9bfc6fb26fb4adc0ec537b8d9e1cc29bcc28b26ef19b48ce521985164862992d3252629461602e9184a6eb0dbc1f4537387ae0faa9b8c2bf05ed4dbe33881f2a6db093430e47b98f721b829b5c54108494da630586d6a6cf080c43d53658a8604929b1d15911554d8633086350e321a429afc5d1267d4d7629680350821478625191e0a6b714c420653598c6a1a4295fc05b257d4d5e1ec83eca6ab19ac8c353538b821512946c057251947ee98f871523f54d460b0830b0aaa2a2a9a7c5cd0a894d361818148a62b00c498a534b8c5e10429a4c1db250210c29a3c12908614d1613b81d8a6870e4c19d53418cc61a5299fc3bb03254cf601a91eea6370c1c98d533b8a624c8a99cc71f0d1d4cde116806501214cd63319290a4cf499c818820720514cce2e88190a50b4a1421853318a8a16ac264532fa06e1e848174ca18a823282996c067087d4cae03391fca653125c05453279b5a16c2992d167263947ee8fd931ca6474c743128035111e45e420853218ca210ba98fc05704ee194c0ec531d8c4a1a0298dd20b26334a049475317902a075298ac4a523c149a6934920aa60718fc210503d8e2a1c4c81e52d587b60cca95ac3d922c94a3698b865f04ee49a288ed15922394a2e8ad92fca4ef1f5c04b526d8b8e0642796c4d509a63cb2934c85d103e0762933c21d040640b290cc66d03e5480e22e84512065110e3398442a3fb1994221480382ae200a8edc6712431) (q (ReplayFast.packedGroup 6 0x51b63a4882b28f22c6404b833d032603f41788af705b20aeca365479911251223dac6b30b7e1ed2a3bc3c922f551d62df91d2a8930aac567541d8792440aa0dc4b309222caa74cc4910965245e2f085f29113506ca0e941b029e245c0ce8b31078a442c8c985c716522cb40c991310b7603f44448b350eae0cf4a1f82bb16120dc41588ab6911351244444917a836222474c891716693a66a0d83c7289206745984917829e506c48d89170f56067459883c52326171ca2a8b2d22621d4416683570dc20ac40738ab701023a62a39c6c90d7a1872a38c3cf288f1774a23546f879e1f2a9bac3d726e951b6584946787ae0fbaa0dcb1928ce506c2e385cd147e2cc42c18b2ca8d74f7c9f88b08a837519c51f910b16520ee40cd8b31283650d457283ef16560f5c06084e90bbe12443768b0909be1fbc46493f0a8370ee40ca80ab22162ca43ea87d7166a2ccca0d85bf28d61eb45f8875115ee500c596546b89f616fc1dc88b31176445443184b30b2e4fc458483d705662adca34c36d07d1519e8859193165a519c59a946b07721f54a249426a8cf245c48d946715ee442c5949193165a16ec1dc83b30eae1ec445c882d28d20cf41b78b0905760b6407e81930b8e51ae2c08b30a8d3442c5949193165a16ec48b891b28ce2bdc3ab83b928d203f41f483d716120aec1a2943ea8d3464c59683b91236245c0c38193031e060c01c85c7015e018c5988025026e15d4597546787720dd408a8187031e060c01c80af00c6024401281b705820bdaa32d11528c717649f85461878e5122a2fc2bf28bb06dc17b545b8dce1f32a2cc5a70999515e15d8757287d51562e391950326010405781090049514e15d943f876650faa24c5c5289151463218420a89f19b40f8544d8b8e064a9ffc7790f964ffc3d1544b8a4603eaa24c7d12845511e3bb87caa88b22cc5f8544384d2510632081cca87f0b6441688b90f6150f61bc8081030950ee08a82faa87306dca1b87b704d550de0db82f8a86b0ee49fd54338a3e15aaa18c1d3062550be15d877903a60c4c41988c727e150b63bb8779191d50ae24884dea85301ac01254278a2217d2a12c7510ea631eaa11c6cd22f550862de8bf0a83f01c48cc41599a3605646c3541d833228faa0dcb3328331ab4594541787aa2b92a0ac3bd27f5504e43584daa823177c2489408a81f1bb43e6540d918a22d45f8540b978e1bb45c154098f9a21ac26f5407a4620fa2a02c5bd0ea21ec2a01c121032550068aa87b0a7ff1fb446353fd81fa064a9fdc3d907dd4fe62e3933ea7ef1dfc3e553f5a22a4fc29f9c5df27e30f4c3bc87caa7df16942a153ed8bc217c29f5c379012d4fa63378440907720ec45e53e78c8a07229f2c49b0b614f8e45d886309654f8631e87650c261b5a9efc3d722230d9c88841c7808e071a9eec1df051d4f6e1b68696a7b3171c8b7532b8b8e06521f6c3d706de0fb2877c3db25fe0a62429c05108b2197c03f88530861124e31990ee872305dc0a2430f8c760c3601e81ca84ab083c8774253831a11ec09e8092831b11ec995412b831a16c204dc19f07ee1fd43f991b50df647948f1928f085e10c412a8253061e0c340958391000e124c04d511b80d2446a9ebc65f03b14bc63b48763057e4bc29eac0f505954de60359378819f01a4067814ca7a70a2c064520180da48029e8c7210d254b76016817525ba47ba9a5c53526954d262a78303269121c63f78870a43301ac90c53cf8c261da29e6c02908ca48ba9e5c04303954ade32392b6a7931c8492b5397808e4e5a983c633260d4f1e323804b27654f16037832325554f0e023864505ea073220fc045083d4efe31390eea777191c0258424a3a302848e853b9805a01fa301c6130c061da29dbc6270c9a1c2c40790eea5d7088c97552b78096108a80cc47111593b26326870909a64ada076c0ed1d92039c80c53b58c66103c8f1849d04a248fa9d7c63908fa22b29d2c04b273532860248ca0915b011445653a38966218c43853a18c6243ba9cdc227276949d632c9274a72f08c431d938f85da07329c4c2d127114e3603891b0a71718cc20753818cca4e029c4c6310369125624a86a4a70f18ec34a538188ee0c029bfc67303e54df6032808ca5ef4bdc04753018e2a114c34052f58cc21c8434752b7a5ea10ba8e3c40f22ce1a0287bc061013a4e02879c225012143be017825723c5439e01a82cf036943669bf8808a18f016c18381daa16319140e650918b3a15b2830c3bf229140fe09b80fa9f57018c0bd80929f0f08cc01e806527693d8e31d81ca9e030f648894e1985da063a407d1b5111e1a023f5c673261915962d285ee84e700dc319922f059e06be42887eb036903b60768565218e38648e3903f035e009c01f803b007242c47c38f01089614c412b93bc835f03b42b290c7238e09cc8738063035e111c228844b011e436485881770c72108c45692c6835f03b42b290c7238e09cc873903f1c32018c7b1861f0c6618c485890f309024adc650808f08463e1c0a7852d00663eac0d7880f1002041a7d5d01904ae3c044568faa9ec709cc873903f1c32018c7b19387260242c407980371f0e48bc42887eb036a424416793af01193d8e13990e7207e38641668f6302ee05ec7c382fd006618dc0da880910221bec42790f7245e42c424088af2672) (ReplayFast.packedGroup 6 0x8ea08fc11f032d4fde2ee93f6a8ab0f14a2a554783c61bcc8b15545822a0ddc17e82f70e820b0430e86f32851550e1e09102a2ff1f4c8bf51cda39a1f2a9eec3db27b9166e24885bb0b3555061d08395036e09aaa14c291052a0274a14553f875e5012a9ec5d1032954ee36a87c2aa7306dc1205537808609940e75285805a1894328928500fe1fd43f9917923ca10442bb94e4a50b194401686250b0e15f49428410a70b01449c2553588f25422983d179236a4c1a9b5c04926d554ce24088b0aa6300dc3198410aa5f018c0798177029154b68c29281218d54ae22c846f1e9949c631e9270aa530b540da5527859a1b8297dd2fb03b14cee231933aaa471894231914ca69718cc9a541af8c6600dc0d7526980be49a29a5c0372a45230e02f88c2835f4d2c16a81aeaa4b00dc31991e2a41b00649065523881e45b48f147f7a1ce05a43fb8810a4d3197c934552189821442873c63321cd547e24e951d8c4a103a445c65f1115546e34e871b0ded546623895168df31a74335871d0df1545e25e91b6aa23010ca8854f58c6a53d2a8ac13d0305544e0bb808caa23190413281caaa1f09fc26c8ae8aa1b14d462b484990924bbaa85c6fd23c5542601c8090aa0f0bb42a355058c420834340537f80e64dfaa81c27716c154061988203060e2dd2a7fc721019953f60af855310a553de38589f8892700dc31994f7092553ee26c89a4a9bf18fc01f847f29bd53e62418696a9ef45b4207480fa77e189c40754f58e4a1a42a79c47524014a6634e9298a9e309a436e54ef8cce53ba8c7d18f0db153be1158690a98b011ca6254ed86460902a75c05f229953a633686f4a77f084c9df54e78cd6468aa72c0530861538e1fe83ff091553861928786a9bf12f421054db80a60854a6d54dd8412536e0ba807ea9b30c245c354d79136213c2074823a36a208aa6ac85b1145534e33381f2a9a320540ec53c78426203c43c48778b960f0c43b46c78ce601cc9e341c985de072235dc6bb0d8e1872a67c63f0c7a150aa66c1a7034a0a3aa65c399032953265fb8041293d43fe28386cb0b9e147c20a94b90a8643fc8eb54c78a3e1512a62c2f5295d530e1fe8401098d53062db8e98a97f1b1435c861ca97b18343008768a977123c2438665230d52e63418435090952de2d585a70ad94a8e38e92a2a96b183430786110ed248e401254b383be0a4a9f1c3c90f811ed62df93e30f6951de2e99476a93f174ca4f54b1822a0bf2a57c645039d52862e994a0852f078411b4293852e0e7414954ad822e4b1aa35c3c128d552ae11f94a5046d52a608b8544a94f04ec0c254a58c76073aa51c5c7225d528608a949f8792064aa4ec3c917ee13043e1549b8fb617c2666c7530eaa3332a0bc5c5282d526637181d107b20a42a4bc67103e152562dc8bf081f7042429380faa29f0f648a75493877a1f541f65491877a45eaa47c3bd0faa0fbaa46c37922c9522e2e385f0a9130de495a548787764dd2a42c06b03dd43a633e90e8a8ff1f6404b5479876206b41ad82dca8d704540c7543b8c82072aa0dc3d922894f3e31e93cf0db5505e3ea917aa44316fc3d948398ef20aec41c87caa26307840f3838098130c8c0379198965f1d149ea48898c82072214fd47916320a7c5998c09067a2224a428a3e9113302419e829f166651e458c947f18122224567941b166a0ed4a3c8b190b720cf42ec8b2f15ee0edca359145118a0e6c45a87b10e9250ea597c33d17e20d141ad88b316122adc88a83d726ea0e541cb8b2f0f961f1ca0b86e32901302614f8b3311122b3ca0d8b3528f22c649108a3f290e2cc460485d9226222cc88a93f11612474e1eb9164965f1dbc3bb8335027a2cba898c29f166651e458c8889159e506c59a9221290e2cc42dc83b517e2474ca028b29165a17248984c098b720ed41ba837906de2bdc55b8b09057606b43a98bf118120b5aa43ca3f159e0ed43eb927706ea0de41b78af7156e2c2415d81ad0ea60b5c414882d222a22e43da8b290a12170c2f985d527e152160cd947fa4ee2cc2910d47916320a7c599858b0afa161c5988b2f165a1f5c89cc5c127d90a7e4448acf28362cd4a3c8b19053e44e457b837328fd44e619e86af076a1d4c3d788b9105a0aa455b837906da28fc584913901fa03fc59683bb24410a7e4448acf28f22c6414f947907762c62a40c1df0521506ea3c8b1911122b3c1de941b07622bdca40837329060a7c59954838fa6025aa40c889159e506c1d88af70ba651e458c83bd0326520459987d30f820bc404b5481956e22241548acea83751e458c941b0faa2cc40cd8a3f0fa62ccc1de8889159e52041bc829f853e0fa41ec8ae4a9031f4c5998acf28ff0aa455b547d8c8a19043e2547b86ea025aa0dd41b28f22c641de87c30d96173c3e0874928f62b94a3e941728f22c64a3f809728f22c6419e837906e60db451f8af716121de415d87c9118a20ac0b382d8a8ff2ccc572947d156e1a5c33e80cd21d151eea0a8b18a83751e4594941b118a51ec5988b190faa0ef4a338b0907a61de41f783d915ca1f24a3ec6ed165551eea3d8581165951eea3c8b19077a440ca36c58b147d506e4448acf28f651e458c886128da1f543e98b31166616dc35884f7283551b6a3c8b19077a51b42e987c0a8db174ca3c8b19077a51b2a3dc0ab17ed)))) (q (q (ReplayFast.packedGroup 6 0x25a61ac10f07ae335461a82a1173d3356ace8ac085870184ac4410f98d62c8cafa9061034a576c12283bf023a0b0c307866d021e50a470c8268858757d4aed82452b360d9c1b99061034a5644955959700320194161851323ba335473380d71e39043e08795b72bf3168caab4c978eee325a830c3bf07de576c122828f22c60efc3ec871b20c209ac90b81a300320b0aafbce8f040e3b1aafad1512bb557ce15f8330abb731acaed8b22896713ec25955f18e42121a130c261074d576eaed95ef86e65772af6c2b318d15776aee8aee823b0efc08e80b5031d57ae04695e70076063a3d1c7790f4557a613c901eabcf00e404654979a1a087468a5485a92e5214aee8b81186a0d3c3bc957f1e8557963b182f8abc7018c0a155e18d0a1872aefc0a3248209baaeec2a11581576e63595caabb31bb480f55d58072023aae5c3bf07d22c8aaddc6630f0d5676ace8aeeab6b4984031808c9f5b56d410a82091f5956d672f81fd1cb956a63028690ab3b074cace52f980c24be20a4c0630291569e01c8268a6df01949b755a3852a0a3c33686f180ca4aaa161d5550de21bcc161952cab3b0d3c7e142c38f4e0b0aaaec24104724dde03281f699f701949bb4c6b87be567463582b519f531ae6358245075e0efc1e7955d067a0f9441e883f222a22d4ad381b706d209acacd86a72b45569eaae8c6b0d7a0e0cae58282aabb0f3c63583af2b3a1af4ad3955d117e1fc41f282b506c62aaaaaec1b7048a0efcadd81212ab9569eace87df0d7a56a2acdc3bf2b3602ec1768268ab3b56745ae55558d925552acecc6b048a0efcace81b704d61a9c89f80bb2baa0ebc35e95af079e0f9441e883f222a22d4ad1c7b30b2216fc3e587791925567635e82b12b4e0f3c1d795b507c95576134826b01761a9cace87b299cb02d41344c6b99ca0a8c6354ce5879e0ebc35e8ce5117e1fc415195a307c933961e7957b075e1af467295af07ca20f488a82a3186a4fc4a9f859118c20484aae4ce586d20efc0db82bf05ee04849e087490f621ebc2df85bd0d4e336c05d8ce4aabb1ecc3d886a70e925572adac83f116a500cada55d7a92e460c0f7806f0add57561ed8245077e06dc1b481df04d6458c38c8238aba70f341a483e4aba357441af8349173d5746546834714a9573e1d787b0ab9b1f747f055cba47a369235ec115293e1af2a2fc5990f9533ae177826a84fb09f43e446bd8d7a33ac1558c2299d71af4675837705622f52675c6bd0fba0f0408a8fe106c20d2c5ea945f193533960db826c99ab335467284e919d5338627d8ce0ab930f0ca1c55c7a2760fcaae2c08b0a1d1f0e36587c28d7b1af41bb95c385622b02aa2c59f0ad5503e2ef940e919b558c46646bd8d7a5512ae0c7dd0e6d041e09d84370add040e0838003020555161558ad8a96306a4acf46bd8d7a312615a8b5a8d7b31241588115048a0efc56081b7227e52c413582f7016a18f435e81a9073624dcaa254598b3a5162adfc39b05ed312662495a0aa731ea412483a69893564c1df83af022a4e4c8c9946b01560a8c6298c612af606dca9c95bb05ee312445d954109ea101c43186a7096156f60308090ab770efc0db95baab3702ecacd55bb85ee0bf4aa087490d4e1eba1c7c51f24b109f61c7827d062556e645a87b2ab6f0b0489a556da8ea20ecab655b5aa7e2f2a9bdc50726f556ce3b182faa2eb45d435b55b1821e047401255398d1a54e2ad7c36306962a32ad6c5c92ae955be346956eab57105426555a99fc2569e1b0836314a955b62df86b32ad9569600f80c6ab470d8c53d55a185460ad4634559f85820092161c3bf226a452c161861cab3b16fc2de8cdaab3717440cb559985620aac5b755978522564414a558f8326563c0ca42ff822a0bfa9b6d14b26da0e9aacac3cd1625564e15182ab17c5564603592aaab1f010405e558d832a064c020923eab1730f41508ba8ab13028c920913eab0f0b0c1d3558587fa560e1ff8484ab033c7c3ca8f26aae70efcab9557f95de03045a3557d808a1092abdc2b105462e02abcc7430c394c2e247930b090955de03281ee99cb02ec6725575882a131aab9c26b2ae30b7c1d3554b8b9a552aab7c1df011608faab6c0ad2ad713a474c55698a42150aab3c249092955961e69140aac71fc41f25561878a02ec137555f878a02ec8a454038782500aaaec3bf036e550417f52218d5a4882aadd3ab039600f42475559822a0f040cb55578782064aa9cc08b2a7155561df81c32aa70914135552d8de21bcc30e53ff87a64ffa942c44d250954a632f952caa0b194ca8254dd80a25372a6dc45929b54a0e01b92829d93114c76453018ca24c02992c45f264947ee22f91faa8b70f54a2d46318c6254a2a60c51f295150de27294c0a7830efca1b44d188de13429dbc213276d4ef602e93c0a68b00dc9de522f806a48ba0c4c057268903c60c480f0a7ef0f4c9fb553580ce54d29c5c0372715546e334951aa7af017c9eb41c98c8a0722949c465252530260bc8c088723018c1c854038b9a500a98fc207263d220e02e8882aaa31364383865704f61a6c37750938f2a424aaa7c3bb220554de3209536a6d7190c9b553ab80964eaaa0bc3bd282d4f8e2e993e2861f08cc187444380e6110a929c04b24a555360ca94c90179552e0c98195013a4642aa4c1e500c2) (ReplayFast.packedGroup 6 0x652b56c36d06e60b2a1e8d57907a1583eb078a4899cb06e4672432b816a044c0c740f7865603dab55c0e701c638baae5c0612b96031aae8c00b2ba15a8e0058009018d587601e808caaf3006c00a80c4a86344ecabc85b0a44f0b2c1d34c49847208dc045868e81ef03dc3a2c74505951d7e624875e89bf177c06084de82670f4c3bf8133244e50c20f7c1ef2aee01bc0bf4875a22a21d2a22d6a3288906462e88113032150be1b78096a7cf04ec030818491130d041ea942e823f17341e280b5023d1db69f388890eda494c0e3961c99131d44644569b8d5e5a6ab54c3ab05b1064605b8190ad4f0eac1d68beca5b7068496d81d6ad4b0ebc3d956a3876604be88a812f0b324fc2b50d2d10e7a58c28f4c66f23d15a7e1bc9482ad3b16fc5f8569b8ea61ebab4cc6cf2ac1137e37684dead2f03f416c56958016006c09256938bc616c2b48d49f299204923afc75f16455a3e45a92208ebf1d7ca1a968d96b60a94577475f87764fec3af8ad8ad1731fc34e921ead13456489b553b878e54eab43c22304d15a1600e80172bfd5a0e371966cad030f1c1d3567f837609b2b3ec6430ed159ee0dd8238abc31a24af0567984d21a74b3bc6410dad59d600e8017018959ce1a18314a317462c926854699eb1d5467a47418e821d923a3c7470a4e0b2ab38c3c70daa582c8a1564bace2592c63a567186ae0d14646566f85760b5ab36c1df2cd70f6c8b15147879e451ab34c479011d599e77080e51fad599679480d71ce50b263d382c9074d51a630886170de91f3e1d5964484fb0f5ca3441338bba1f3a097c2bb04f900160998005025d598e1d99220acc3068c0d2823889bf124427484dea45304a4914565f8ca6076ab2ec3b907dd09f63bc827cac8b0f3cb22565b907a4454a23565989e6136ab2bc3972c4d5956283868d0e6d594e1ec9468aca307a414c4c6987ae0db41f5475f855e1d7c634564f8eaa0b62b26c6650c39592e1a58c70ac931cf4a5e8786ac8f02fc147564586ae0f92914c3d30efe48a49fb518f8c7a463ab1dc6412c75590e12291492c8309acb1fc0432c7b18ec0e6563b807a0732b1cd155288d58de31b86910c1a1d92ad5c5072b5558d61e683e4ac670aec46288c7105620cc16c8157062958c63008764a763012c9d8562f8c6e1d92b0ac00d002a0232b05c26f04d656be02190b0992f11e42b54bd388060ff42a146bd8ef2325a087d60b2b5e1af48bf810f2c2a0dcc5e9517f87b245fab16c14d030158ae1e7911ea9d31a74a745629a42e01b40308488ac4f0a54148962580d6485ab11c013001202f2b10c3c30ec2172c3e2561f8cfa4ffab0ec5c9099e16ac2a553cb87824f2a35ec6bd2c154f2e08a93cb28d51af69ef86bd2c17043c56c82ab16451af635e8373021e582a930d26102dd20ee258883b28e9586e31b87630c1a1a4235ec6bd2c2a2c4c5918a4906925732b0cd1990325585e1db920e8d7b585435e8b22ac2b0f0490795aeac27130436e5611879e177c1f2910d27e1445e14882930496445ab07c12916a9583605f8292ac172b041538ad8ac13147cb03c41523155816655956d194d580e31e86d8ac03069c0d28290abff031ca6655fd80c2485aafdc6410db157d60f182928f9f1dfc3e751ff8f5247faaf7c51f0b9210542a155ed98c20a4a9fac8b30bbe4fd2ac3c7a72b0d5776020804305f92f4eaee8b6f055e2f4aaeec2a705663082aedc295051e19b495551bd8b9246f2ae8c0090191572e005808cab1356249f1474b8e961f92adbc73d22be1d8a9e5d59d27960bdaad7c10f15b20a74577559d85ee191417d5593ab26567461e55a9876a5012ad0c239048201948ce558b8b9e562aacec2a32b370a745fd558b8d961f121e8c069028509f61e89115106209f441a557f8cce4672a3fc061011948ae251938a996f19bc3c34c618ce21e1a3afc2a5053a308210bce831cea085c744475b8b3a151227dc5ad0b461512161cb81054e2f8a087c10f077e174c16187c50d9a55fc9f142c3821e562408783bf28fe06dc63095530f6e1b5436086cd0f4a0a0c3af875b058613ec35e95af1fc113ee4ef89dd194e32dc646861d09f6078c11c87790d0e198c28b90e498c33184ad0922aaaff0b0c3f0522b98c20b0c91554398a4e15aa630c10f287255fc3b082a314f6161c630557f821e55fcac4c2f1293d55fe08786cd077e51fc0db826b073a572aabdc7e122f555ce2749410a813177ca044f1faba23c7c5d4548580c20194147547fab860b0c5915439a942043a830d57b2b1533ae132819685870efc08782c306e60fa41b983bf07360e74a1c80968587043c3d2906105860f6489a82e1293d0b7e3d2957285872b0467582c284c30efc16f826099d733ac8bf810e99d74184087839d07ce33ac36682c2a68b10949dd804504d133ae1df8ceb0f7d41868a895dc83830efc0e08ce49e63183c30a86f49e3f0d3c1b28a8c9e171f4c70cc6cd28ed31ae33195a90f0d0b0e15095ec821f31ac08782c307b22c8a66ac21b043e08148234c359e620c2c78542c398d62c8caf7947f021e0f5c61a9183073a0e6c1df825119aa07e40db93c104d60bdc367863d26d6025c392872904820194161919d0c1a55fc3b18f1f1e363c4c78e8f190a5a114c9a24cd5821e0f5ca428c35821e0e741df947f186a06dc13582390e4a)) (q (ReplayFast.packedGroup 6 0x6ec2a18e0b1c1e14bc8f7840b006212742518d331bfe499423c828f1a9e09dc6224a6d8466089411783ff1baa1ea43d3839f0746068c3b7833314da187432287931c1d5da613a86fea5b709e434d92da94db370c18483a5073e19ac1488e0d04f230bc21a808b186629b42aa816d1b0254bc6b4576587fe370c6ea87a9074a16bc3d385a9073e168c1d181a30c8e11d48f4861d1c220ccc33583090522383413c8c2eae9f1ea42d785a90b46068cba783ff2ebe191c8f49754aebf1ea4baf8dbb1b9e194c972931d1bb21c04904575f87fe1ea42d787a70b52168c0d1975f23d2187433597652ecf1e5c6f65765a5ca1e5c70f57639c2a4b946f3575f8c821914baf86532ec31e746e4575fa20a5d6e3ce8e16ae9f5d3cbad87a12eba1ea43d28dd11b9e189498e93010e021c448ac8dd31bbe375c3ec88430dad5d7632886531b7d5d6e3d487a703460ff4323861d0cd25d52baccdbb2eaf1e5c6e557558f425d4e3ca8ddcae9f5d3cba8c7a11ba15d3eba787a11bb15d3e328870b25ca1a04310974f0f42373aba7d74f27061e846eb94df1ba55d3e3d08dbaa4d309e4934574da3ca1bec98f8dc725ae36faba5c6250c4637aaba4d2b70a0a4eea37ec65f03f6062437e9524a99f0ef4a67574780ca08a404850d9a1b25492ba2c20700be4bea411c823056d5d0e12c91e2ae83015c103827725f543ce032803d21e50b9617293d4a5f7194c97d573f8dce473ab1ac34b2c695cf61c28334ae7700b43158410ad935b245605733844a579a405c2590422202aad7c2ef2b5d54a60fe9528a597018c01d92caae635cc4b998eb6ae730c0c947573782ea05b472650c9a19242f422e90a0ae6b14cc5c7573388ca4282b98c44b08b23ab2b97c05f04f249d440ac815056d4326213845121915cb618186fb251d5cae030808ea40f197c903572984665442a6bc4ad0062535c45354d5a9aa5542b93d07d089641bab92d071089641a2864d0ab089642f2859d0b308964322b91c2d121515c860ad8e52a0af17042a1504fa0ae112c827571f98361acc66e571da866147c2ce8542ae371784a19571989fa13e465f4aa995522aac2bf8a98abf317242a1516d9cfa438c1689088a07700dc9c4916d08252dce3588b72a06b40ec22590348f7f0ef43df54cf8faa1f02970c5c7032d44662e09118a487533c36b87a925c148a615d92288d7f0ef43e987c2887b199421e44958d7e1252368c6d10eba1f12675c06b29a5098613085a319d5477692191dca9531734a54556f86e255ba942c0532509536e01594daa3f7081c8fd540f87aa503a318c0330c6153be31b94eea96b00ac73e409b80be026aa14c60129694ed601b93b4a72b5804a14483987a620e2093c1272729200e1fa880285d30bb4afc82e8adff0ffc0d296feab730be465082f6a07f0ebcadc410b821640fab8bd46316215c5632184249c5f035c06980dd1c5d5c4e1ee83a69c5303a40728e289dab19cc30e457596b215d45a94e2b9c5638c406f8ed4ae23174ca4f82f5078555f6262957cadcb467c2b446a5adca38c40748f1c849f093c3524ceb877e0bb467543c387861f128e6d1cd0bd15c3e2ec946eae1b0e6c1c982f8ae17006c00680bcae1307ec1088e86adaf068cb6b48e3833a238ab83c5d30f895c161e791cea76f11b49db5497a92e086c10f8dd4ae07100c30c860f0f0e15a2ad8d5b103255b5e0d3826aad8f5b1c15896d6ae03190436f55ddabba48fa81fc527207d5bfe33986baadfb174c5fb809d2a992a5e27c84fd0b162a5ab7dc6370c760be2b7cc3d707b2460ab7bc579169b16045a656f59c5a039474a4a038b6e16d450156f385562542b78c19b14655b66b6c96ab81d65aaa66accd52de2081c10e8e82ade3335474482031d2d5bbe2e784c6a9630f04a5882fb05f2068cad856ed8ba2131ab75c37702364402b70c1a32dc15ba615582a312d95b9e30486170dbd0c36320830ca07f0b0481f56e581ae037473341238236048c04656e3adc60ac41508c38adc72de41518ba0adc3069411b557d8c7e55f2b6fc33d07c95b0eb61836106962aca715c0d701a638aa928c17d02f64942b6ec067007a0242ab8d183047540c601e95bc85d30ba4ab8502d94a20d2c5294217a05a5b7481882010432085ab6ed02d0442082c10b50319cee0834814502da05a40c40fe8215042d40c682381ff1d2d40b6818902d041239fab6dd6cb2da95b66b6c8ee301be399ab6cc0e501d238aa656c5790b0232b2b6bc2ab155d5aee14e8c3a96ef5aec5bb559f8782452cacf83a69f9b09ec13b8fccadab2b3414e8ae296ef2ddc150829d16c92dde5ed82a716ed5b4e30686010ec557960d181a92bc95b462c5878aad9f16045a956cdad9a0a8c1588ab0ad9b2b8c1508ab4abcb186c30495e4a28354fc1d79140ad970aac1518ac6ad93067455a56c7956a0a9c56656c5840e4f5ab61cab5069e2c1a480c921120251d44a156c1853a2b32b5fc34b1595337e2dc85b70b6a337ab5ec5e5243956ce17d873d2b3a56cab5dc2ab05460ac45b047b58d660ed43da48e38336238ab5cc6190c0e1da2b5bc5cb23ae1f02b5ad45b22aa4882b4bc7492d2d5ace1d38317051d5ac608b8196ac1f583c5894cf58c8a1d92644cc8919ea322a644c753191153062e694c08fef00b43fb480b80fe202c8f156af8b9a) (q (ReplayFast.packedGroup 6 0x9e4934899f0dca1a344d5577f9e621c7c6ef4999874a0e7c371827905221de44cc577d8f521e9c0d183ff2ef6375431d964caef706fc33b823eaef312b420757778f524822bb9c6f51a314ee623393b8939345e4949477f87460e7c19881bf0b5216b411f84450efe1a1433086650ae627246c48e2693931e644e4574f874a0e7c1488dbf1bee0c2413c8ddd8eee30ca4e4c3a5073e0a441d183311b7635e46e88dd90622156cba748859bde113c68f477f83460e8c1cf8331037e08fc31d84450f521e9cbb2861d047e16a42d683ff0ae60e8c1cf8331110a1dfc6ee89c91a3a37ec2278dec9393272418483111af137766858dbf089e36f2442c3ff07460e7c19881f9088e1a344428d891b9a16a42d683ff0ae6389c18489c98eee27226c4c399073e1e944fac3e90fb522166dd8d791ba222146ee477f8b5216b41ff857307460e7c19889c713ea1dfc6ee8dcb060e3622536ca6d1a1e11646f04a6d8896119468844458f4e56ea0dfc225045e06fc2238a6d088a4fa41d1839f066216a42d697718ad61e22bb0c4571ba11116bbc8444aeb315b4996575788c611a46f1574f84f230ca9b2ce070f2e374a9a8cddf0f2e389a987c3e31b2529b653681bf088e08bc96c9755088929b611781bf14da111293ec4571b29360e6c1845308be37826c1cdf1089a378a616c45708c63782536c4572ea118a6456826e888b06fc1178225046607e46ea8dc3088a37cc02f865f0c520c0c1848e1114da18043348e0d24ea207442d8789088e153c21984d3089637fc6f288ad2ee518a61cc85a9073e168c3d28c2d07d2384c3ed87dd0c521c8c2f746299b860e941cf82911c1a09e43144c2d9b8637cc1d2839f07460ccc53687830cd20a4470682791baa0e641cf83e91b320f8c2bd8c3a94db5d942258de4888b08cc1128dc3037e111c117844514da09e413b8e0d2402353a536cdc31baa360418383a3073e0cc422383a514da4804148862894db370c6ea8d81060e0e8c1cf8331074a30b2222c233044a370c1178dd5037e111c1d2839f07464b647088333061211145368c2d851e18a66ea8399073e18a2536c445046608946e1822f1baa06fc22392d91c220c241d1839f06660e941cc9777052218a61f48d9907c630b2222c233044a370c13c82771c1a5ddc6a741bf846606fc22286291be511160df823303f229b437d822f1baa08946e184451b02479402f865f27ae4a3c9039275031209d4181930f0a9e49f47064629837e08cc0fc8a6d0df608bc6ea82251b8611146c087a70c52353c13b805703120754908864b06065d647084629844a0e941cf97770522032a222c7a900b6431c18392750c960754bb48e0c837f29b437d822f044a07e43d4839f07465d3c4479179037e0cc42228653263e4d443d385a90b5a35e469f806126ca36243148d7d0ad6017c3c692750cd23612314c7a90b5e16a42d181a307fe19bc8f497650c8219146bd8d831b0e18a46bf847906014d962d485ad0ede0c2495e856d03ae35f413c93551b094d4602d90c724d6076493a8dd91bba09d4bb54445844a0e8c1cf822f037e0cc453691e5074a1e9c6bb84452eba36fc02e88830862372c2a7878d0cd24d92222c1bf044a35dc1178dbb07460e7c19885a90b5a11143378dcb0ada155418593510116323a8d6c29f1b1d11161ff87a90f4e068c30e86452ec106fe0fc8225045e5d3c4479179088a192c32981bf2eb911160fc8a6d0df61e9c22291ad263e076c181930f2eae19bcbacc5670f195d5e8f281f90df649d40ed830303b209d43c487a90a9e10c4bbe530f860607e453686fb24ea4794117930f1bba351c6ec97771ba25d363bf9206a61f07e453686fb24ea47941cc85a32422355c70f97771bf6481c2a7952f032546b6222822514da47948d68dbf0862153cba69771261d5d361d2839f26cb0a44ba69780a61f08941179758a35b08941178dbb03f25d3c4479179235a5d5a0dfc22507fe00f43d487a70b4616b40d197650c3a36f432281bf1b924cf46af817701e64d928d6c3ff0f5216bc2d485a3034619bc96c91e92eca11e432086451b7a37046e286291b911116bbc84452ef200040fc8225045e5d3c44791790f524c3c02f91ad2ef609e4bbed76b1bed5deebbd8399073e0fa4bbe83e302e65dfa8d6c3a5073e0a4433497651bc21894208852d108a47bc6b28df902ee46b2987c225045e5decbbc800103f25d3c4488825111e45e43d483a5073e36fc02c8d452f0609d414886692eca36f4a8e849d2efa0f8c98782b701c609449328d28af0736fc02c978181963512bbfcc39011629babbecd9500be363abbdcdd100be36eabbcc22f2ea95dde1cf822f07fe08cc3d487a7073216a42d181a30cd6480437a861d08f2190439b83e92eeb17bc91e576d8cd61bfa536c88d108e08bc112823303f25d3c6ea8dc314da37cc95e8233044a07e4117888d2e9e370c4238a6d1be6197c02f8e112eda076440e885b240e153cbba97718cd25dc2bbacdc3074a0e7c1488e0d1186353c03080c9013a5dce69980e31b315dc63d38784aedf18043c2576d846638441128dc30f5209d413c8e0d2ed719a437f57658f521e9c0d183fd0c8e1872314c6290a5e128c2054a6d846608946e1822f0f520e942d785a9073e168c2d681a307fe5d946f28a6d1c2247a430f86410c8a) (ReplayFast.packedGroup 6 0xe8c0d181c31a9636fc6be8d791be618ec30e828f0cc609dc19d8dfb06222b826bcd7b300c626646be80651b7e06f41cf83a31af20cf4105830706622aca0e1c457038535e64cc84470b4616b46169761256e0fc4a8341c3af660e7c03085a900c601944cc81bd074a16b414781c32a02198c3308d778ae65ed41cf83a30676543c6bb8d851af234fc13b84d904062deaa87d50f1a8a351cbdb8d56aa1f543c6dd8dcb1b8e156c185827b1865543ea878dd91c3e5ede101855b024d5ed62d193972aad54061cf83a5051e353c6e182772a020dd4b6655019b02370c1cf83a32a0237520e1c39f074a5ecc0308065051e00640de87a90f4e068c30e81c3228a2ddabd9c03d088e06f404846938e4e1a4abd8cde5089237fabd7c30707c62e52bc1c3990b46064aa8cd51908ba112c6f855199bc211446f14999888e2664bc19518aecf09e45c14999aece10cc2378de508662662bd6c7970f1e373cbcc8deaaf571e3c70e46b78d361c0c35b5519aece343c22384331a2a11a4a8c8d12af0f1e3c68d5519837a4eac32383a507325464314576788c65d9abc1c1bd2db95d9e0de843308ca345422396dc8867068c31d964c837f1c8c6fe41bd886606f476a81be886706fc2198223044e068c6bd86452ecd5dfe027815d27715d9e95280e71b3e1e746c85753853e3662afdc7a1220b1e6c6ed4ed581ce36526bdc7a90f4e0ffc76a41bf837a10cc1118227037e1ea43d381a31a2a343468883ff0ce65d4c30e4cf58f521e94afd86d704ca127467f80312a3906f60de81bf220a343c6bd8433044e345432882231a1a07e43d387a52ece1e7468d8d1f19ea1d8c17a8d890a5a340c3809322aecf10cc11381bf037a34541118d0d2ea71914bc354e58cda1ea426a86ff05163402882c433044e06fc0de8d1504463434bb286712f0535ee2198227037e06f422b8d14837b11640de47938e46384a0dec433044e088c0de8dd50f2619146b1c79f1c1d1e4e2198227044606f46ea8053084e1e9c2d485ad1ac637946bd8e0f0f26476c7084d7b805a10cc11382231baa07e43d487a70f4a33d43b181b705ea14b46b4816900fe1fd48bc973b081a382c24e86de9ac710cc11382231baa5d943c6c6710f3238420dec7a1086606f4bb2867104465d4a0dec45b0ca210cc11181f92f561e346e78ddb1ac606f40db8d7b2efe4c726bdc02d111e45e4a8e849d01be035c695923f1a8d1e360fc92850f19358e3d387a519e91e360ba97ab1bd6116c328805303f2358c3c694e49ac7217442d87f9112601fc06f9105005234b46f38d6311070bd4a9b478d8a9e10cc22d88831af65d9c3d38671065e1e32441c54f0f4e220c9718decaf5710cc11197ab0f3a373abd5c1f925095ea63d392e2aeff1c04bbf57a787fe1ea42d785a90b46068c3ca8dcb23d21914bcbc79b1b9132de3d38cb6aefb11a46894433837e5e5cbbe84330f36346a219d79908655e963cd8deaaf471894233929aaf431e6c6fc579ba63e49d4bcd579f9bf21e3c6fd579b9c0637c49008d4caf2f10cc3d387a52f2e5e6cbcec0e71b3d5db63d4976caf371e6cbbe57998f4e1e94bcb52878fe647949439206af2f0bbc67a577b8e22541280ccdc300a2383493a881d01be34cc42d86590c8e40646f991852ef63602bcacdc30f520e941cf828f1a9e1bfc94697938cd637cabc8c7a9074a0e7c3359201051e1bfabbec433046206fc9528d14aef7370c1d2839f052238344618d4f00d2037c9208d32a54b039c6cc49998c8e037c699901901d237fa3bfc7a70f0a1e1c2a78303186d10ce21981bf047d10ce219977d0b520e7c1d185ad034618ecb26877f0d0a198c3438661066626642b48d89254a323cba7c7771c4d4a963bc8e2693330e8c1cf8333034618ecb2685a90b5a11646fd85692e9d1dfe0d1863b2c9a10ccbbe877f037e1ea43d397650c3a26646f0802d254a111c2308df10d1e4d263958dfca54b07e43d392a50f0a1e1c09e817511a94a966df8dfb254a4c6640e833929b926661cf83a3133200b4227931906664d241d1839f066607e495e977b0d1a5e3e3bc89c6aef736246e657738eee30da9a4c1f9074a0e7c6e5865f26921a3479882911c3e09e493486e513554d2634789c706a2457471382790e3e387a98cc999089e07e43d38399073e1e943c287870a9e04f41818c3702ea239434689f51b9930de98c9206933307e43d38dbd0cbe26646f687850f0e153c1818a6d251e4a04a7249999b7a197c0fc92a5103a216c02987771bde10c46c484550e56378a219d77b2efa06fc0d18d150c76593468884332eca266468744339a16197c02f81f9074a0e7c1d186850cc619841998d1d05223464908830904f2207461b8ddd10b6153c372843293331014b268d111a161ea43d3861d13323474536865f00be07e43d3878526921e1a4cccd0b0f520e7c1d1876f06120cccbc789c713321a34bb9578f9a22111c2248d130d1e5e363958d1eac9b1ea43d383ff2c995e2e3d485af0b52168c6f68de107fe47a2bc4c7a70f4a1d8abc3c79d1a355e163348d18af071e5c68e577daefa373cbb2977b1baa1a14bbfcd891bbd5df60df823f037e3434bbe8dd1089e36ec0fc83a5073e068c31d977f0d0a1a1c33082911bb209e493497818dca312abbfcdbb03f21ea41d287a7073e1874bbf82911bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1224423884b007a22640e5825125763834902826f2f2a43dc6e1484d881a0414bd981c30f521e9c3d2884d1c02190436b8701177a37fc3288c7ba64614b429a8b8d8ec63812426c999081a03f427d8105084e070c0de884d0cee12142988bb0909b103407e84fb020a5ecc21381c3037a2e3442685351762258c2428c7b23e306f43d487a70f4a068ca8886411a66187434186d6971b06f42528bbb0a6a385c5c693611c1d1d36705933501d910360de85a30b5a10349e185430e99254e328870f263921360de8e172a2234e23a6c1bd081a4f0c08297b3084e070c3d2884d1c0a47c43a68d312e9612244a9574b837a4f0c70287a52eb65d2c700575b8c762e163d487a5177a1b5a3a6c1bd27860414702862f2f66070c3d483a50f4e0e7c3d281a32a2238043a6863b272e443cbad896b0c3a199c3308dc10522380c13c8b84aeb71ea43d38e091b121a0c30e875112c5443e3d2895397621d445db474d884e0fdc3d28dff091219443888bb112a62edc5d686810e9a1aac88751f1909a47c4206574b895a56765e08751177547c602381bd2f7204140de93c31c0a1e7c6e94d8780625de25dec7251c1121360de840d27860414bd987a90f4a213425184a5177a18ec63d95110dae35be3928d3c98f718ec0e181bd0f521e9c0d18e1718f6187433386611b8a4e0c70a4c7b8a5e258a5e4c0e919fd2ef625284a3037a4f0c5de8bc9037a4f0ca888dd72eb6382a5e4cd2b1a721e746994bbd837a4f0c082842703861e9453682ed0c82385c5de97c6909b0414bd981bd109a2eea5ded7c509112e3670e84d3177121360de81052f66256c0e18bad084e1ea43d385a90b5a068c242863b0c3a198c2b485771779103608297b3037a359c40084fb081a2eec0de87a517825e648f84801837a128c2528d6b2a223482206c1052f66359c20687a70f4a1d8c0828d67037a0e641d182fb039a00f40218d0301c23482206c1bd0732168c3d283a30b5a1904322959d1ad635bc2a584a317762f043ab8b8c820b266408297a50b5a168c2a18105109a103421381c3037a4a144008bc91762122c01e97d50f3619446b78845108e47948c293a91b0d2f2629785311a365f546b74801abf60416426840d084e070c0de85a90b4616b46f289990a86383c2978bb10916041463d88010ad636042a98bc898f737547078399074635a417d82d3171d2136206974b1bca109c426848b0386168c3d285ad1332150c7078ccd0f3e14bc3c88c7b1baa384417697c8ae97213421387a70b5216b43cd87951332346c711820d23b63722678c21f1a2d21364cc840d0b4616b42a1974b1bca383c082879f1ba9200603181bd02ee5872082c52f0c5e109c0e185a90f4a16b4bea8d69245e213440097d70ad636042a981050ea633c2bebc03d037a4ea2ba5c5ad0b46150c01e81c3037a1944ba5879b1bd65f5c8c28d87275257eabebc1c310aa45e49178d6f2faa1e846ed57d5837a5f12be9c5511b9554be181854f2a5d5f46029802902d201fabe7c29f1b495f3614f8da2af971e9ca70c67129c15f266f28d69267a211c37d91e52f96192c33886691b86383402f92072416153cbe48788af971e9c3c287870a9e0c949038dc2af930c0c37681dcaf8f2edc5d8875717155f1601e97b985da05f4b0a8124a71f043c5c849998c8a2662957c7a50fb129b6023938e9457210c3ec49a794561b9450a440d934e1e4453689a70ede18ec4cc8799255e21548bc81c31bd6376c20693970a6235ba206c02d2e761034be3849d2f715ed651582b312c9269e536863b084e070c0de85a30b5a068c4cc85432f8a5ed44d380ed2a22037c69d49a78f520e943d385a9073e16b433191db0c3a1a4439387211c2e0a444d357c5884e1e9c2d485ad1bda198c8ed97c51b795ed62d685a30c7626642a18a6d084e070c0de87a9074a1e9c2d4839f03465ed433191db0c3a1a443908291134e3724be2c2050efd269e29789630542269abdac6a72f6a16b42d1863b1332150c53681bd1c4614bcbe586612f921c1cbe257cb8d221cac71357c98d06199c5e682051b951d2e3a58846af8f385c3c880ecaf8b070c0de8de91c2a387c016862b255e21548bc91ef245e5f0e70e93c31ad95f066b593c31c2d5ef66f680ed095a34eabdaca6d2f7a06f434b81bd0c764f440e187a9074a1e9c1cf81a30e565ed44ab861d0cce0a446bb8dccaf6b1cacbda86672f7f08146e657bd94da06f431d93d12f77039c6ce578d8dda1b9c6624d7784f22de2536ca6d0c76109c0de87a9074a1e9c2d4839f0b5a00f4241963d27a240c4048806321e60a6490686631aed29b631d81bd2f1a29b468d86910cc6532e3c88d1c94db18ec4ccc1bd0f4e1e949e184fb0ec5070e22389990386532c8db8a6caf731ea43d287270dad5edebdb8455089e378abdbcd130892343abdac1bd270d4f4633093d09dab3b5468857b3837a16bc2d184c92a22131abd8c45908a2344abb0cd1508b237caa87c0df1a65541e22b8d10a997442c0e18999037a4eac53651f7a3ee344c22d8df0838726640de803d038658f49d894cb185a37caa65c1bd03864ec401e963d2f660184032844b29963792a80cd832f61532e1cf83a5051e36f46a48277040e2ac20e1c1c3037a111c04a4d798b46532a0e1c39f2f6601840318065003226643d483a50f4e) (ReplayFast.packedGroup 6 0x6f46e68279270a2de423c8d1e885b04146f884331bfe048c0828df1086637fc1ff87a90b5e16a42d181a30c8a47a4bcc9364881b1ea43d2970082471e6c702410582460414206842d1bfe1aac702821f043a081c6898dd31b824c148fc46ab843e087468983f11ba510b608281232f6618ec5c2863b024610b42068105038606f43d483a50f4e0e7c2d185ad034638043558e030cae1a6c3a5861d0cc6199c7038dc10ee634c4b1f829104f208141018d131ba6140c1f893971a9a38146b3854b09b254323b9c1a10c560fdc6c3884723ca1f943b992068e9706f40088f630246041470086ab1c061a6c32b842d0c5610341fb81c3074a0e642d187a50b5a09bc4268dd3272e56bc6b3854b1c0a14d499e8a25119e1d2a426c1bd0c7600440e68019074a0e7c10d82031a263704281829529a51aae09181050d561c7c7044801a9460232355c7a92425048e20681052f6606f43d487a70346048c355863b0cc2483430e80111ec6073440086f5074a0e642d1871f04de03746ac92192f7e347c89795e690031ea43d287190dad1c263d483a5073e1bd4066866d051d1aae091840d020a109c0de86ab01ba353c90c8dc3040a345424290308d57048c072840d0d560374215821f043a34046a3930507e2355c3c78d548d5710340828427037a486435580431002087c3848d0a9003081c206470980c22132355c2071a5110ae6a782071a89048e0de812308563854a8880e51a6d10ae091842b0d5303a468c442b885a128c353842b02460414bd98731007a1c040e181bd0f521e9c0d1863b2c7a256426a8d530a0701840de85a312c510ae0918427020a10b4bd987a90f4e16a42d681a3085e3854251842b1c1a18ec3898a0b0c3a198c70f87770ad2338a215c42d02460414bd9842f1c2a128c21381c3037a19dc3878cd7197e13542448d53007a10ac30081cb00c20e941cc921704dd10ae33b8105084e070cbd98cbf091210340de85a90b5a08741038dd91b8e4f1498285731b0a387c2ad8ce282470414bd9842d084e048c269842b03862e342178e0b0e121214662442f8f521e94b3b442b820a5ecc21684270246134c20681c3037a1ea43d385a30f4a16b40d187010856544432086df0e6a17ec217947313de27fc24484a5043a34ac53683f10a96200469c8535142510be21681bd2a2217ec206860f085e129410e821f040e34ac67f8d2907e219c469c878f1a7510be21684d3037a544408297b30c8217ec312840d084e070c65e84890a0600f420781cd22f210ba2fdc0e51a65140e32081bd2a2200d40188d2123e229b410e8d2a885f134c32b81c3037a0e7c3d2885510da10bc281804d0bca58748a287dc88570414bd9842d0e62048e2698657038606f43d487a7034618ec355861d241a27fc25184a511461c0435489a503e609d4091842b0a9e1ddcbd480ec8247128c0de8011039a070c3d387a510aa215c8bc889f0dde17ec0918e1727861d8c9ae88008247128c3d28a19038606f499e875110024a6c50981231a2d26961d2839f1b8a0a4413c89a491471c3450b46ab8c76134c3d487a50cce1aac36b8b8d074a0e7c14888a2971b128c3828cd691473714386827918b91aae333863b03861ea41d287a7073e068c380868312b2128c25286a91b8a0a4413c8c428d5306f4a888d6e885b0414bd987a90f4a1aa46f2863b085a379c36b87251bdd10b63548de5020a378c3d4842d0e021c149098de8885b04146f18b8d1bd2134c5c68de90cae041421686a91bca18ec6f197b303861ea43d381a312b21aac25388a31a5a216c04e842f009a031a5c6c42d037a1aa46f2863b03461e9c3d486610c3a00440e692191b7a483420685a3040a343c4b1d12f2c391aae3548de50c760414bd981c3037a1ea43d381a312b21aac32586610cce37a46de869b25411aae3d487a70f4a18749068a19142e1aac6f7871f1bd2195c377827504f2534c6de495999ae32f44ff86830c3910b63548de5020a378c0e18d4909aa10b44ac8856885b01643d3842f085a192c32d854f0f0a37b24acc7a9113e55446f486610dea1c7c6f746a9881a06f410e821f040e373c6878dbd00ca4a74354484d890a0242206c105081a212e6f1877d81d6364a3b8c05909aa4c82354d7ad1bd913ee8f286fb2e9a4a3a206c1052f660fdc0e181bd0f521e9c3d281a3081a00d4426862b0efa18ec27d84a3175a2f044ad8959081e1874423864b0cc2198c3418bbf0e0a1aa470f87710fc913ee3be863b109a103407e81052f66070c0de81a3109613ecbc4484b81fa1ea43d385a30f4a16b42a58e05221e14d4ace8bcf12c61ab430e868317991df6426840d006a03f408297b3038606f42d187a50b5a1df4322854b109619444a98e050a6a2f3c5dd86ad2645254e8f0916712a5212e6ff8e0f094614d45dd477d909a18ac2068035020a5ecc1fb81c3037a1ea43d387a50346212c5c68dff09462f044ad8959081e2efc354861d108e1c1432586fb1c1a1f9490286691b8638443be928e971b212c42681052f6606f45c684a30e1e2efa5c6c651109a103408281c30f4e1e943888c7a90972134315840d006a04140e187a70f4a1c0442586510d024c8c447852d0a6a45e48f08b8c90971c04426862b0d4e103401a81052f66109c0e181bd0f520e943d383991bfe128c5d6895b081e)) (q (ReplayFast.packedGroup 6 0x188439881c90946535c17681cb038e19143cd8d3885db2efc37183a5073e0a549bf8c5504f610aa0e4c62100ce1c1437183ff074a0e641cf85a30392072c14a8d4926fe5d046de41cb813a023401281090325072635383a5073209bc69684a704b630420e3c10503461aac01e81bd039609442d483ff0346168c3d485af23d2188401884a30d6e226c42793150f2a34ea0dfc0310e0a1a9c6f284a31bca1b8c01884e12f66168c2d68731037e191470785430a5e33720dfc1c300621384bd98cbf0dc606f41cf81a31af6556c6e1916304f23152018c105085a06fc01881c91be6071c68a41c9837a18ec2198d1109064f440e2c27f1bed00c60df842d006204140e181bd038a37846f983f50c5618ec0e493972f3235946fc933d108e0bb46fe872b0d210bb632586610cc6199c6fb8dfb1b7e1a6c39d81a10fc907260828dd10392198c3cc8dfa839304146e8863b006206f43d487a70346187410d934912ce1c1c37a8df6838b10cc0df81c51c1a3794016842d006218ac0e181bd074a0e7ca6b8d33039221b46ea8e0d1b86196413c817522b907260df82ed086607147068de52f3207247078dc300a249d44e4881685db10cc03b9497040a07246e141c5837e10cc21687a90cd61e4c37a41bf885a04140e281bf1bc237a4bbb87231bdd06fe0e2842d037e0bb228dc0632a250bb608282ed2ea21ea428d42ed8f520bb428dc1c71a3219ac37a87231a3d0bb6bcc81052f41088614f8d94837f071433b842d020a070c03b82ed1bee146c11097991bf2168c2d6848b0a8614bc0df8cca844304146fb80770cee070c0de8dd10442122c0df8bb48a371c4401842ed838a10b4018862105da5e6428d86ef8f363872186c20d0619146e3d4866b0dfe1bd413a87010392087c0e197a7061b014497d42ed87fe10b43d487a703460bb4325861d0c8a57ea176c67700ee525c018862103860bb48bc888f25bd0bb633b8077292e00c431081c30e221a044498339038600b4949884505da5374bce81bd034619149e187fa85db06f46e78ddb108a4f0c6b0427f807a1b8c0e181bd074a0e7c87995bd1b7e352c14c827f15c9071e0de830c838b10b40de81c5061a10b40e2864d00621c0c31081c30346071c687821f0d02223437d82ed1b7a35ec24fc6452f490bb613c9384839306f42d485ad0ce64b3403992eb064a15b48c341c7885a07140188621038606f4a6b849f038e33fcad78d1b039245e444792e50e961e3cbe58d1c8393070c0de91ef0f1e000468e914d22ee342a0e3c1c30c42535c35381bd043e4b944479179038e56bc073879b1b3d071e0e181bd074a0e6413781c91a724cf469082ed038d127e216803103861884a6b81c50cee06f4a4b92e5111e223444991790df60ce428d849f19fe34ac016977f2a3a348c377827504f24dfc69446ef80621a9c0de81a3270a34a46bd919f0c8a5ef43c88d388a37070c33b949725ca2244412888f22f210b40e2864d00621c0c3718621037a168c3d285ad08165cec99184a91a064f0c2a186a7179e2ec45e686b30e5e142c15b83df0fb9127e0e18677292e4b944479179037a127c422852f1a064f0c68d44a984ea09e49bf8d0a893f06f40e1842d00621c0c972888f22f200b4a8e86e3038a039c06b84a9093e22341fa864d0d36188408283a5073e1bbc28d884d10db589c9bf484d8dc60e941cf829128151fee6bd8d5e8ddf0e941cf8baf0dc61bb48d0829116f1146e3d2850b0a36177c26e884d0fde2f5444085e88a3722744ae86ef178a1f9413a82790bb217a428d937f10fe33f43fd484d8bbe137443487ef116a2204a1085e9271d071608281c31bc20714972888f22f23b540828de1037a2134436884527863592436cdd11bc20e641cf85a30b5a37e42a18d9507d214bc1f18ba4909b04146f081c30b4616b41f88df9267a35942a197d4838b041410e8207043e37446df88cf1a2100c608281c51bc237d44268df310da3444018821d040e37446df88cfa60a0fc4bcf4031837a54446978031109a37cc4678df703864b9444791792a3a127421787291bf9233e0de886d1a22544469787a50e3a10bc0698d4b206214143ec8dfc90db06f4a8880df1a5d21360de95111a5e1c9c42680df1a2121360de94f8838b06f421981c51c16544469980df061a34520e2c3ff0f521e9c0d181c50cd6187437a86410e46386a3b9d1a12f2107160d181c50e9635ec32091a108f233c23a5c1bd040e087c685830d88f25b720e2c74b038a06f43b98e152a220c3469b80df1a311dce0e181bd25ca223c8bc8773109a00b40188d172a6a34d2426c773038606f442681cb0c8a47bc70b484d8732168c0238043032d1dce0e181bd28761034013951e8e9704140d18de70c821aaebd6978a838b0ffc0e187a90b5e16a42d181a3038a5d8c97286411af647a4baf8e1f2f325eaa0e2c88f22f2070c0de81c51c2a544469b8031108a47bcbe141c5911e45e431281c3037a1c2c0e28bb508f21aac320842f19ea1274016840e8d5706f4422879b2f8107161ff87a90b5e1e9c2d485a30346071433791e928e619143cd8e16838b223437d86ab07fe06f41d287a7073216a41cf85ad03464dfc33992cd00e635eca3981c5230e09bc9ca813f0ad91aae0de83a507320e7c14886ab0e5209bc6e2953504f24e1468b46ab8386) (q (ReplayFast.packedGroup 6 0x98423e827f220a375213fc03104c211f4afd8d6284c306f401883990c8e4eac1d281cbaa2e18a20dfc26100625d940df81cb0ce210cc0189765039619c4334866f037e09840e1827e881b1e846eb427f8f4236ec6e893831bb1072e1309755037f06fc13f80310c8e06f42d185ad07e2072a0dfc2610cee09fc0de803127565d9432383fd0f521e9c2d485ad0ae24adc9dd81bf240a19c438a937b0ad210345e6857717a110362d480310c8e09fc2b885ad2eca06fc3388569037a4eac95b82610cee4eec3d483fd0f4e48149bd8715009610342168cef085e08746ec83f114da38742998d6c885f00c4323827f0ae25d940df867104c2103426987951bf510b610e842b09a637446fd8555275235f2215cdf70aa2387a206c2610062191c13f857127765d940df86710f520ff43d392050b5216b42b48715037a4eac95b867726f633a42bb8ce6837f00c49dd864704fe4adc2b882610cee5d940de93ab074a0e7c0df8715052219d49bd840d0f4a2f1c5c186ed22fa1bba206c1bd00624eac95b82610cee4eec0df937b0e2a191c13f8571040e10cc6df8dc707e229b42698dc9085e357a0dfc5a90062191c13f85710b5a5d943348569277609840df81bd27561034216842b278629b4afd440d8b5200c4323827f0ae216b4bb286690ad24eec13081bf037a4eac3d387a50ec61032216c5a90062191c13f85710b5a15a49dd8261037e06f49d587a70f4a14cc3b1842c8867081c10e8dba885735946b58d710856357a216cdf91c2e388c6e4842b8d9e1c542a8820717a110363cd8e170d9e1c545e68cef040e5f4c6df426184fe06fc01881bd27624eac1cf840d0902382c130827f00621034240842d1be65d940e1842a881b09fc21681bf00625d940de93b12756070c1cf83a3236e4adc20684331bea37cc6e886cf0cc2198c3338df71bf60ccc6df870d06123242219c43302360252219c3990b520e8c2d682fb0856198c34b85690d9e1d343cc8dd688573754215878d1b8510ae10192bd270638443348e0c881b00c495b91b704fe06f432385ad07e229b494f427f81d209fa176c0e11a6509fe0df81bd1a2e54440728cfe839317943ec41c58fe65cb494341bf89c200c4bb28647037a068c35380e9038a06fc68a870f04fe0724688427f9a2a0e941cf8d7b0cd6342c3988d190522081cbb341c98062070cbb280e9038a06fc68a870f0c42192c21381c91a160bb410386690d02347427d888c8393071407481bf1a2a1c3c0de803127561a9c1d2839904de1384bb2864707fa1ea43d392050ce21cc468c8d1d09a62f1ca4b95af2f0d06fe0e281bd00624eac35383a5073209bcbb281c3085a06fc33695fd0e121c040e48d4b1be636fc3109740839306fc0de803127561a9c1d2839904de57f438487012eca19a433681c50c96070c0e484d51a8a355c6a7842b00be1884340888d23ca4a220e4c0312eca06fc334866d037a4eac35383a5073209bc0e2804b2bfa03ac13f93a9039109fe1cf83a5051e0e8c19d827f01ba351469f83111aad09fe61882a1173106fe0de803127561a9c1d2839904de0714270839f037e1cc413f95fd052a103462e82a1178d09fe216827f1bed10b60de803108ea5b7213fc1c509c21a9c39881bf037a00c49d583a5073209bc32385a30b5a09fc23a8df3085a2f1c10e8dd107e229b46fc8d650a8e10be2998ce6885b00c413f847509ae57f46a5427f837a5b7413f41c5837a00c407497650c96070c21986610cce1c4c176848120622cac0e2840d89aa134c6a942ed9a223464685869b09a609e4953920a839729b42a341c99b22368c3cb8d98837f1c3c3828e0c820b01a490b4031820a03a4018410580621384bd98105038606f43d487a7034606fc31d84331bc2344401e963d0392072c6fa84a305da37dc4ac850308590bb63d487a70cc21874505871f1bf9072e082843300621384bd9842f0e4a37f20e4c105037e10cc01884e12f661c04389842f1be906fe08281bf1a2200c40828de11be610346fa84a3007a1384bd981c3037a0e642d181a3039234bc1768dbf040e47ec4ad8d4b00c2072a216c4d71a950bb608281bd006237846f9840d1bea128c27097b307320e7c2168dd1043a0bb46ca442d820a233a0e4c70f0c4a535c06981c91bee48646a5440d820a378401884e12f66070c0de9511085e34bc380931522f2223c0698d4b039248646fb92e5043a233c6e841c99b7e5d7421641bf837e10340e4442d840e4c92206c3ff00621384bd987a7034626643cd87951c2e388c217840d0cde51ca0e4c1bf006206f470595110bf506fe1ff803109c25ecc3d487a70b4616b40d181bf0392379470684a30cd618743228e0f0a8614bc27085a90b4636642f785e719b507260e48de903461e9c3d483ff0cd6127c30e41c9839200c4251879b034635ec322803109c25ecc2d485a30bde367c2f38b3c85db0fa41f18ba2839300c4251870f0d4e0ffc27097b3038606f43d487a703460724335861d0c8a5e5c10386530cd61c3c31087a90d02223c8bc91e100025da497d41c99b8e1cc41038bbe838f09d4bb641bf806206fc68784a31a2a1c1437186a709c25ecc0de83a5073e12a43988c55177e0bb4148949700da4a74bcc97871a3906fe01887050dc61a9c1ff84e12f66070c0de83990b46068c01e8067037e) (ReplayFast.packedGroup 6 0x964b97453d97aa11445cc853d174a0ff41ff84470e9a2efcb9283e312b914f65ea845717322eec1fe895b1bca269429e8c551759256e223895b177531561f18fe697ab0ff45cc83ff1776378462a89a517aa419c29ec74d088e0064008808f02f605f42bd85890b0a14f25eac3fd17320ffc5ea4c5587fa2e641ff84470e9a2e945df906717ab0f8c7f14bbf8c1e181c5df4b998896118c22e874d088e0ffc00c801101222f545cc90b5046a41c25ccc011088e00643a6808f08c6112c5dd83ff17322eb46f9817b02fa26947c2857b0a62162429e4b9980220064223874d01220ffc11a872b1ba22e625eac44b08c611741f183ff12ba3fd25dfc2350d2928963a6823514492eee512874d177608d45dec3fd177d2eee5dd83e317792efe5df844b08ae42ba5dfc3ff07fa428423190c2977b0ffc7ff83fd08963fc25ddc3ff07fa5c9a513c3fd08064d4a29ec3ff07fa287429e8a26976318b4ba14bad87fa2eb4225845720d52eb61ff83fd20e6118c8334ba587fe0ff45d2909908d2425a5d2c45708a2428a48bc5c5122d256e307860712b52e8e12c9524938b09744e24b99934a14525c6c3ff07fa480c73e4a2580220064795874c938b12b44c04999888e183c30386949147008c00883fd08062714092474d87fa0ffc4518963088e183c303868f07fa0ffc451874d12c61cacb98496388b211bc232909891471d3445189630e560ffc1fe8999142b112c22b8ea2942710a44eb49c58b9a150a4d3ca250eaa2712451c6070c1e111c1ff89a70896228a4d3c6070c1e111c1fe83ff1d3e115c3478ea293333a7c4bcc4631d61258e1ff83fd2e61228e231868f1d6120063d587d88063171c4cc80311002185430785ef0dea1784426897912c6407c26988a292f3185430786f507fe3fe445184d70eb63c6a4b1c9630aa228524b1c4d509a61d6c79148018c2a183c1ff8ff30bde1bd42f09005109a40242a889a68eb70064ad24031933217d45c2899900621d6c30383ff00220ff424384850d1a20040e649538b86530a400c019002220023adc7d712c60ffc1fe875b170a1214392871f200a3fac80a8fbb094609649a582b113a6442c4bc475b92c60ffc1fe875b1fe63f8c7d989532b0a246a4a9c6330e021c947fb8259094648ac34d91748eb710041fe840312a61d6c26985c70b6217844268a150eee3fba4a9c96312a639f448d86330fae0ffc00c83fd090a1a34392900329ae3b8c50984d9242e3c72509c9d712bf0ac44af495388020ff426989ef12a61a9c25196ed13fd254e1ff840107fa100c2e385b10bc212144268a150e4a1ddc07640319332258c3d5860707fe18641fe85a90062364c6d28d951b1a365c4a98d9d09a61d9c50987630ea2367a4a9c0370e3e1c6c6cc841d12a6366a4ccc999170b258c48d4a1b8c2a183c5c249998c2a183c282850b1332282c4ff8a1b170b1bd43728d9c93331eac28286150c0e142c36b899907fa1acc356898f142e0f1450d83a5006209aa50dc50b0c2a183c37a83ff0032007c4d28fff204213640638f289333406c6cd89a492c7258c4cc83ff1b2a1134224895d1b3126664cc8963134a0ffc22e895d0951269620084030bd617b42d8499992c60ffc2258ffe92c71d6c1ff83fd08a23f8a4aec4470c1e181c1ff895d1fe6256c7ff495d8896111c307860707fa3fc47f2895b8e561a3a4acc3ff07fa25647f184531fcd2566224845f1fe923d622388cf8c1e181c347489d87fe0ff484b8463216a4324223860726711d363a683ff07fa220474f84511d41220622e844b1d5d1d36232874c90db162c47a475b90da1d6c1fe85eb0bda364c89d486d87fa3f92426c60f0c321e12405c579143513be27789ff09ee285a277c4e509de282a3fdc58b11d91e5e27889268f2713e4490478d87fa100c82b475b87fa3fc23a6c3ff07fa11ac22c90968e97141cac24535a41a03220b2c5350825040e0b281028e5f18b4405431d863a4bfa387c6010c161b6a382c30904f2075a377c0650ac51aae02786aa8d8f1bec8f2934703b51ade31386808d5700ac0ae821500fd18a634a95f1115517ee3168897236a1ad40d887ab059a1d922f3d6e112a114f628f875b286505260bd81488a6f0eec9fd4533894a124a286c62b1b0d140e2818f8b0aaa3ff2281c5530aa23e4a27dc4fb1eee14bc7bc44fb8a6614c47f644d18a8a51442a341c38c5a070a254c4a92002115c7f944a988d211447fa449f812e0fa41de87d8883b084c6cc427f8c4e084c9804261897a18f420e853d0a6e1ca43db92430bd61432106c69d243e1b5a0e5c037082107162e294ce8387096410791e2837f1b1c0dec1bf038600c4bb281bd2762072c6e982ef1c0a1e6c3c881c483971e643d081c59c0e198c6ff41c3837a00c432393ab074a0e640e5803104c206f49d882ef27865d940e1847f08fa11c40e2803108fa11fc10681bd27620984177976503861e9413f87990f421f643918e111a2a525c3389018841b06f40e18031276209849e182ef093e46dc285847108fa11fcbb28399073e1e940e289f504fd07166b08dd51a1a3744baa86711b76134410681c4893f16a42d1842f908617c2216cddf04ff1e847094261837a00c4130864714da168c2d685472e924adc23f847d277612fc283827f0f4a1e6c3ec8e2484ff543c68a42618062)))) (q (q (ReplayFast.packedGroup 6 0x113476348f591ea28c44c986b11421336e8858512999706f41354c9187fe0ff485590bd089a434a0fac95b03ea454263dc3872441240643f88b5120131760de83a5073209aa4bac3ff07fa25d24d9c19d122925d624389578c1e181c1ff83fd12ae12124acc95907fe0ff47f28ff3089a4002277c40107fa138426384ee929f26cc4a781ad12e923ee28088fa98ab066c46a492187fa24847f84bd58a025c625dfc40107fa1c8438c96ec89cb13942f44bbd8b1616044764bbb8d9651da5d6c5b90b6e28425d2c5d7124d276e4ed8bf69733181c30c8b8d8eca500c3b14b85837a4eca3e1c5d3079251dc3e18a24944f0f1ca114a258d9a5532478c40107fa1b3c4784a1d86ae1d4c1d78bf1287e22fc1c595629437139c74c4a178fa6284e366949093e31b34aa949e38fb20fba4d5c3cf1355276e008801f0d7e1f4c70c80bc93b3527c3b249d78792065a4dec36726e5152e2e6854a93570eacb2d9644934b1f843af41d3869e074c824495daa824f02405c7511015254e1d795d292870afc1b383d7066124861ff8fff12ba11348094149829244ea405c75313791fee3c2974e82930ff46f784030062150c2978a1d0ff600c450e83ff08060524405491b8802100c71285b091f713c450b48f18ba202ec267484d89f217a23bdc3d72cb905262b5813d2e0500c6018878d0a1617d40a487d70d1a245415888fa806324f401887a5109a246c28289a50b8a004400f88f117ee02f41e393e30ef6248446a912f23265ae2490c19912291dee01893e30b8a17c42f0884d0f4a181c01180190c320fbc5d283d72b1205343b4954f0ef523c6018884d1236141430a860f0dea2fdc3d289a50b8a052400884010806007c05e85b128ee4f8c2f08263266a0ad4152890707fe008c00c9627286a0f6c4ed814d0a05227630786070d21213630a860f00621bd42e287a50292181c1ff801908020ff4201801f0bea1f543478691090e07e411a822d0b62178442680c7052623c4493853d07fe227427986e52172437495e905a91e3278c15189aa913b13cc3729082806324f430a860f0dea052429e88f1006227ec50c84830dca227449080e71436250a490cd191349227681080e71d9d00c630a860712421b5c47881490a7a00c444e89ef13fe120c3568953134a039c76549538d5a039c68b489d803e14f40a486150c1e1bd447889210c0e1b5c01885c700320a7c06384830dca275c2f5889d12a644ea4ebcecf01aa3da24a9c1bd074a1b9470a826b11e92486478860f0292181c282868e91e3254c4908a190dca185430786f50c0e1b5c50884e711e24352490c6150c1e1bd4303875b12a61b5c49383ff0dca275c356892093af435486284d51ec1254e30a860712a6442c36c495781161a4248dc8cf02911d362f08568829314f448d874d0292185430383ff07fa121428289570dae24f415a89d313ce1ab44eb86150c1e1bd437290f11c2a26924abc74d127a05244ec86e512ad276615a89d692af1d3430a83fd07fe121430786f50f4a006400f8943134a031c06d8f6892872694810478d8a7a246a3a6c78d0fa21d341ff83fd0a1612123a6c53d0e991e362fa850b0a7a0a7c5c2414982921e3404b48f591ea282c359898e91eb1ab4357898091e31ab44a1478d8faa05243c6889d07d20e7c4d2489d873226923c6c53d07fe0ff4242874c829314f41ff83fd029212142fa87d50e9b27ec14f803082930ffc011801900220ff43a6848b0a161e34046836d0ef605242f097028ef7006400f889d018e1e24498890f0ef623c409488d491e33e4c06d8f108f1b0de40bd817d144e227447d878d0aee5ed244ec3ff0806208e2f0856a8f1b0acc510474d8a7a183c303801900221d341bc837506de255c0e692ab053e3eda3a6c53d0c1e006430c88e50e9a208c4ab80790f1a4f7c95589c70f0e1de47468ec48f1b208c29e88e50c0e18641c0858707ae27c4a4787650f19208e3078607003218641b9836d27b2171c1dd819311461d94a0b948f2a6e0f648ce823a8e9b0064008808e8a7b1d3429e84470c1e181c4118a251731208e411844b07fa115c44e874d1bca26945de474d8e9a16242c688f08e9b162429e85852a9e287229ec53d11ea208c29e8a130a7a208c5c6874d088e0ffc00c8011080615ac0478177144e16144ec4b8d8bc2284e50989da93bf1c04347499989821b6a411c74d1332111c303860f0d2a08b411981f9113a1a3c39087270e561c044ef853d07fe0ff481a90b32196413c12c8ba304f2208a4efc89d1332111c307860707fe0ff4347872b2141266629e889d07fa0ffc4cc8de1171a16244ef89a521412e364cc83ff07fa004422380190e9a023c048909906f22e325d2c9a5012d2e363d08bac93330ffc231875b1e9a036c7fa495b87b247d247ac58913bd22761ff889d174a112c231845d216922763a6844707fe006400883fd11ea112c22e899903f208cc11a8b8d2e4a18cc01b808f113a439c9c481b51f0642ec16681172d712276223874d0a7a23d4225845d133208cc5c683ff07fa08b482881f90c1e181c40688250d1e432444e87010e4a42e485b827904b20ada47ac3ff07fa23d44ad4b99a4ee1a3a4add09701d63f8a47ac3ff07fa4324223860f0c0e1a541fe845111ea1c94852871f214e1c043a6853d03f208cc1168b8d209a) (q (ReplayFast.packedGroup 6 0x1e5c73e84d7129d14f61ff83fd0d1a022c24444d78c1e18643c386070ed6202c9124401806224dc2008792890b00c462a893688030c3c20083fd090a1744264448589de0abc49e83ff00320ff424284870d1a579a26ac4d509ae401429ac4d91e3913562a584d709a6135479144ef89de14f44fc82af12f913be29e8031126e0c3c35f840107fa25f44fd85b9076a5bb435387b31166445401889370bb24fc44e394870b162392187c031126e1d2c4f3874b0c1e181c277869507fa1cb429a90a507fe42dc277874b0c1e1864187823506da3aec3c3844f2f1e03b2187c3fd0e5a14d485283ff216e13bc3a5830f045a185675d844f053e400a187c72d0a6a42041fe90a5061e39f431981f90a9643541ff90b720b2017c30a827924ea205c8da82551df249947aa829329f5185611b830f8a961cb429a90d507fe42dc1fe90a509de1d2c3038011039e08c4113830f076e416475d8279089e483c4cf45358c2a181c29a86da89df1854303875b09de1b6a3adc72d0e96152c1ff83fd216e435485290cd089a13bca7b472d919e21b438888cf0e96152c35388f50e5a2364436860700220ff400f8a0b131e1d6c12d8e7d039e58845108407017a3bca396c7d30e5923d646784ef11e9233e353874b0a96233c39987d30a7a28624abc36d23a5233e3a588ce90db1d2c277854b219e0ff443690a291b325f44f586b113f121b647a86a70c0e00443838a0b13f2263c2038259144239f4b1081ce8eb70964388898e8e970ff4ac1875b0e9600c449b83fd07fe121c1878e7d0c2a181c36d854b0022007c4ab80bd10da3bec12b87938b1623623adc75b0022007c05e96d88eb7004400f80bd00620eec49b874b07fe0064277868d061e023473e93752b1e51ac2ce97030af225923a5c0310f2624da29ac9db0dbd13be2a586150c0e1cd439887d30dbd052630a860707fe006400f87a509de1b7c0a48df5018e274a0a4c031126e05244df84ef8a9600c449b814909de14f41cf83990b460ff420084c70e961e944f789fb0b721a9c4be83b50f6622cc88a940f133e0e9414a84f10a691d2e3a5872507dd13be2d187a50c2a181c36c94c309dd05260a4803107320e7c3d289e282931d6c1d2839f0a960a540a484e10a7a1e944ff8729139e274c5cc874b130a25bc4d1829d135d25be4c0896f09222efe1ea86ed018250224d1c6b3053a268a5ccc97d053a267a4ffc3ff0a9614f44ff89ef1ab237f426c8e2093ff152c0a487a50c2a181c3a586df139e35647108e1b09b226124b3c1bd1b5614bc6da41498f4a185430389ff0db22e6424180310fb21e940de83990b520e7c2d1854b0c0e186468f8db91c42052470d83eb04221d94383837312cd2e6629e81bd12fa233c39587271b72096470d4a1993d625f435989fa93ff0e641cf872b07dd274e2a58e15120e35424e7c3ff1bea0ffc0de8dad1a96152c6fb83a5073e0a5412c827b12dd14d61ff8df10a96380c32b83fd1bc606f473e87a50c2a181c2d18401098e1b64380849d0732183c30c801f0a6a4fec3928dff2a02269a4e2c0310f2e24da4dfc011003e02f40de87a507fa26142788e7d1bc6271469849b3837a096473e4985943227fc359898489df18543d286070dbe168c27788f51c0125661d28cca92430f5ca47491b86de49da26bc54b07fe3fcc78d84d71ff1241e26c892692035c2473e48e9a2aa51d22a5c54b11c700c449b41498292246a46ec21103f6084c74447bfa052081473b454b8f7e24842a588dd0b6e2eb447489d291bb1efc2a586e3177e238a2a5c8dd0a96045ca4f8b9891bb1efc5df89210dc6280c4d988dc8f7f1efc798917f139d1efe79889cf07b2241c5df85d90f7e248400c801f12b21c7c06389010776261c122914f2bb5256629b89ce920f2efc2ec87bf12423cc438086e307fe0ff462a900b1fca3fcc6cb89db07761c7c5d6890112b240048e7862507960f541e983e9120e5d144878245063a3f22471c8e311b924065d683ff07fa240424289be83eb0ee40fa48e99e62276c5df89210dc6162c47485b711c65c124dfc5e90a7a0a7a4c3c36f22a125964b289bf035a261a5dfc9210f25279e27c84fd13d523b61cd91448f7f1efc4d987bf12423cc4391871d11da138437188ddae0a24523dfc7bf076e23724dec3b713791efe371892109c2279c79887230f7e1c7447691cf079646024f3c9150dc63cc449084e10e461c743df970511db51dc5d647bf8f7e238c1dd88dd9e621c8c30a860f27f61bfa3dfcf310e3a1c8439188dd11da1efca4885cb2d7126de918965c91db181c30c8765012e0dbc476954f101523b630786190f0e43b43ca90fc91bb3cc438e87210e46248437186070c3251dc5d68765033a26dc4f385d917e21d4c45990ed222a1e543e3454b87fa100c08b854a914723741d983fd118a22d4a1087b111da1d24451854894630f4c8e749cf8c2a183c37f49218f2e127479887010c2a183c1ff840107fa2efc2e889212dda132438d90ab217a434c64886510c4a269c73e951103f2471c0168ec1044a1bfc82e82752e89248679887970c2a183c39185070dfe248429b89b292433cc4391860f0c2a1bfc29b8f310e461c74a3b86e3146216e48e783cf1242273a4c9cead13263ada518c92113f5284612c934a934f189401b8213238d202e40589a69327) (ReplayFast.packedGroup 6 0x8642d485ad0ad2389c3a5842d065e384c10c8dfd038e1e4c6c58e27073e0e8c22c81d71a3e373419d823506222e723c9c42d065e384c10c8dfd038e472c6e68779251e205c8da84590f2e347a3a5c32f1c26153cba7855b8f4e198c3c2442d885a153c2ad8dcd2f525d3a2adc32f1c2610b42ad8e210cc2153c3d387fa8ab7156c37181d1074a0e7c1488d768ab7004437181d1065e384c10c8dfd0f520e943d3839f052209e4934899d0dca5784625442d865e384c10c8dfd038e10b42ad8e210cae1d5c42e881f0e964d346e6478d8dda2eba3a5c5a90b5a1d2a3abd2070862373402e91cb1b15156e008842d065e384c10c8dfd038e06f46dc87a90f4e16a43d285ad0cc2156c4aa8bb724c61874712861f0c7237bc3828855240e37343a5d1cb2f9615ca382c03722f246d40e587570369156e33087a9045608d46e68d1f0cbe017c903885d103e076413a80e90dee1c84704442d865e384c10c8dfd038e2ecc11582351b9a347c32f805f240e217440f81d924ea388407482a51c121c84667432f8ab6071cbe58dcd043237f41978e2108ae06f46dc862729d50cbe10c8dfd0f4e16a42d6832f1b9a476c2ad432f8ab606f46dc820108ae1d2a10cc2191c4e16a41cf83a30b5a0cbc6f7842d1b1615b42aa84431b9a0cec1888c8f08c61194709818d1a3d10b610c8e270f2a4e34709432f84320cbc332842c8ab71e54713442d885a389a197c2191c4e0cbc216c7951c250cbe3d487a70c7248348d44219af9e0864709866f26121ea43d38067241a347c31c84651bdd086633782190882347a10cd2d91b16071c0de8db900560864027815f08de01fc3f986fb2f9632dc6e683032cbd071e0e38ddf085a111438241c7885a156c0d2832f1bfa35ec6ef81bd1b72071c68f8215005618dc31c8e251bde4e24408884f25250cbe008855b034a071c6ef81bd1b721ea41d287a707320e8c1978e130cce187431b86390c6a5bec71288851c3609ac168825917d10cbe213855b0f4e16a41cf83a30b5a0cbc8ed8334865f156c19793508ab70c0c6ef81bd1b72071c68f8215073e0e8c6e6833306624b646fe928f103a0ce4a6d41c79bbe06f46dc83a50b520e7c1d185ad041e071c030806500ce018c6ac828f1b9a37f46c5833104ee0c1c3c98e270ae6156c61941c7838e37341f5d1a11bfa5f3c0ebc011034a1ea43d384570896384c6f786670c7218720e3c1bd1b72377c10781c71b16075c6fe93672a52205c8da879683af0e7c1d181d1066232dc6c581d1037a36e46ef820f0b5216b4713856d0aaa47f411c8126838f377c0e392d90e09071e6ef81c7102e46d40e881bd1b72083c1cc839f07d60e946fe878d03ae388414882790f2e30e41f18da48f2f06f46dc845108ae112c7048e131bde4ebca6f8d3d0366386a3c9c1bd0f4e2dd4add955c8f1b377c382c7991c4d075e0de8db9041e19a43bf866908a2115c2258e091c264f246f741c7837a36e410787a9038e37f402f93d724ea484413a8e212ed6389a0e3c1bd1b72083c96c8e270cba0c2438281d7038e38823adc03b00c605dc047474b8cd21dfa30cc1bd1b7218641078dde8c3307e40de8db9042207ec68f86ef1b9917ee3d286e11b3e152e6669425190114f61c9819289ab13c488344bb8a3e150a201c1970a8a151c0228643097610821ffc01104de09ac04e91a482c709642fd415182a23e2473081531ee905460b18e4902a2394a1fed57d2cfa1f12018c0311cd208147e54031843e081c72f401f857e006608a945c80231e341fe874b006214f42a58019003e031c26a895f002100c61fe8031126e00445d2854b0e960ffc27085070f2e17a443e91152e1e1dbc3c98011006224dc3ad970e87fb186401889370b6a1d2c1fe8403295224b23cbc031126e1d2c1fe84032952280a3c9c56f027a1de44874619806224dc0088ba50a961e4c27085e910fa445430c479392ea1d2a3adc7771261152e0188937033a004226ac54b09a91d2e471858b11a914d680285351fe5004600889148e5b0eac1aa83e48c330f3c493911f1279183e37290e88c0f08543fb402384223462008c75b006224dc62a854b0046007c00c80c7006224dc00888fb07fe442c2898f1d200a241c7f9448587aa5cfa187c3d922c507ce87c827920c9004601889370e9600420a4c5d9109900464ed8031126e27142ec8485003200440a4802307720f5c1f4836d011a4f7c30381cd2cba152c307801f11e22eb42f4887f116a0c3c063923503e624043958fb6861f25ac5f8894a8293276c01889370292162c47b414993b600c449b802311e22eb40a4819b11be518c451940317790526018893713b6008c4788bad0bb227142f4887d222a00c43cb8936804700c449b872d004617341dd801f2b1d008e2e686070c32500c01189db0eca2f4a011c0190eb60044011808d061e2274a7187928047173418781492276202c283802290170c3c2e694030c0e18641fe84030a861d944ed879280471d6c018802307ae0db424f40238c1e18643c383ff004600640a1856f0bc51e5ea31890e8f2700c428a476ba4ce083c10981fb208d1d6e01889370e97553c396c581125913be8128fbd0e52096480b44d7818e0a4a200c17b0add0c3e20084ef12ea13bc200853d006224dc18786bf0c0e00441fe84030ba252a489781cf290e))) (q (ReplayFast.packedGroup 6 0x269c447849d22f246d436f81cb036a18f42968ccd1c090cbe0de8e7d0426378c01b825110f246d4447975725c90a666f181bd1cfa1ea43d2871b0532344c233840b04a21b74b459603093a09d4702938b108e1bec9c2832e8817119c38d81bd1cfa00dc3d487a5269621e424e8809041a1b5c37d82750c7a4e141f5ce05065f1e3c197429985321ea41cf87a5019a0fac30494cd18fe1b5c9008251093a360c9a54299837a0e942d783990b461e9420541978246071c0de83a50b5e0e642d187a50e2a1df422f819705321c6c4fb83eb08171324a7843eb87d61c240088039074616b404e9251011d0fae030870885330a640758d9c85330a6422f829b837a0a7c6c642998c9a117c31287150f521e9410989a70d6e1274447888d236a549412886df0c7a0a7c6cf8037236a06d48bc81cb033e0fd43d287050e9e331c37487e4832f071c01181230efa117c38a87a9032e03a414c91eb1a310a660de8d09042600dc31287a90f4a193497289a7111e12748bc91b5039654940da82510dbe18f43aa8d1a832f06f411d819701d2342a0cbc45f0e2a0e941cf8207176a1c6c1488b7904f21aa2091c84b0b4616bc2638023037a065c14c864905360fac091801107d61c440de87a90f4e128c22f8cbf03ae27a43988db50c3a19a43c78db687d700440de83a5073209ac3d487a71b5e37fc12c84a30e262ffc608897f08921cc4bc9861c853700442d185af098e06f41d2839904d61ea43d3864b0c3a0a6c6d78dff04b2128c4bf429b834a194cbab8dc1094627a214cc023032e168c2d784c7037a0e941cc826b05360a6432786532eae0cbc2518bff04b236dcbe58da6865f381cbe58dc0853706f41d2839904d6008c6d78dff04b2128c56842998b4616bc26381bd074a0e6413597570e2218ac0de81d71cfa128c5ff82a7037a1e9434091c7111e00d48bc8d5d08160bc429686e083af1c44315803704b24f1a0cbc1bd0f4a38046d88e0b0e2a00dc319821308be065c0eb931d111e45e48da81cb036a14b4a9341d78c9e194c07697cb1b89065e0088e0b037a1ea43d386491c2e065c32586530c3a06946e24197837a36c43198037263a223c8bc91b503961d540da40238022071c0de87a9074a16bc3d383990b46008c0d286670456187434b94f524c618e438f872b04d6131c0eb8197053e364c6cd81bd1b1a09645b38bff0422128c2568d1324ca34c20cbc06b0b4616bc2638299032e5edc8d08de0853300442d185af098e1e9c3d481a50c3a187cbe582991c023814703873b1c0606f473e819f07ea1a6c32a87e5112a20244538ba31a6208449328d1285331124230806b032e468468841978732168c2b19265032d086612d8d2683af004401186670456071c34b83a50e3e0e7c14a94d300ca1cac8d087a70f52069430e863924c65f2ca8c8ab703ae0844a658d1a83af54642d685a30a8606f42d785a9264e39f44b38f2d1981008e0e381bd0f520e941cc839f0b461e942d681d70cca0864011872b2702495c3ed86970d1e448c2a1829906e608d431a826b065e0fac23281bd1b7a36ac6f4829b1bcd0fae14f85fa865f06f46858d091a32345c14dc2790e0e09645f242198cca480438f91de8047199419794f524c611cc45883a5073e0a440de839904d60a6c011821908ca1174689421987d610ac12c82191aee3712215c5ad0b46150c0de8da712ce09e462243eb8b5a168c2a18b67180608644b34023837a0e941cc826b1b66008c68c8e030ab611ac5b3432f837a1ea41d283990b520e7c2d187a5046a0fac148826b085634647018e150ab611ac389897b065e301a215c42d037a39f46e08e0104b209e4383842a885b06f438680e91a16342468b827904b210ae5f2896d065f1a24b26429b9bc603a4687421983f6084468541d7838e1ea419781c703ae086414d82350f4a168c2d48399074a1ea40de83eb08560e7c14885ad0ad20cf421687db0c321d5c9ed837306f21d2a215c1bd074a0e6413585ad0b5215a468c842b0ab6116460247578eae1bb43728c668eaf31643738ce88e9710a43a582792fa51d2e53a8c312452309a30cd78d2f02310a216c0110b5a16a42b487a90f4e1cac34286892f6218744f989ed133a1bb4215429b8b5a16a42b481bd074a0e641cf86970e3e1c94395829104d60a6c6e08dcb1b8e1144269855119850a6e216829b0ab609e45bc8b7b08522dfa2adc1bd1b66096470a429b837a07ec14d8e7d1b6e15442288c46885b06f421681fb1b6636dc2a8827917c110b65b58b6708522db210cc1d7037a0e941cc839f1b5a36fc6fd865d043206f46d687a9074a0e642d485a30f4a07e411a8d11005601441f58df50c5a09648f188090df6076493a82751bee1c7c94b43eb8c6a1c943ec86d90dae09a426085ee865f1c7c90942198d2e1c7c39281fb052237dc1358df504f209645b041d78b5216b43a541c7837a36e410c8dfd065e384c21686191ae6071c6f78633089648bc42391e507d6373402f92072512153c2ad8e26838f004410c8dfd065e384c21681f9038e18e49a08e270cb618646b981bd1b721ea43d385a90b5a15a42a881d70eae27cc42c861d100e199c6e681ff00be347c01f8fab1b160c447da41d7885a08646fe81bd1b72075c0fd8dcc885b0cbc7098219038e16a42d6842d0e971114193855a885b) (q (ReplayFast.packedGroup 6 0xa441358b768bf70e7c00081bd004619dc11c8433074617ec9658331053e2e5c6ba8d8f060e36422fdc001037a0e641d182f71716131e26382208ac74fa42b5455b8b5216b465b9770899b00046c481c6898f1e9c2d187a50b5a1d9437086430a89102e370924d0a890b4e68e81bd1a1234341cf83a31a160ccc0fe94d880470b4c011432fa61e373a169c1c700020b4a16ac7a90f4a18d436b42d3873e0e641f4829b8b52168c3d287db247a1cac2f74221837a08846d48db505a63572110d1f305a20b546b041978c6a024e39286d8804700040e397830126065c0de8023047236bc6ea8399073e1e946cc83e905360a7c197822104a2096470582891bca11742ad8dfe844336641f184c7081608846f244c78b4644bc5f3432f81c634ca14dc03b00ca023a049c1bd1baa008c11c80931bca5d4c110c44b234237ca011c2211bca008cba94221837a36bc6ea820f07320e8c04995b90441024e0de8daf05a20b3c7078ca11ad1008e011844b1be5008e0cb81bd1b5e37541078399073e0e8c0498023059e35a49658d81234236641f48dc306625eba049c067037a36bc6ea820f07320e7c1d182f700764b2c0498d81228a46846cc8dc32be65eba011c1bd1b5e375410787a7073e0e8c8d080231b8637541cf83a31c220ccca6c4221837a36bc2058b6304b2095c14d4197832e06f46d782411baa083c1cc839f2ec236641f483e31741065e1cf83a3044246840cb8332844306f412092cd032e38443cc8dd4832f1e9c1cf83a300474b6433783310f0d000601180010442065c6f992a51a2a06f46d785a90b5a131c03084cd029e05ec0be8d810ad636646b4829f01de112c6f2832f275a370c215837111421e2470844cd80c206f46d780952baa023c0fc82291a66002c01f8dc304ae379432f805f21b1065e1108023254a34540cb84c79a9e036c6cc41978b5216b4180866f265a15b40bd819709990a6e69982891c1508860008023038e06f43d2829b044201dc11d846f098e1c8c3ec88430a21131e25383a5073e0a445bc84c70f1a371a263c2792f75088611081c70046000414d87730ac60e941cf8291094e06f41cc8d0b04763464385827917061ca413584c716c1158e2d485ad27d2158c0bd97588ac7019c1cc85a30245133603392f68443071c000879504420a6c26684570f4e16a42d68dfb0ac6455c19392fc8ac7158c6df83a5073e0a446fb8279158d158e0de8dad0f4a096412b8df51a5e156e3949612899b102c6164221853600042668221235a1de414d84a72ee5133625381bd099a342c6848d1d1a22189c3bf94eb2f09133625381bd2f9a46b426686270c4a18846d594df1b611336110877f29d619a414f8d9c894f06f410982071b4d0a6e000829b2342129ca83829f1a0d129e07397cb094d11ce0de8213043e342214dd7cb065e11cc14d8c2d053e129e3ca8da288e708a41f5c17b01290cbe11480652759048eaea819481c311bcbbe4001824600041448d788003048c000803f2e8e0cbc011812301c2102c1d2839f07d609d4148828f24022b3c21682591c1637d46e286270e2a5d121f5c02302460384239832f0816129c1f5855a894f0a7c2d785a32482133410c8bff1b36365c2538d248ab7354412c8ace88e70cbc011800101c20194030829f1a820fae06e83ea8857084c0fd8dc287d737fc7008dc10c4e1c44ba0432f8046048c000840b074a0e7c197806500ce01841f5828f085609dc56380dd085910ae2158d4e865f071c091832f000110ae6a684531a950fae6e18dbf08a63702197c03f065e023c2d485a306f25dd2197c03f01210bb62348dc0853716a42d693050ada110a070c1bd1cfa36bc234829a8003048c2058023038e06f41f5847301c2000473e903d1b5e36c46848dad08da301c310821f26022d9c398888d047647943b8842b1a8500060de832f23ee084c3138b6704760bb4447888d236a479443c80010056344c6888ec92642539468c42ed84260bb47008df10e22132632886b685db084c38a827f0d6e1dd4be58dfa81c311cc20587a90f4a18fc14486d90dbe1c6c0708dff05da3452070c01101c21c040de87a723ee084c4bd8b6718021aec11d864b03c61adc5ee888f0dda46d49df8d3681c306f40704473837a11cc14484c901c339f468480e11a4d132612b8bc91a6111ce21680e9098d10ae3d4866d05161bfa1f5c1230046071c21583eb08e6131e0de8d0904b2345a239c1c70046048c21583eb01d210b64d98e0087d7109c0de832f085a39f4689821300560fac43c442d865e06f4205842b01d234241098715085a48043988b71234208ea216c32f037a102c0748d090426468468081bd074a0e7c11d828f2a06342a10cc1bd085a08646d8442d84b2095c69a43eb90121bec2168dc1034a35ec32183ea885b0144bcd442b881606f43d487a70f4a18fc14486d90dbe1c6cb7f823b065e10ac68980df1a6110ae1d2839f052210b4103842a885b06f46858da71b8e4edc694442b837a10ac2168d0901be349a216c257179110ae5b38b6108da09e468c432f865e37fa205c1bd074a0e64134828912b10cbe0748d14853300e40e5c067011d065e1d2839f24020a4433991d48247008c0918dff01d63662091c123038e06f43d487a5032e39f46f180370c66084c14c8e030c9a1c2c197975725ca) (ReplayFast.packedGroup 6 0x25ca472c8f111ca2272478c3732cc1239647293df0c22186c3c3894d0ef2235cbaa8e1091af0dd4a0188d691cb06940d184a7085636ba46bc9610b0e235a46dc8db145e1ac450648db8d661abc50348cf84b24102451c8cf0ea6228a46cc2071cfd22a60d381a907720e9a450c9c10ea628ba0b3c16702e205cc72448958c2e182488583c50dae5b5a37bc2ab056a262a2ddc1a503524b5229dc5bb09224e8a18fc5050be908f60078017003a0c7c11e87490e0a14ec37b89712d0a0a744ca46f78a7608f43a4831f03460f5cb8688f08dd31e9446c453b802e0074063831f034a08f429d83db034e0a3a29dc1a32cea14ec47289028a773c5c1688f12847b0c7c44a88a10dd20f5c1ed967507261bdc11e96e12cc2111c0fc86170c22069429d423d8c2218240d281a311b622a411e48db801e005c881808e8def0e4c46d8609001e005c30d87690dee5b8408a808e8def06940d18237088e59d40fc86170c220694b30853b8d1a11ec24186f711be14ec78e8f2327063c6a46fcf1501ba3f2246dc6090c3606a40d182f713b11ba645081a5063e06a419986090c361ba43d28b8c8dd3182400781a7002e06a400e86e9074e0f2492748a1863e237c00781a7002e06a40d1801d1dca3f746cf8fbd11421c1446d83a703163de416788f191e225c246dc1a51f9e0f6c46d431f912a182430d8369063e1d9447a801d06da005c47b83db2bfd23de0d28fcf11b759d4792853badd209dc4cd431f91ea003c00e88df112a0da41b6837111ee02f42e881a7002e00843d2949f07925a448a5831b07b60c7cb3a88db011e241c487853b122a45ec35284b90b6217ac2f1491589821a92487c00f003a243c05e49078c22005c8d4856e91b759d4007801d0792527c05e85d10c2e184420a890f0a76241c2b694b70dfe178446d84c10a0e55ea46dc1a52dde1b2c3db89a51e523f342c588da920f003c00e949f0a7602f420a96750f4a17444838927122a08d4352492789725a4a48ac4150c224c2a483c611002e141448394ba921f0f2430b8611034a562c79286f71f9a038247ac00f003a237c44a836906da0dc447b80bd0ba2184400b80210e9223d43d283c90f8a5a448a584c509820f6cb3a84bb0d4a023c483c235261523d644a836906da23ec478836d11e923de304861b17ee1d9477288f711f725c43a9899091ef182430d87651dca23c447ac75305562792478c2ab1369225646f88f5112a251447882b112ed22564a288f7112a003c00e80bd128a069400b81a31f5a474caf3897727260d4c4b848f5854e23d48e996f291ef06940d18edd1dbe07f477048f5854e5bcc478c609034a003c0d380170c3606a40d183d707760dbc1b383a7011a1e946c68d8f1a0e1d940ff8d9f12921d4c4b448e58182248a46fc8df11fa02b405588e507260a74a9e89a091cb237c47e88f111ca168c44e48f1815645bc472c2ab053a266a471c29d1205237e1ed968491b30f248a548d58d1a5982467c9c30eaa288a451c751137522861eb889d8776452a44ac1a503463ebc0fd8fc2910b0aecb3944e789ce50aa440c1df237d21b67178e291c76037c76c48598f321e44847484d8a0213c45a4484b92c62204424ca151d3d207e0de83a512b209a438d86689017046c88c42fb857e0dac17d47fb9fbe1e547ec4495849a12520f5c1eb05251fde07981928f2f1b54aaf441d837a25646c682d508391e4e01581ff00a2542c0ed40898112020c012478f840a49d23c6c06b27a51dfe04e80410021008e0a980228efb402479380d91ce11dd61d794052266254a3b9c5e126211a4e31a86928e9f1cac34b474b808a55f421286430f891cc638d8a2a8023004488d4709802256c2382c01129611ba6008959e8d770044b5b46a980224db233bc0112a9519a600893948cab0044a2a464f802251ca30ec0112a59046600881188c330044a5f45fb802243fa266c0110d75131e00891908867004490a440d802248121f9c01123ad0cbe00883f2861b004430e402580220092169c6530d6d09c63ec875e84c3019c986425d808e4e6a0e3c849279903864d482b51335008e015804f00fd000607080230002071c3d385a90b5a476cbaa422181e605dc01d9306838f4684070c0230cee00040e381bd074a0e641d18433044208f418680e1065e1034169846f1a12346c2318d0f0c86328413088ad05ee340c68b8cff04e20b3c12e8b62881b11bc686432f88de342a169c1bd07460e643a482f90cee08f4219839f08de3424168845705a6344496c83311a0a0c1c5c3430d804600040de82210f4a071c1cc839f07465d54afd832f061a27d2197cca105ee4932186c7010f425d540de8da91a1a36ec6e78627061a194c028952303ae09d46ec951b08190bb602093b48443133401186770002071c0de8399073e0e8c21982390bf60bb496582f7044249f46c68d8f1b22356c96c82cf066653646d14221800206f401186770472071c26685fb05da4b2c031839f07320fa421984c704420f8c1974221837a0e8c1cc82f7073e168c3d285ad172a2e24199840b0441131e1cc81bd0746000417b839f07d2008c30c84c7171118661a5832f88d2118c19793ad1ba50bb61cf839907d206f433b823908660e8c1988ab305da11a430c8dd285db1864176830708d235fa30cc1bd074a0e641cf87230e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203e109880e91431724450425d837a09720b2c03502c9235622c8a1491530194b99489d837a4e923c7c1bd27351dc6028878e8a3700ec28d44bb8b8212ea377c2290ddd114e22987708da3173c3684895837a3e1a361c6c32acd224623c92b28f6706f46d747af837a350a04dc1fb01351c961a296328e131e94ae346a987b65aca093c1d1024d179e1e08708885b0ec4b4d43e189e214045e342d385a62eac1558b7085a70ad41578b64834f0914b4c40e18dd2069c07088fd05a60f14007802107c210b448143e19206492c49396d70d4e464c304861b0b8e528c0c98765114603f449f85e707b62434484891107c21ebc45c882d1291179e00780212296207c712442da7f60f6440f88a885a7225447e41a781c223f40d382a31221069e1dc96d7032e09d40d280eb0542036c0d3967511f20b4c39283e72cc10b4e133871d1eb5069e0d2889d07de1c6c3948e0304f237020cbc6e91129038647e819701c21ba40d34267885a3da413b9062834f0ee4b6b81a7034609a405d86170c121b5c48181a52cea099c38d893684cf3f4c13b8f2881c323f4448819711fa099c1698393079603840d186a7034a003c00b86cd0d9e0a8c4d689a1075e16fc3d982b1117e251c3f883e5067a08dcb30868d06ae023c17b899485a71a9c07086cf05a60f1435442d38352069c17f89a105a60f141d340e18546038217fc7a52d010b4e00083cf054626b41d785bf05621ecc4a388bf0d1a1fc4b6f966084cf065c47e86170c12266c169826705fe1ba44f280bb13a21b5c2f386a9a29606946c78da504f21c6c48745e7801e005c470899b0542254446a808f0b7e00741e580c9034a179c4ee850b11be09dc13c8f290e363c8a2f3c4f9239e09e413d842d0e523cd217fc6e904ce02ac35389e5017627442df82fe85a723f40d381a304d20f1447e419791fa065c16985e70d5222461e296d68d531ba44f281a703461a9c35486cf13a216fc1e2826901560bfe17f88bb10c655ac4ea42ff8352068c3d987ad07661d2417f89b48d531ba430b8609034e068c36b80bb078a09a22f3c8fd034a0c3ca3488a918ba0694187871b0a6d0b4e37488fd034a069c00b81a305a60ee44ad921704d10b4e0cb827511fa185c30481a5001e069c00b81a3003a23841e296d704d202ec4e886d70e02179c3548951056e209444888d5046a023c22388d905a61c6c26b48d9834a005c90b892c85a71c040d281a313aa13a4869905d05a639f246ac1a5034608ec34687270e4a273403d84f51d811aa630881a5001e005c0fc8079011a1aa40fd88dd29ea3a3a354c1a503463a0473a872511b1179e354800f002e179c0fc808d12991aa60d2800f002e068c19e85e703f2080c107821b011a39d22f3c00f002e179c4a888d5011d065e47e81970c2e184430481a5034e186c0d481a30dd20f14b6b826901761b5c48e82910d521c6c6d2491d8dd20f14b6b81a7034609a405d86a707b6234449f891d121a254c2df82f9a07e20fa0cbc8fd0562069c0d183c52dae09a405d8197075e0eac17c893d12d2270c2ddc37705ed0be630b860905f1065e0d381a3078a09a405d96d70c2e18240cb82f98dd21b5a0cbc1a703460f1413480bb2dae24f43538197079e0f9441f88b5127e24742df96a4832f1a9c19e85bb05f2231445a8197127d16ee2ef892285f30cf4a37876f0b760d2c48641978352068c3d796a50e9216fc17c8196926f3f3449b494f80b649d480f926b201925360d281a30f7f1efc0fd82111d05252e37390fa92731f84a3b46e992721ba44884949867e0aecb544939856a24e415583c911fa1b34b6b493d878e27c2374c01d0dd21f4c35f83bd0ba6284cac746e98dd20f6448182a5127122a61ec88a8926f3c54499c2791e4507ce3aa81f292630f6c19d492d8e3a0a4a493c911033a24ca48ad4651079243e0d381a91b3a0e9a440c36911010bde0d481a305ee046caf2490787261e1419948fb8ece17049f748f784b6096476e48f584ae4a0a472c5b92b9d238e2f0856c91b722d4a4a48d78eea24a2389c5d313ad1bde37b89e1055e25da0f9c77903e5024e04983d911c623f2216c27b04f23ce210cc7530ef226c20cbc7531371024e304800f0c36007444e87a50b460e642d780930eca235c21683ef0fb20004380819711461c4c10c88a101791c4e049889d0f4a182430d876511ae0e641f7842d0fb21c040cb88a3000216bc2d185ad2dce1ca438991d89143141caba4713adce13142a141978002111c3d28617034a068c6da8dc904ae096469c8e172dce065c24e84c51c1e37ac32989a6885b22741cc83ef11ae024c304889d0f4a185c3eb80010db2111c45088db11ca210c517871308592286304861b0f4a1d9470b82af11412396304861b0f4a1d940d186af114209646da48d78126182430d889d0f4a1d9430b899111f60004712844711ae1f5c36c898b1c2e1ab4389897f1086381246bc1a30126182430d889d0f4a1d9447d8db5034a37240fd894513223894000897113121f642dc85d90d1a2fc4b3088b306da44549f889728127444c44e839907d223941b3809311ad23c63bc89ca8127227430d86110f0e182434881a50346024c6e681fb1b71024e3d286170c1206940d381a30e3e024c14888f11b66369c6db82790ef2265a478c1a503f6372c6e2877904b2) (ReplayFast.packedGroup 6 0x12f438e869d0dae1e6c81387b720451316028804b229a037c3108ee701da1314132923e8993224c19c92ee85c711c4180428ba04e0b8c8114163819e40440118fbf00961e6c3d090231fbe088c46e402380b23c9c06790111ef600cc1098163004603b4145888f236a4efc43c8ee704a20114262923e851739c40178fd12022084c1458ffd0992037c3858ee7203e02743c6428b805e3f4480882130ce6136428c867305161a7437f40239ce200bc7e89011042600cc0d58711176220448da8339111e13247fe867309b21adc011864d1f26407c90c94ed26f1136622383008993116c2644163805e3f44808821302c646d4447853b01da1c442ab84d91ff9155e03587ea8a7700bc7e882130c4e537c80493011ffa19cc130416384264efc43c8bb11dce094407684c524c90166067901100b23efc313821302c6035c738847508fe3ff4804845324f24c0228cd01f0c9a1c2c35b44d98ca2115c35b416380b23efc06790111ef600cc255802f1fa2034c773816323423ff20b1c03f005e3f44109828901da2ec440491e508a6402445697470c86058a02cc6470096033c80880d71ce214641128065037e2e147fe866d00b2407c26c90f3088e4c8406988571dce227ca88955101d9146606b8e710c8e033c8088fd1263e207442d853b1ffa114c804847f115a146229dc0cf202211d447e822f2db912ae06b8e70819f033c79384ab20124ebc28cc0d31dcd12ae06781b381ba3c9a067c0cf00c239c40bdc1b30191033e8dd8ffd02f63efc2558e71113a3f441028f7b02d600a4a7e885308b23e4c2a7820500a201fc3f986fb251e0c0c9eb8275019d12ae0258233090256f20bdc02f1fa205ec80493af08fa3b9c06f8e71045a00fcade417b805e3f4445788e082c73f7c3ce9022813705dc7bd402f89563fbc04d8e71005e3ff40bd8f2729e6407c0b190092a66404401f8469124505ee0b180dd2011058e04d8e71005e3ff42558fef2a66404431381fb1122537c80f80ed04f21c2c12c869b02c63c9c98f88171032225c8da882525761ad45d881b1056e16fc0198a1c82c7026c738802f1ffa224480f84ab1fde537c076869b2a664044385803f08ea019c0fd81ab03a256f41808239011e4cb4306860102fa05ec2b884211f26147c4a7929f02c6205a255c4ab0a324022255c4ab1e4e026c738802f1ffa07ec29d901f2402111c23d853320223b9c3298715272114ee2558f27013639c40178ffd03f6196438685570a663b9c01c9391202211ec29d4557805e3ff404d8e7100ce111c22f91b1202114662558f27006e026c738802f1ffa07ec9c088912022407c28c8879236a223c23192e48a33094412c825701da3b9c2609264895700bc7fe809b1ce2019c02b80dd2012224480f91b32a464042250c891203d0956804938107d5026e04d82552021026e2508fef0c6601440178ffd0ca6119c0eb809b229a03a40768275203e1be480444a180a200bc7fe81fb04aa404432984a124ea4c7c80f8f27240211c406444a18056205c37d91b5127e4efc5d884471dce0a2407643eb81ae3c9a12ac02f1ffa035c7939381019303a4804409b83f6194c23393850df624fa017c09b005e03247388455089e40247f781b3a75e124a064c02f0192112c7f740c9805e032422890088193026c31c802f088e017c0fd94df275e03b477381b310121bec93a92f5203d00be04d865f00be07ec0d580c91ce200bc804848304aa3fbca6f93af01da09b477388f70366202437d927503b2407c1528721180d095604d80c91ce200bc8048483084e07ec12a85571fbe08d41f540c981d24024064849381be3b9a064c02b013607ec9d78fef0c660324404884701ae2ec48f1938b1e4e03b4128849d1239032632f805f0df649d40ec901f04ea53fa04dd0110d8e032473880e901be026c80440c9a022189c36394eb0cbe07ec6d0802f201203249df880f1012204438886fb23ca213c076931f2416481ca6f85db1fde124ca9884ab0942139c28c88708d8f115c80840c9a022115c04dcee70c4e197c02f81fb1b4224dc738802b127e1bec44593851e4e09d404e80c900d23e4c363809b00fd24fe0158627101222348f182af0d0124de313865f03f61c644048847111a1a04380871101da409ca6f8fef006e5494a9881b504a214b43aa927320451c6637d90f7263e3c9a017c65f03f64a34793802f2022189c9808559111a43dc773402f83f64a347938061005e3b9c01c90f71012211c9da8fef09020a249cc80ed046a18b45d882591fbe00cc0d88f7b05a23284811402f83f64e0c80f865f00be06ac055853304ae3fbc2408937005e202437d81d904ea4a641368c070e3e409a017c02f0cc22ec49d080ed20461c6489149378cbe1564808866103f614cc7f7863913bd156638a880e8aaf24dc32f805f0442205c42a81db2a5e481a29dc1fb116209540318091011e08d40bb89371fbd09567fe81fb04aa08d4274c56f0a062eca12acf930c6607ec6d08fdf10f64c6c1838817186e45e48da85570ab254c49c58ba304aa13a429d493784e63dea491c06703560744a998475202202440478627229a08e40bd805b1f252476393923f29921b72487c79d1fbd23f63d08fde91f305ac0af8f7b0efe3e4a470c0e91ce120ee359883a91bf0f24b8348dd85de42c246cc46525b9)) (q (ReplayFast.packedGroup 6 0x13c340888f111a45e437d850d1dce014c7fe96dd045e3f7c98f92bf1e4e3e4c3bf88451ef5014e0118fef000e40443298625009e1a0444791790a1a3b9c38c888c809f001c3889010800f013c7e88519000e3dec9cb807e800f0174330901f000e39c4029939d1ffa00f402a80c32012120cade86971e4e1c9c96b94d501d9030e02e8661203e001c738939d1ffa01540278fd100463fbc269920b10aa45e49ad84a3094a03b4b948ee680bb001c7388053273a3ff401e8055009e3f440118fef00ba4e5c1f88f7b20464cf442391e5240e4ea4281405d9fbe001c738805d09064024029939d1ffa18ec02a804f1fa21a44813871f203e134c101926880ff3f7c02993c30a750176029938680ab001c73880231fde111c22588b11ff9014e0038e71009e114c7e8400780463fbc232804f1fa208140038fdf00463fbc0278fd100ba3dec03f8fbf0462014c02881c70c56015203fc0510c6607fc0e3405d800e3f7c0278fd1272e146202ad36101d9014e0278fd1040a407c0038fdf009e3f4402880531f7e4e5c7bd92ef0fe61bec3b84007809e3f440118fef005a015498c800680ab008c02a8fee800f013c7e880231fde00b400388510ff25372003c0531f7e013c7e8820900a2008c7f7802d000e3ff403f8f9300e246cc9499009204602642fc862b03b20174076409980463fbc207922f094612947bd80ed11063b9a03fc0071ffa013c7e8820900a2008c7f7802d060e431c2fe81d50cb2103c13a901f253203b42518254800f013c7e8820900a2008c7f7802d10f64f5c9478f9304ea0c0c003885d0ff201fc0a783d107d5001e0278fd104124a3c18293d704ea21ec0298fbf240e482c00380ed25325762003c05100463fbc01681a10c565cec20780070fea537202ec275009e3f4494c95e8800f176c7c981a300463fbc1fa8da1081248bc7bd805d008e001c04c80c300223c9a02ec51d01e2166a029c2e3009f008c7f7804f045a39c40298055889e118412a8ffc80a7014c7bd804f044e3efc1168e7104563f7c0d280df1dce01743fa91b500aa132202ec0d70d56136202ac0231fde013c1138fbf045a39c406f8ee7005a08ac7ef81f9038654940768251098224741f5405380463fbc027822d1ce208ac7ef82271f7e07e409388110672035c79380531ffa4e042644053889e5f42027c1651f7e032402e80551ce2008c7f7804f1ef600d406b82111e4e4e047fe844f00a61cbc30381af01da3f7c811872729dd059602a8e7101be035c7738f27008601ac3c74127842a439a06cc0730f1d032602a84c880bb0154738804f1ef605a40a98fdf23963e4a02ac0551dce01740698f2680bb015477380231fde22547df86330cce013c7bd9219203e039480484830d2603b425688a71136213c9318165204501560118fef112a3efc319806529a6199c37883db0606013c7bd80390192015490c82810cd24e7c99b808d1ffa111c09a8f9300ba0362064c4832a11015679380652012032402a92cf1ff901567c9805500463fbc44a8fbf0c66199c3788303009e3dec213844901b3140c40140c98072008c7f788951f7e199c3788065009e3dec8e58fdf04a63ff422480231fde083c139404f809e153c0648e71031a146c28140c98192013c33380231fde0364738802d024e111c23b8ffd0a06014c8e5806f1fbe097410d81751f7e236403f90230fea18dc8da827f0d21049e06c8e71009e153c22181a50a06035c79380df09890366027854f090606349658502809f049c9cb8fbf01b2013c73884830ddd013e0118fef006e472c7c9804f02f621443fc846502be084403f427f80463fbc39380ed04222e8a0bdc17b0e56409a0bdc0231fde53bc949902281b3036467594d300ca1df206cc12701b239c4032803b02fa023206cc1270cce368c06c8f272b220a0418e80df03163b9a06cc0d92011049e0bd827f024e39c47ef866700463fbc035921904ba407c10d8fbf01d240249c086931ffa03b422780530cae2e8c8f3843084ff049c738827f1ffa11dc064427f824e39c402984471fbe008c7f7821b02f601ac90c825d203e3efc32b843101be21547739179236a0bb20bdcf270956049e28d806529a6199c37883db112a3efc01d8fdf034a008c7f78335058a009409384470906402406e8f27013a3b9c1078532824f00ec99b402382f639c413f9011004622bc7e840238926008c13f901102f639c424084bd2596140c2b78f93005e3efc9cb8fdf0406049a25ec27f202205ec73884538466146213fc5571f7e05ec73884bd08fe402422384931ffa1944011827f111a47948c284531f263c9c0178fd1034a1dfc2ac8ee684ff155c7df817b1ce212f423f9009092609fc7fe455780461e6c811936b22165312249c17b1ce254cc23a84bd202105ee249817b202114ee3cf90228927008c249936b02c5124e06484bf092514660178fbe89b33e4c3bf8f26898b1dfc77344bd804632840b142e3805e3f42067d1a11fa1016625e88fc8047033c808805900463efc17184bd87e2058a171c8fd2021058e3cd902280b3008c7df80591e4e033c8088e7102c612f47fe846f1fa239c480884c905c61314335901e8993032473844bd9ce20324067901108b6058c7e88051043e3dec0118fbf00b23c9c262901f097a03b438884c92a0912f632380cf2022) (q (ReplayFast.packedGroup 6 0x505c35387d50b8a0b8c48f953b055e23fa176c4e10a0a142c17685c51226505c353891f124a0b8e2ef83f507ee0fe48b7893b01561b9417184b085db249448f83f507ee0fe44a0893b0b7e1ab437285df095e0b8e92384da85371b942799408851758ac372941285031f442fa427f8a16496a139c1212231097628280ce84af442c12a85a70a0a500c20a95ad231e23ea12ac5c3232d094e57880c1169108f612f82e8844f09141ca82c504d64524021802484430884857844f21850886233845b214103260f98593177d007620a85c9022e52a400e93310a46148406480b101121a0c247421d86960d441a28a8284330ebcab295ce842b17143e242118b725034a314209879e0ebc2dc83e50f321e7ca00970e83ff17642f441f387aa13c437691ce83b316dc0a441c787925bf20e1c5550aa23e6a0ddc10f18f906ce0128125015e5aba0d7cf9b0aa23e8a0d4c061013257520d2c27700ae0752007c00f0efd022600780888347003c1ff4011801e00420d0c00f0bcd065e0079430831b003c35d417b801e1c220b2c00f0ced058e007864e824f003c30e4119801e0462078c00f0c31038600785fa8193003c26640c3801e131a04cc00f0ca9024e00783f280b3003c1974055801e0c32012c00f0049008695687c0803b22842d59606802f080c1078e74801f003c15380e0801f030c0498609002e186c00e800f00aa032437480590eca026449380c70042228c06d8f6c804318440d2861b0352440c89c8907004102660078093124e030c007805501920dc430486e90c3601643b2861703460084451904101c20944467825721ea3c1436f84c101d6438a02ac099001e030c0498127249606940d182390d1a0004395871f046e024c308861b03521ba402a87dd0b8e496c3c280f1066e0ccc1c8853c81e3182430d8765012600840b183932c0203c20b1c1a5002e00740b141278186024c00780990c12069400b861b0346007406486e906ee0dc43ee87650b8e0084093819302fa08ec14d871f02c7452c26b83dc8043171c3048017004252b408b838f0a8e15240a685a5030217bc04588ac824f0e4c06486e906e20ddc30b86112d0a1bfc078c61b0c121d94308861b0f0e06944868909125207cc48140c98126492a04cc19701261bda007c0930c2e182400781970dd21b643ed81a320363f0412c80e0801f1ba4061809301920164a01800f06d2026448888d111ae2432064c09301920384128823c81932434308861b0f0e001c04c86090eca069400b80210346086481280c901c21f740a684ef019f171c92d40c99f9e0c447c840c38186024c4a840c381860aac4a240938126030e12880e0801f182400780170c3600743b18704813716e426a40998c22186c3c388f1000d01fea9f805d91664454a384059878216ea02ac3c105ed014e0dd955280a34b34b72404f8e6a1a7439b402d847e00f411c40238f22001e003901100463fbc231802d1fa2013c73880d71e4e01ac06f92171dcd00be2c39282805b008c7f7804f1ce2014c00390110c4a194c028914d203e00b47fe802f263a5dec38094e701d900be0278e7100463fbc0039011005e3efc0d1805100a6223444986fb06724c7c9dc80df1e4e23e4773402d809e001c011802d084e122a027c0072022013c7e8802f00b23efa027c053005a001c80880231fde0194027864b0ca23ff423c900900aa017407684a314223efc1128b850c8a058a02ec007202200b402786511ffa11e4326901f000e40443cd828a809f001c808804f0e021c2c3888715203e03b480490270d3a1e6c811863d0f6e1cc436b404f80463fbc02980072022013c312868100ba40249928ee7111e45e43cd902301323efc9c881b280bb008c7f78007202218944479179082214b444691e500a600b423c8ffd0f3648bc8c290231ef63e4c0bb822101e6204c7df404f800e40440118fef006a00dc7bd8fbf044a4f0c811804f121d014e0039011043e084c10e8e711f7e3f7c027c3f12046001c3cd9010805b001c80888fd00fe3ff406180231fde001c808802d01da013c0eb8fbe809f01fc7fe80231fde001c808804f1ce2033c811805322f25e8c29682ef297a0322016c0cf2046026c003901100463fbc0278e71005a014c8bc951d093a5e8c29690270e520172067c04f1ce2008c7f789c900a5032618083ea8187001c8088653019d026e02784c880ff001c80880231fde013c738821f250901763db927080a7223c0118fef009e39c40039011043e4b9406b901f1e4e48049428ffc809f001c808804f1fa2014c11488fc80a7015402e80072022014c2748fab11f90176003901100ba084c7df405d83f2014c0278fd1000e4044011803d043a3f7c1f88fab0dde140c2a484fb0ade332202ac0072022008c7f78039007600f47738f7b1f7e14c447a4053819e013e0039011040e00bc7df80231fde001c8088625009e03b432080531ffa53ac80f869d00aa402438e805d1e4e034c7738265133101760039011005e3efc01e95bd045e23f202ac0072022194c0118fef0c4a4c0438a888d264a1c64773405380aa014c793405580463fbc00390110c4a47ec02b9009229a1282029c067005e3efc01e80072022008c7f786252402407c8a692e500b6223c7c99179245e026c047404f805e3efc0d180072022194c0118fef0c4a) (ReplayFast.packedGroup 6 0x19a431580e71a3617fa315cd9f0bfd17ee8ad82ca89b712ac26b809b09b6135c255927706ea553c9fc85f90dc205f431544db8bce0de41dc93752946553c04c85f90dc2020426d80db01ce390c140818489b71e2400382dd8ab20a9415ec7791931026e31f84ab09ae171ca5183c52216464c04c9195032617e437085fb015603f459083af05620f3cae788b3117222ec45f911510ce20b443187f10c9e039c07583e315fe2d1455f8b3b287e0b744a485df092255ac3e684db03c2020415e862d01363a2a327c7cf15fd18fe30e84ab09ae528c8c980990bf21b84040862b8c42036c07380cb1c85188673780d701963c9230ec61d174e0a8c5bf461d85620a8461d461b8c362db41578bd08c370acc1538c1e8c33186463382af17c11866152829d183d185e3bc8b9c8bcf179c5bf82b318cd179e15282a117a112ae2558b5489bf179c28944ab89ae12acaa796f6895712ac263c4d9164112ae5aa8b2109be131c0d385b9033a176427484aa8c232f841518bf889bf135c26984df054631945f091930b02317a26fc4d31876137c5fc44c78c2e131c308461785560abc65a44c7a216144c15687df098e402c0ce80e3196a32a427d8ca48c232fe415a8c1e8c13170c2f585050671181e9f0960a8bff456c91345fdacda2afa2fdc5bd0b7e33622fcc7530ea2321a195c3c50655001640380048be70fe48b845e7848a1c8c394959704d618040e645db8b7217a48b994748b77032c2c98f288b371de45f9459395da03045a24571898a001a2acc7791bb9155e08a81828a931404670453d822602d441044d796b2291c26b84d9096914ee2ef91468a671e9c8e04521808e073226bc4b509ae066415883af168a2afc2ef836308b6451cb418b1089af135c25a409b81364b6a28ec09b0bfd143604d87e489cf0f641dc824525724542259c6ad09651336273829b10d20e1cb4744b5899a2c8428684530a3a442c25a451d96762bb41e88b448a1b14348858b57055e2b5a28cc47d0a85143626693d901562d5c59d8b4509f71ab42df956b10be218c88a88bb18f6447a279c6cf01765162277c0e51db507b634181ed0ce913ae20f87e924d9137e8858ca507a232a226dc6eb0f8e196c26d43d187a2137a274c4f109f2334a263c4f1098d138e28084f919c5032627880c8895712ac2f444d985562b5a26bc2a315d9134e15596ba899b2d542c58a468993066c52344c78a0233a2262c779162112f625e8be1054e2dfa25ec29d05422db225acad7053a2bb2258d49f001e2fda113c163044d12bea02915528c510b645a842c895b0914b3693dd0dc602fc27344ab896a0822252c8870fe21f3a251c83d11660f943cf88e48943032c7944493824e589a22dc3af27e24434b1a44538fae14da221c1112c0d10be3ea943488370ef40c644198d3e45ea12bc7910f61026e04d8256881f17748a34403880616c217cc2f90e590fd61d596348137026c1fa440987e21a421ffc4bf05150fee09d8bf707f302c405b802487e318dc31a88de8137026c4a0941d07e10fde3a9821887530114911409b813615e4497401d8a0e007204dc3f10b720fd4aa79103071e0ea43a487b1117a2194489809b12490fd62c0892a8137067404d43f3867e08621f8c58b11a50f463f788c9281d095e12b89348713174c28f87610242151a186c0c3258d0ab63ef875e85170f242e9874b0e2601249b584250c7e237a12bc28b125e095c2bd891885170ab414542f78b8614242f742ad8b8e1784a4585ef0fae0ab424e82570a210ab62f082ad123d0a2e145891285c717143ea85f0855b0e34145891307760b8a145c2f705160c341c483d085170c341e8910b05160ab44c1430d861a0f441f885850f560bdc12b857b07ea0fcc2848a01140a0e3ca6094ad0c8622b21f9c3df0fb60fcc50f43f58b8e496c497430d87a2161417b830d11ce23cc475850924ba15ec477430d861a0f421f9d13914510fc61f8910b07e60aac4c643f38b8e0f4428483f30fa215ec92d8a2c87e714242e383d10be617845dd857b14590fc61e882f71412283c2bd8a0507d7178417643d184ae24621c6c5c3085e17ba08cc119004a106c2a2438993fa0a2e275828a867300042d8428b8bbe0fdc1fc828a861b053c18643338fd2107c97042f7856a24ec17b9461055623fa17bc25705ee0c3448c42f785ee52b48c980ab1282095c1fa891911fe20ec2718924861b16344694305893a1442176c5c505d90bde49582570b0a2462176c7d10be10b8e2c6858511a6440c49542818b8e0f148ca800f0325095e140850b124a24ec17682568503095c1718941124a0bb4140893a85db0f3c17642ef8832531a176d11f10d60bba171c2ed05c6095c3d583df11a649548c9801d124a23fcab6891e85db033c497857712550b8e171825703320f3c1d783632cb60f92171c92f04ae06641e782e304ae0d8c8a0892a85c70b8c2df825d123d0b8e12b8199079e0ebc1b183e5107e22d43d8874922322fc4090890a84af0bb4171891312820bdc2df85bd123e24ac2fa87d704ad0bde49283fb07f2177c18688370ffa22cc46582f7070e0c12197c7d72cb90c361c6838905ee22cc88a83058b8e496ca23892e85ef2fc4a02890b280624aa177c5df07ee0fe4372965885c7244c171946111fe0a748bf890485c7249449d84f31276)))) (q (q (ReplayFast.packedGroup 6 0x45648ff840c8bf70f6412295db246a00542fd477d956212145614761aaf25744092475784de1904134460b8a3e182a3a3c001074d1cc62d68747074d02a6012852b01511c860648b488b07160c51b47198a4a1d1ca9c80548e2b1a24b3d471188de118c750470d963a0304571413f828204fc3424709814a16c2382c51f0ad201c493746f98bca143c341900a883319942b7417b883205ea37bc0b90d091bbe27884fd0a023312375c7690e7e15a2342c6850166009236cc06923311b5e360860311bd1a8635080a50935087636c821d0dad178e26a85e28dd30ad41518af08db3087436c46df828204fc01246d986c60d5c54046d7950e0d7463646c7996231dc3a88c728d770d445ca46b9878a0e9ca9c82450dfd1ade2b786b500da14ac88446ab8d56530235ac59f21211aaea28838e8d3f1804331842509151a1634280248d3b03740698efe8d27140427884f919ad088611089928d0b10cc994468389fa13c427c8cbc8c7f091431f467780761c4a33ac125004a02bc389401b8036149c9f2463f878a339214bc0af0bcd0706122913f052e070431f429786ee06dc04082968bcf04ec2f3452b815e14aa32dc6cd2291195e09d856b00ce060232ac58b0b022a8a327c2c505fd18fe05780248c170f142cf85272212064c05a8124894b019cb3441498a261a92014c029023a05240f9d4032da107660648a4282930764885858b148228e42db84a5029107662c58a3c825b126c309860b0f0d04069f188df0d9a1f82077c5b703e500ce27884f9194500a608e832b029e442c2f2854f03b218fca508115021651ac3ee8f7d015e0094026813b1f2a03bc09688050ffe04040148033006a39cc7e08ff1010646da31fc3c52206160457e41d9878a440c88586190f9e2104432858103b22ce230ec4f109f22cda30dc025083704eca1e411d823a106cb5e9151286a0f64122910b078a17940cd8a4109f2186c30e8a4d0f4a527c5fb94c905fe03d417581b30cd25214898851322b64564b5681cd12025bc230ec5e51001186e885819b148216dc8a8833d286a0f6412283c51e1629342c08a450b9a500c91c811f267e28e440f80fd0ea60e9c15c943e883718741e29103023a442c30d941b229e18fc327898728360f641958245293e2fdc17f81090835193e5af82b3158918fe1ec82450bca1eac370884d0a2618fc3a8875315f918fe06d80e301ce3d6477e8ebf290a485a315c0670add18761e2811d2206186ca0d89871e165b3c1e291030b022bf41088b0e8c37067430cc3c5220618462c08b1e8bcf04dc0124571826e04240c1411d8ae2066c2f394030f160474a0183c5225e528408a8375021651ac2cf859d015e009409d817f00ce15cc47695b28bcf066c88585e70b7728dc2dd8a408bcf15c42f38f0b2a9e16045a885ff854a2baa2f3c5712a9e5b3c2b8910b0bce2be410894871615179e2b8954f0bce17f62c08aea8bcf15c4aa783d10bc716045a145bb87a2290a2cdc0250112529a2c9c4370ad515c6885819d1636156657183d1163913a605780a90b42442226cca6f07a22a4225ec06d004900661e28018857b026c00f85d3057a13648bf8a172d3e12f226cc09b09d24f8c00f85d329220af4aa7912f09b215640ffc1ff279d156600f82bd09d24faca1a85e689b3553c26c44e98136007c15e954f0faa13665a68b54883719a416ed15b27a90af604d801f077a0af43e994670136174c00f82bd142e45fc25e809b057a007c35f85d3142e0ef48b787d327c6532491194910d72588cb8581c722fe520cac4969108361a1416e8b550bea164c28595d5087e16ec14f84c991aa54ac71c42dd8f1213242b842bd8136007c1de82bd05ba13a2262d46707010b7604d801f057a0ef463493fb019a1e245ab84c512962bb215ec2dd0c36007c04d87d505ba255c3c48b5509920af400342dd8136007c1de82dd09b213a61f7809707ae56241c044d985ba026c00f910b2992527c2e9916f077a1e943ea84d90bce0f648a8824509d24f7c354831d074e0a4407a96910366521403685130bc645648e8853914da22ac243884b12022eca16ec09b003e442c4ab878909d250d4066859301961d5c16e8f6689d31f545aa84c909d1152618e8533024e0a42291c015001204920a9c1531f0113a62ff887d222a5c5a271c24b018513662a484e319f10af615e82af0b35135e12282eb22a1131e3e88bba803f026c00f84d728c2131a269c1e9126107fea4e85f4803f2d542918b2109b2442c59084d91642134c04d801f09d20ac42ac81ff2e0a21f437191152e1e17f426245598b6e2cea00fc3c70546187462881d910fa221c88a87f12e1e1f3c2ac8c2906d6007a269c611164217fc1e7887d110e44543f8970f0ede134c15582b114ca166c5b6872d07b622045f546118136135c3668b21079e17642ff887d110e44543f8970f0f9a1b8c5fb87790f9e184449e82452c4e5c441ed8c6e8c23162c1518a788bff07642c58a9a8a5702d40124523833a2c8226bcb57056a2c82221c523088503e63a180f90a5512ae36986c100a9026e5ac84d70956026c26385ff08a6135c255809b098e17fc1ec948d0c3517fe25e86190bf30de493b44db87b65202269c4d30c21026e25584d70136136c1ec832f22a2506c12283b926ea553c9ec93f90a7a17e4370810902fa) (q (ReplayFast.packedGroup 6 0xbfc0fa831b09ce0b1435b4227805200f41ec8245077204742f291510c3a13f40d182e92b0e555424991b883471c048a883d9048a09d41dc83df04a20e040fc85472d461f9c40f83a7044e1d14003858304460c3c38d872303463e347e4804d056e0c4498b4583848a46e4aa9871b2c4d151e12283b9246a256c38d822304d513f68a883d9048a1f6428987a505fe07d43f3839d05d6527a1cec3d9048a0ee41c082cb22b60c3cb13968686772bec5a5821116190c8e3dd86c127c908f61ec824505fe08f437987d8847b0f6412283b923fe0e9c37a871b18b9089e034919a83eb48d40fa86a483f71b3c91d4149a2a209141dc831b09ce1aa418e856f24020c3a09fc2c703d2089a01ec029077204740a484fd03f604fc01e87d30a0e4dd411e954f19be178c43e91150542160a11ec3b90b02440c55e403d805204fc06584fd03f605241dc811d0bca144c3ec83e1228608f49ba95d71f6e00c401e90b10106042c342426d81822aea09fc4fd03f604fc395802902920ee408e826d07ae4f7c1f4833b26fe4bb4191856e8677151c0188fb708fe11e401e90b127525c74b68426d8292575c08e814903f604fc27e85470e5600c47db84792b6a00f42b781f30ec104fe065813e82830ba4134413f83f61794289814900520ee408e839d07ae4f7c1f480cd0fb20f8436186d5228659c41d0813f02824dfc976856e82830cec3c08783258a01543228fb6827f050409f80b91c565874136439d805207ec2f2851302920e743ec45cf8dca29d21cec6d507721bdc1f4839d0b9e59c237bc3810b9f5884b6843e18ffa0f8211ec5cf22861b5423b847d258a041c961856f099e04dc37b41fb819607ea101c4350cc615ba0fdc029100204740a481fb09e213e48858202840f167493f42038542313a0fdc3b923ba1a9401c82071f92080c7eb83e703f5081e032957726ea02320fdc1fb040e39f4800863b047a0732400c149100213c427c910b177120060a480290772047478e86a50a8e4dd4abb8fc904ee2ac23fed10b0ff11df679e80d31ddd0f861f0877c8ff316dc55c45478b1628ca27ec0cb0bca151c27e478f807a0dd42008761839a1bbe302915e89fb00a40a486ef012a0ee408e93752aee1d84274c4f109fa13a41508c428ec3477478e8fc904ee2ac410181fb040e3f5c73e90010eb70dd4b1f46ef823a17943528e2b0176143a2c1cae927e62b82274c4f109fa2eba131d5352dba09b20dccf3d01ae3a520a4c029077205241f4839d037213a434682630e52141c137858301160214b68862da47214aa2c1c23f00520ee41f496f9023a179431683a90d31098e08e80290772032c352808b29061c040fc825122160fa406586a507ae0f2c30e8f1d04c6578c91c8cdf239e09ec2c144e9823a179466d80cb2216033430e8f1d200a094c373830b8dca2ba20dcc1b90052052408e83b907d20e6c1ce83d70dde1c0406581f904a217943b0830b0eb6098a185d10b0d05098e1eb83df1fae3c747c684e91f925be467d937704c64014003827b061630c2274c277060e20540d241b9805205241dc83e9073a0f5c06587610372498427485e68ec30474014814907720fa41cd839d07ae1bbc06585e50d4a1d6e39495610a1d1bbe06585e50fb2145437780cd2b923f5c78e900504a609ec3728c27068a30c20dcc1b92b4d1ce629287868e5f147c349865d011d1a4e01f803b0a8919760318067286507662c581d88c5b122c287462ba3424fa419b457f847e08dc31d93388a8f442c287453581ae3c6228ed1ed2001145e79280d71cdd12a65f88b528817102c2a3426389e214d20e4c56f0a4a455a0a4c02907ce0dcc1b681f907720f7c08e82512216052438081c9088e1a3413185cd2472064c0ca852b0196013421b808509161a941d487290e463174254822300de15bc63087390a2e15fc06b827b1cd239bc72e8e6b056e188c326819f0d36209c28e457f9c623c4c7908f0902be00ac39745179e46035c73644a983f2094411d825f074e2cbc00384a90f2a3f2a254c65d0952534415b44a99f9a24ca131c02906f25b420e4c02907720524380910b07ce0dcc1bc85e5000207242e6811f2472064c0ca81b3015e143c014837306da0ee408e862b0e8a54e41d3825f04c6032c24d86a50aba08a411a84a90d0639f4801862d1e3a3fcc7e4900104ee5d120e4c02902923c2c885837306f204742f28cdf152e143c0e4858b0afe17641ea91cc83931b843ad41498052442c1f3837306da0de408e85e50a2e0724a4f8bf7015e1a4c061808501960522349cbf7293e00a43d2910b077204742f296910ec246bc13186930a2603348018f1d200a1c1c129475b8f22401a28bd10b00520ee408e82510bca145c5ea878f0a5a173408f9239032606540d987d90c561d1417f826304be1f1473e922325a23f943319283200118ae06586a50eb618aa3c7c58b0f1d1fd6b20826e8fe70e9c39887450ad91fae34e8f5a8a033ca4280900a8fd300fcb8a478dae6e1e3474e47e580d6018411f47df848a0ee4a21916a8297052c723816d1cc11f1e15982528a031404129479d8c024da23c7c5e50afe0a94554478d82d63e0239ac5b90b6e2a82027c735009e1bfa3c5c0c116851dfe0608a428b07160c575447388e634522bfca770afe29c22fdc3d9077248d44ad85fb22b6) (ReplayFast.packedGroup 6 0xac4519451d856a28f214dc491053514062b5856f0a4a455caf644fd878e1b4c31b87c489f3428c2328eb889ef09141ed864e894303342779020883b258c424420d841a10743ec420d883a2a745568aab0d5a139c29b8a7b0dce083220ec4e7083a13dc2508a9e89ef139c5258a4d083a4f6415780ab09f6298220eca41149610741528a36841b406c106902089df1b9c2e7441d949a16fc8a8833d27f203f420e8a390ea6514c51d82b312ae28ca20ed151048a0f641dc8f0105d6107451944e789ce28f2274c52b2329139e15a8a4a89cb04a4583436986d257ca26fc36726e111ee01982bc849b088ca20418d83be0f249ee829308f609340c644a3a35e049212bd4c9248a527a104c3af079e0824251883f222a22d412b970e89672454b1a44a1855e297a249c8db10fd00ce019858b148100ce2c58033147a00a4242c2ab146900ce019858b005228d4056849314961ac42424493892645fc5264493aada290a242ca4309ee1b94a1b885f10c2445445291530f2a1c5a23dc6f32be910e656d86b316bd03be0ef93dd0526093407793128803305c3568c1487f74f74b6343e1a35e06ca09fc1bd027d09eeb618fe081df1e0c37a403381de00cc1f0819b14e500ce13d803301de00a40cd8a7d055e296213dc03304f600a4152829d14d10b662f29236806700cc1f083fb17ee02aca4f80fd0fa64f8c3a494770d4e3c2c5639181012e0f5c19e958915c22b7c1d882bb05b220bc431943715d10fee1f080ef0052066c53f8a592ada29d21f0c27b00520a7451a427b833603be0778ae701de032459b40ef89f203ba0ecc58b0b02298a077c0ef005207642ec8ac70bb6162c53f40ef805203bc14e8ad284f31624a36427784ee09ec13c8f3486770cec24d43cb8d5a1ac456e41d989f200cc1de85b700520f2ca3b86a70bb217a443e887f222a21840ec9463158e02b4a1b8c31054e31a455843cb805216dc01985e50fa6033428983cb15e2401437282af17bd0f2e2428720873b0f5451b433b8d460e9a177c5cb05dd07362eb81cc84ef416c13b8f56815310cc05441ed887207b2103c5bf096506a60d49264839b16dc2724167839a081a0a5c16702950c5e1e2862c85ff0dd42ab401986ee006216fc13707f50b261e3865a84df00a415e426380c2579a127c24527b909261ed8880848f0dcc3704141a2a209141ec83b9028108f63308628843f0f1c36687c4806708f40148033043e0aac605421f89e2087a11ec4f9043d00ce019821f847a2b8c10f823d80525b2a10fc21f0b6e2c6a0c6c18d01261c6c46f421f843e17642f4887d222a503c58e4227848e092424d421f833a00a40cd8a6f053a2972103c207187e0abc5ed4207854a0a745fe41fb8932093a0e6c2b505460aac5f241cb8292072a0c4c0df1cc1010e0e7804700861c4a0a4c0390ced04fe122813e823b09140e69596817319942b4403d8cba1a4c046403187e21a3a014c029007a50d401840b3843e081482f404faa8e091411181e12372554c29582c902c500c60c4803d00520ee411e803100c24be402795df28f658ea018c029007a00c40c4823d03f6047436785070e6e1ccc0a4847b090202e405982070ef6089c2f394390111089eada927b0add047601e8189023a3ca43e383e083f708f40c48031007a00a41dc809507da089c367826f04c607ea137c03d03120474274900a847b032c01e811d2cc9054e0a98fa4831300f40188029047a09bc1ef811d04a2032c04b80cd1e520624810426f8d9e595211ec031047a1b3c0658029077200f408e80970bee09ac1179664847b032c113c03d023a179428a8500806300a401e83b907de0f5c04b8031023a408411393eb01961be4794844701ba034c06b95d720163ba47398fd32a6a1e3c2418fff1f6e230a113c03d00520ee41f783d7012e089c0f98380844f00c401e811d204200a404b83df04a212840c4c1f904f6035c73982350452404c7e9870b0c9a20540c441f58e7215ba051c2030d2100c60658030809f028c9208268806300f401483b903ea00c433092990dfe0924137826b012e0de43ad4031805200f40fa8031012e0ee41f680cd24f6013c2004031805200f40fa83b907da4faca2786e3023a00c20fdc09707721e3c4db41f5807a00a41dc946703e900c6b2e86a500620f2c27087f9239d07d6014811d019a3c2c0fa404f912219ac02741f58dc618742c58735239e0f545188ae083470f5c29941498d3a13bc3f5403da21600f209fc1e7027e0e9a01ec03d034600a44c38148834700a401e814928360f6412283b9023a17948a781a32d461f9c3ef9627047a0b2c302915b039b073438d826a83470ee48a7941b048a0f6491a895b2bb619b4378800909be1a920a4c029007a0f6412283b9023a17940fa81fb22d6317413581a322a24f7c1b696272ce2590c9d887d90e460b7cb148148834707d4014803d0bca07ec12283b904d60f6408e9151044e0ba48bf833b09e2068a16fc95b11521a92113c1fb22d609141ec962701720ee413587d922b20b7c0e6822312b61f9c1ce82fe83eb00a401e83d9048a0ee408e85e5044e45449ef836d03ea0adcb5187e7103e1f7c18d85492c4e001c36487230e3e09acb0593b12c521a0c28e42b7a46a256c18b823c83eb089c014803d22a20f6412283b9023a17943ec85130f4a))) (q (ReplayFast.packedGroup 6 0xaf20f4d66d22c604fcb1381e703d2002c8dc87571709058e12283db0a66049c09fc24507b614cc8b181e9027e058c13540c98192178c2a340c98192176c2f1c26f0269176e2c58a42895712acaa945d785560ad456d45cf856a0aac60d4033806600a409a45c9826a28d2273c24509cd16ee3338336835b06b472e45b785420a7455745a78b9a5ac22d0c78b15d5162615282af05662d822c0cb19003a2c7a07dc5e701f600922abc9ab164d0c2e2eb830b15e114b63bb861682670aec09944f983f213e2254c5bd28ad05ee2d3817a87eb155c61543238f4a0c8a027c3c5009d05ee2d0817a839b19bc34f40218f4e008209ac1352a9e0732076c85901d907362e78209039a04d42c08afd0b7612a44599115290e0fd20e6c52d026a0eec2c082090ba62fdc3e9969f22fe45ec9f183ed0f8618f4050876919a217540e68afc8617175c185452d855e17f226ac2af1605125e30e818687eb518c58741cd957a2bac4448b0e826b073409a8acc85df50745934135839a0fd4593813505de2c6a1fac1cd283a1842177d56d16390736155813504122b44564819d05de2b74a4a88bd10ca0732177c2ab026a2b440ce85b7092e007c2e78589022e2b3c38982ef247e0fd224bc20913562b221dac13d225504d61da8acd026a0ed42c08b1f003a162458c4135826a0ed624b811705560ed41048ac91356007cb048589159d125e1da82ab092e2b542da8676892f0aac1da88870fe208243e78ac8876b0ed40ce8acc876b067424b83b5163e00742c4829e876b14b41da44af8726595a24bc19d026b0abc592410d826a04321fac209159217dc56983cf158e13c426a91cf110e1b8cb6387f129660fd45654493892617a20e6c1cd15a504662e485b1092e04621a0c259210104ce1a08132844321d4459420984420824a0183b5833a18421b3c19b1475088610482212806178c166862d0bca45fcb0b85db06ce0ed40cd8a45095e28ea2f2c22104120b343168f012de2178c2f282a9246d0886a01865b059a18a43d585e50441196ea0194a12d9d08861ba865b012d082611082cd041218a6314854f2ded0926aa78acc8443550c0f9420983e6550c336868303e604541e0822106ee092434285bb04122c5a342c3cd05562b7456a96bf22811a0e0f9941b0c21092615f95b3049119de26a8ad28cdb52840f9422183e608841ba96c6808b0114a28465bac2e1f7213dd2cd0cb64aaa110c1f32c2e0884a5085e50fba09ea110c22103e50536a3593932e16588c0a642e785e60b9a23dc57908f519ae96686f10cb719c42b7464f8556076220ec41d12c623544bc4155a34e4b9a059c0b32bed054e0a9815483d71bcc0f5464d8d0e1a2c02a41f583ea15aa316c5790c530af431480290aae18b41e88ad28c5b0a742ab46298aae07cc0149393053a2b4230ec00f030917f62c08b508bef032456945e3833628d22edc19b1499175e37686e71691173e2c08ad48b7716e42da8b528aaf2b7c2a395430bf9151e2c58a3684df15e413741698c1a58c20aec6012339054e0a9816902ba3dca27cc76b274e33520aace5b1d3a055472641198b9204621cac3952685117622e871109f1117622e846908d63a8a277ceb908ae3aba26ec6d30eba237a264c3ab0ef259bc460946e87d701bc0c2410d858a0434a2543a98e1e4d621cec7250f950cbe3c486bd000d010e1e485d328fa010a139c6c50ed1028e051869684430afc9e5420d841a292411082730bc20cbc3eb948a865f0cbc5204353868a5112197d3d9015609cc19787d51486293427d8a4a865f1784a454273948213bc3eb83eb08a60af4a0180cb04e60e7419783d706a61e243bb8f6e873b0e7426e43538efe28da139c4ef04e613bc22983a906a629aa1d4c0db0fae114c06583bb27b25184a0b81c52c460ea42fa850b0e4e575414f843f09910fae52084ef07d6151a25ac0db1c6d0fae1ef84b508a615dc1f54547949a13bc9ec87d728c25c2cb48958924ed13be5208a4b09de29349ec80ab09f6290a277c7d50bea151ca1a948f019a0f5c2774547838a505c31e87d5077a4a8c9fd892109df292c3c484ef21f61ddc2a344ddac72155a110c22114791366474944684431364524820d044229021f5ca7707a22a8a110c3eb2806290c24883cf0bbe088452685bf14722fc4459911510ce511ca07946f0f9a007c51b876f0dc649743b984e10a16109c8d0960d09b908863e8946107922fdca3b93e32272588c1d485f50a165754393829f087e08822abc5bf28ea2fc452d43eb948a0fac52685570a16161414f43eb8aee0fac00f45578b8e01fc92d801e8a8f1de454544d9841a28f410cc2b5249108361068a49043213642dd87d72869136610c8a49041a116e2298a35053a28da1a9c29d14fd0866524820d0aae136451e821914810d1e1a98347149d0d4e5288353150108662a3827308b6086451d445b879e0914b3693dd0dc602fcab98a4284e7518452642198b7e0f3c22d834b043217748a087490ea609cc00f44d989b229cc1518a8e89b3173c26c4273947209cc52245cf854628da2c1c3970496563a2abc48514791526b51972a89cf48d4b1396a30fbd1286466946e841b083452441a3848a0ef427b81a303d2079c29584ab22d5083610684e7149615243ea84a08a931f54a0a451d8a3a295c1588a948a8f) (q (ReplayFast.packedGroup 6 0x9141e283db0a660cbcae181f2820300a40998797078a07cc4d28101127a0b240d58645015e058cb25941d0e92174c36b8769093633442ea8029160213245894133a2160082086c5bf07ed017601482be804300a457781d31679007600e94a32806102200ec13300ba007408684530042442c0d64021826601740868021003a04d4099805d021a0eec1ec93f90212044c9ec914f2a9e114c2a78245290e45440be86690bf605548ad915926c60b2c212848b0e8d043600e810d221607640e2410d803a04340e281a9079e07b456484d915f1071600e8af483530074a0e81ee826b2c145648afb2ada2be2086c01d232607ba03fc6e10d8e3d3c7fd90bb01c6039c2848ef703523ad200ec01d2a9e04cc02e802127f203f41dd914f08a6521c03f87530aee04341a294530b222d44b0f8abc821b2c541598b9a80ff2d7c5a98ac5162e17743aa867d06b64ffa010d54f08a61f54a0b81c5286a07fa00ec10d0a9e017403f80210f1204d43d5875313561ddca3888c50af622d45f885bf0492464c155829f003a2b42124c6e101c603ac07380db1e0643847688f6b0a1614240d4413580ba15dc1558135283a464c221413596a6518456a410d80fe0bbc2bb8b1f021a15ec2c0410da3262c74124956d1635008609a813300ba01fc1ed802104e6464c88194ad072e0434b11921707f5043608b85c7021909ce09989ab0aee0ac42bd83ad157904fe1e29195015e04fa09ac13300ba01fc1ed80210b8e09cc09a81172326092458e956d021a2c6a1d6d56f053d043617b810d0b4a462a139c13300ba01fc1ed8b270043171c1e4941d28c2131c3e8858300424f8c139947680ff1ddc02e854f00fe1e2400383ad0f561f6c2e3875321fa1b8408b9193295a49542f885a50af6151414f84bf08fe5c2cb11962c875b0bbc1d682b516bd0eb6a0e82b5075901fe249813300ba11ec21682b500fe2d42249c13300ba04d423dc3db0b8e507408b9103295a1f6c1cb85f10b4a151492c86430eca456cb13442d885a0eb2221c2ab15b910b615a82ef85de04d202ec02916020174aa78409805215dc5a742fb80522b6459e956d168d017609982fb00ba069c1cac1f304230aac0a6c02915b10176108875303e608440a682ab00520ecc60785bf00ba1ec20a6c3c502990cbeb3681df06e21c5409342fb842200a43d582ac85b31f8c04942bf944e1d7a108c279079205360148577065d04ce099814d29462b7c0a681330422553ca5181ee8423053409982a329462bd20f7c57715f9074e1e88b46829b00a4577813304220afc0f8854f03a6053417f41d380520dd408a854f0f120d9c8a2839b003207bc58981d315810afe2bb83948423521c014813308120b641e08115057e0bec197874902660b641ea85bd042258e4ae742118052084400c9060881310240f8439580520e52204c02929422d721cac2d907820cbe8818b4e85b300a41518c74842300a4acd410f8052043a0f8c02916010676b8f86af0d5a3032097c345025d04e601489a4826704cc09c91932d9504e6151819c826704e40f883bb05b21f5c1f680cb2a9e04cc3d582cd0a9e1b843c485770b421d4c3bb8f6a82732b8c10896c0821b52b48818117021a0fe409c818100ca0e520f8c1f3059a04cc014954f0f56153c64486e1290e1e24197836701b6038c0738f6b1e0607c4768436780521af216cc2d915c6553c0ce42d985b2553c1d683672a9e04cc2ee945b0aee23142168ad486cf553c1b383ad8aee2d421b3d10b0266553c1d985dd2d6a15dc59c42d9964a0844161c2af159908468c9813483e30184920413382662bcc099941d033b15dc5754133854606740f8821115e606740f88211077609e43eb83ed162e2d2c37681330bf22b1213cc02916b90846b4f8f0b04222ac41538ac684df00a41614211ad3e3c2c2db420980525a320f8c19d041207c4aa7857716a507c6aa782cd0faa0714a4980cb019a52f49f5840903e2099c066857718ae318c3078b7c84130674014954f15de15dc01482a519e506760ce8b2703e65184b6a41f380522c8a0cec19d18820a9465d419da83a04d20cdd3d52e2504d62bb8b1e812700a43af4033995600a6049819d0bc600a40498135033600cc8858209147200cc2e8933f01fa442c2dc87ab012617240f982110ea622e41b38957105a51e4b7840338f5600cc2bc809a826b178c09a402984de024c0cd8029149a09e4014c02905b21afc23d42d9805204d6b5e8092805304d48c98f0b005232b213cc135232600a42ba426f84f20eb404982d9033609bc2ed43adaa9e04d401496f684f3024cb5e8619026907ce5f88a4c83db0aac5f741d985562b220d6c4d51591038655b807903590326b0496972bdd024e2c585e303e628e42f18093019213c452140c98b72176424940938bc629342ec85e303e603242fb85470f2e024c2f281ed107a4454a378777057a0764070827883b307cc0f6884110ca110c2ec85e903b216d41d684b31511024e2f181f30bee03242a38797012607b2221c4f10ca907b615587cf14b5024e1e485470bca562c2fe80c90da21d64093849501261b2c2fb85d90bc620f488a946f0ede09e4ad581ed08860fe22fec54701921e5c2fb85e30c9d17de2f285470d7e178c51e45e58bca178c52545e58a8e03243cb85db855e17222a3c0330af2) (ReplayFast.packedGroup 6 0x11209fc635226d04d63d387a900a9041e0c48ee0803301d400e83770032045415e82c128d60cac057852b0bce02040bf408780ea006416081c080ff00a45f68c2328423062022c25f0b8e007415e85e1008a06440d482f700fe147c34986aa80ff045c12f801d057a17840d482f700ea04d412f8191003a0af42f081a905ee13ac08b86e10b8e496c2f887230e56011403a807f033605f49368193095e5b6a03fc10704be064400e82bd0bc206a417b84eb022e1b842e3925b0be21c8c3958701008a138403a807f02fa0df4936819303f2021c114923f095e04fc14f870d1eba3c1c7a48679267501fe370869903020a7c9f4807e83371a640c0829f27d2066a083c25f0322007415e85e103520bdc27581170b8e17c492d872b008a138403a813d03fe04d43708699053e18ac0eb807f820e036c22b807e83ff05f41b8926d2c4654220ebc62b0d320a7c0cdc10707c609c2022c117003a0af412f8191008a1b842f085c70be200040cd925b00ea06a417b872b0e46563427580cb07260e5c148806b234246ac20e85b1053e152c292824929c21a620d4c01d057a097c08b85e10b8e526a0aac15515fa1d44582413582aa04d20cdc117003a0af40c880450dc2065c2a581550b0a2bf20cbc1970a2d064608b825f003a0af42f085c7035106060ff8226822f097ca4f811702fa50745fb85c7003a0af42f0925b00ea0424176819109820fe445b88df27ce0194a5e86f50301064612f949f022e05dc1e48bf70b8e007415e85e10f4a496c03a94c9097216c429282ed038e563c04f81910336075c2884227a126422c3cc90ea83ff1d243c890930f3e42320ebc4790a01064603a801d057a097c2f082ed293e045c0bb81c717ee1e941e485c724b6563c04f81d7042a144403a870f003a0af42e3925b08f2468c0c841d780ea007415e825f0bc20bb4a4f811702ee071c5fb87a50792171cac7809f283a52f430181d70a22496a0ebc01d057a171c92d807508f21bd40c8c56f065206061498166822f007415e825f0bc2171c3d2925b00ea2fdca6484b90b621494a4f82ed283a0f2408b83f10ed2085426081c707521c3c0188477076a1e1c0fa81790bae089c07380db1c6a1e7c7214117822e007415e825f0bc20bb41e48191042a2fdc2e3801d057a548492d411784be2fdc2e383c900ea007415e925b03220854260958f013e1784176870f038e045c3d294c9097250740ff91a30aba06042eb81d68493092480741d7844e039c06d8e430f3638f20c8c25f293e045c0bc941d07922fdc2e3801d057a17843d2925b00ea532425c85b10a4a0ff417685f10f6e52f430181d7052e1e1c0fa83010dea064414f80e701b6161471f8e410b9e1c1c6574297a93e171c00e82bd24b62fdc08485e105da0dc437a8511071a0fe420e806d00e60a4c5bb41d784be507400e82bd0bc2171c3d2925b00ea2fdca6484b90b6214943b485f10f6e0f241fe804305da111c12a81ff22b2071c2ae81d6844f001c3bc8b0683af064407380db1c6e38fc7198e3d2392075a0c8c0072b021e5406b8e6883030dc48778b76822f097c2e3801d057a178492d82ed030a089c16f8510808b045c1c794ad298201140c88181266602c42f3427380522fecb028cb884e3118c836425f80ea0e52124c795000d06e60dc81f2844f2fdca64949f0212166c050941d0ba61e940c2855f03ff12341ff848a83df12fc20f41ed80522cc20dcc0292b3104760149592820300a4b534099837203740748e3480eb03ec29e801d057a0f1403a824507b2453ca4394350fbe02bc2f384e7023a026438d915718ba09ac08082e5074d04761ec873122b604748ab88e2823b4abc3ec83a705ba527a04cc6050c1a047203ac0fb0a7a442c00e82bd026617842e3925b013217c409d943d0fae01d428841d983b22f3c3a98b8e83b31d443aa8b92820f430422590ac80eb007415e813b002a004c08384370106166c065807483a70f14219852b04d107160148270827f04fc79280571f9d06b680380e91cdd065e07380db1c85040619583c50326063c14b86b480eb4bb403a40fb878a007415e80fb0bc2171c92d80992206442c19585f1009a04ec0cb8245020201b4035806127ce15bc2b585ad0a4a0c6c8ab81f52c92180433181cd268a1074288829f0fa2152c09fc1d3201d04060cb80fb003a0af42f085c70be2026409d925b02021f6c39181eb027e0a4c03981f4835317c413f87da832f03ec1e285c7032603f400e82bd0bc217c488591030132496c080819704fe1cac19981a9035a01b403093e7083a0cf40e282a3188a309461784a91899074e7e78fed2a4640720e2cc9f18720f4464e41ad803a0af407d8099078a440c88585c70bc217c4080819704fe496c39583330352000439486e1027600548ca83dd0fe6097c11386490b62149438c843b0ade318403a80812d9906a60d483712d9906a689296cc832f03ec08085c7003a0af42f0949a82ab1d543a98b528203007415e80fb01320f142e3832b2216440c8ca925b0bc251843a586d70f4a004c00e82bd0a22126c08384370106073424583f1032d03ee014801d057a04cc08087dd05b2069c0aa964b01f60e3c644909506fa409407580e721c6571476940fb878a1b8408f85a729821aac057924d0c86041c3a080fa82ab00a4099810105b2))))) (q (q (q (ReplayFast.packedGroup 6 0x38651f818903760eec2c38b2d04fa500c57b80fb22162b3c14f80950eda03820c4c0fb03da0a7c29e85e1071903ee07d8b1903122ca41e88b2a831307b40c483bb058e2b920c4cb3303da06ec0c4836322422ca459a83d927f200042df820728ea1eb4b3187510782509426b8c028783500c57b42078b7e4f6405583bb116622ec431820714360acc2cb911527e22c24b298bae86c70d8c0c4c1890faa06ea1b1d419166906ee07d8b1883131c04a1340fba89203ec1e08b3481f7442c201818901f60ac45c540fb83da0f7c07d8363107a44542a58b0927ee06ea2a5c3df0312000414196e286c706240f683df01f600a4000829f12a60d8cb714189800207e40c4854b16120a0c2fd454b83f206240f683df01f600a41a483af053e500c3ba854a831307b41ef80fb00520ebc201829f03122c241a4961118f106262018251056a0a8c0c4440383da0f7c0bf83c1166a100c2fdc2a315c9100e14f8403056a2ccc1e7872d107e22d40d3969d1651100e15a8a990052069c2fd43c1856a2ccc0f6946128910d8e1418b0883770a7c16681bb053e0f3c1b191410b8e0f0400083df003e178459681210a3e100a1b1c363147d17ee1518a708bcb0664014418983122c0c6128b8b17d25184029434d869a31b22ead2b72b7103eea5180fa8a975844660453d8f1250b400342ff8a7a01d400e946b057a02bc2f382fe825f1de41e9834505764454418812f106a1f24189849b0486526226fc3b709bd0fde3e8891684df1754581410187f6040413c826f00521afc1fb82ab221612ca137c3fb04f2152ca508075294201143e9853704de025a2a5c27907f65a7c27744a186223c32124c10f0089040612485e507f61284219854b0bee0d0c0f9819905560404b0882ee8bef0d6c15583a88943174c10f87490941131e1e88032894307cc1fe921b098e527c08780fd03e2252489e872c814f029c1d340c1806603040e0443388760aac18d42498bca10cc1ee83490332043c19983ab0492177c1ee8779094117961fd85e50fa609e22f2c2790bca0fea056c0ad07fd179678583bd27f605342f1c29d093510262ce859f0bc601142db801d022a102408585e50bd3195c29545e58ba209ca2f1c5cd07ee486c08783568bbb4de48ac9339039e08e22edc6052edd17660b492908bab1d4c3aa8cf68b9f1c7c3ec45c982d2498a2dec5bd0b922dcc5e045c98d5e1ab45b445bd967e2dc43598bd68b731b8c29d82488b6f51ac02245b58cb24bca2d3c5a71f2e057c73b45a782c205d472840f78ee603dca1945a586920d5423d43d5879e0f540e041ff875a0a8c0ff44efa9420112106c531041911be7ce815f1d291146237846b08d21144758446f89de11bc22c90b48b4339b40af8f8e8b3705cc0ad8fa08acb167c2b2458f86c61aea2c5c34706b22a0a0e1c1c320f516062e284fc8af7190c10a45798d6a496a250c3cf094115de28f8527024915d62f082e287d711e422043218bea0c842f7412d8ac204b42d8419d8de20fac955416d833a30720b5c16b02ea05b4722416b9ca605ac7b843cb87962b443578b40887310e459f44c582522c52163c7d727f509be1dd86bf0fa609bc2ba954f098909be13782c7053a0b02137c2a104dd15d61dd85d326565c2cb48855f803a17c42f082bc85bf0a9416f4495892a0a7425942df853a0b7a2abc50703890d5e3ee86e109b2409212fc1f304be0d2c1fe425f83e6155c12f835706d2157690e810e84bf097c19e801d022a545415e455786c60d741ad854ba436043a2a3c75306d11206240803f084513c6114937c841b118c4229169092500a6014820c837700a40dd44eb8052583a26cc029191113560148f1e899300a483044c780525652260c029149112ce0148a66895f00a45f1449b80522bba24ac02914f5124e014858e88f700a463844438052324a21dc029191910ce0148c9a885b00a45a7441f80522a9a207c02916a910260148cb287ff00a459e43fd80522c4a1fdc02916b50fde0148a9287bb00a465c43ad8052329a1d4c02917d90dde0148c8286d300a4542435b805231d2199c02919150cbe0148a8c865700a4556431b80522fd2177c02918250bb60148c0e85cb00a45fd42df8052308216ec02914a90b260148b90858f00a45c042c180522dba15fc02915810ab60148b9e852f00a45d4427180522f2a124c02919d9089e0148c94844300a45e241ff8052314a0ebc02918b507060148c3c835300a4552419b80522d1a0c8c029190906260148c7c827f007415e41058dde4582043d6d32245014e029966d010e0f140c4408780a659b41ed9547010e049c09a82c70d71021e364967e80a7093c04e83c5010e06440298162810f093c0828957027e026c043966d0dc6077c1ed8369033600a4106819924922c9c0d48af4833700a44ab813f0136021c106966d0dc6066c0e083ab06aa103a0e0d66d0dc6155c59281a996360884b31419b95ea0ad458141538fb64fe43ec413f87b6077c31f824f013a1b7c1b483c5010e59b430596530fb604fc0a996892aa5054e014863f049e027436f83c5048a06f490b806d0fca0c6c2b985e1055904fe01483c52ca60f6c0ef863f049e027436f8369010e0834122966d027e317413583a7046608c41628153024a44e415641918d92058a0c4c2452cf245220bfc5c7225e) (ReplayFast.packedGroup 6 0xfce08a82ff053d0dde1fd82df29120b02124c17f0229088e75a84491d7d045608a80190446011208ac24902fe04541bb424982fe09221e3c3c70f6e582a1bbc377008a44bca4f8408814b170428f9433014a16c214ec589053a2f941538b82853b0a741508b7085bf0fec16f82af095d0f36003877705790b4e16982b105660a9c5fe4377856205fcb644115822a01121a5c443021e0d2c1e683af06ee1d4c1fb83e507e620fc2d9882b078a4ff44a443f780ea17920e1c777013506be0d7855303850f0e730815f1f110d4eae595a286a3142c1fb407d80fa01ec16e42c7a80605342c3848e8313171c2af40fd891e2b541e18b1f085a03f45a9946109122d4207ec3c3163e123c56a842d08c60ee413e8b0f0ef21eac07e82c724ee17e45758373148a2bf40aa83b303120d4a07ec48f15aa118c07e8019148903f65a883c3163e123c56a8463077209f4587835107862c7c2478ad5085a118c3d583b904fa2c3c9fc82a5221603f45758b391e0216fc57e815528a5123e14e83c3163e2bac21682af08a62d421e1c3c3056a2d421e1c3c316720aac1518ad5034e2baa1e1c48f08c610b424e82ab05462b54575946100a62d4c58783af07862d0a247c3df085a06640bf8a4488c7118c58f82b11579118e2318ad5054e2af2231cabd08c60acc5a84489885a1f54a1a85fe88c710b41dc8abd058e0a84575417d8ade11e42bc410b8faa509a00ec10b02fa4fe400e44578d6a4fb2201cab505662c921dfc3bf1fea112c7f343bf88ae118c7f143a99e36112c78c437d8bc217d42f884792a890dae2f093ad08ea15942b5435f8b82134219ed0ad0896430218dc5e10aca158c2bc42138806123c561410b82fe007600e807f86de0dac022401d803a088c03f837c803b01fc00e817d06fa52841df8409032501fe08582bf067a0bfc1ba82a705820ea408083b30ea601fc45c882d0fda59bc10987a280ff1eac17f954f00fd042e00e82bf08760bfc153831a803b05f41ef85b706be0074897801f0b3e1674111810b0bd1111e223868088cb111c2494411888e1042218c4470861038623280e088cf119c070446388c6038203ec07d01c1120627a80e088df13b4070446d8b0a0382235c4ff01c1118623080e088bf117c070446988d6038222cc45901c1115e22b80e088ab1154070444f889e0382226c44d01c1112e22580e088931124070445188da0382214c46901c1100e33f80e087a7469c20143c3869658421d8c49f0b410d8e122858286c355641b140f78bc203da1afc3df00890d1e2e5848880af015c2da40f98ac203e21a2c63909010cfe21483c286471b54191431586be0d541a48b8686270d1c2c58a528613171c936803b22590aee2d2833e8537442c014424388a211ba097c12f04863c441838f4284870c24250412f986a3cda08bc51f0e0a49bc09b8118819307c41fe811705fe05341d8812f0191045e3f087dd0e020d82064c3fd03e20d1415d88291166090c064859517e209e408b83c90ba6553c0c9842d01fa593a121c5df0335032645983fd03e220e412180c909820a6c3d594050fba553c216429b82021c043f082ff01f70abc0a640c987fa1de41e9834505761f2c46388330626074418a8829029e12f407d84eb02021d54380858d085a1f8407080c907fe066c010829b07b2591a097c3d30ef24454a2f812e897b1de43d5875307661f7407d85910b321ec409788b288b709141dc83d9074d0cee19d85b08873122c1e8850526d509b61368ab087971b945e1407b80f60382176c02905da442c1578a3485db00a4885845b149509861e584388447053411183752c2e178a111c1152aae0aa41088408837f088c2f741a19f3e057c74b4099a45a496a025d1a108e219cc13096d9009606fc1768099097a130c039809d0176068492944bd8052006491f42238ce601cc2f09186813319cc13091a108e2026406cc0e70d4902663398261234211c404c8e3b01b61a9204cc1bf0446012c3398261234211c404c80d901ba1e8471e44b784ca1b6a176d1a108e206fc111867304c212f417684b709ae026225bc2ed234211c40df82230ce6098423780e91ca6056c25b44d7801e052a176d1a108e219cc13084d702ea0bb226bc1730d490bb625e817305d912f68d084710ce60984b6c40df81be5bd2176c1bf044619cc130814b02c20bb225bc1bf044619cc1308e6085db003c727416b875a0aac176415182a205840b5441d81c215a48b0841c893f05c40ad8e58891f19ec07044898eb255a2228c17508a1117622e848f01c111460b08e5688434c0c2bd8420885317141544407837a46dc95b84b7237908ce1198696880714fc973828e87db10a407042c1855e0acc16040e59de2039484340df81d2037c7774365a5a6575499943618f5604021a7c3ed06ca0d841a78a8687db163c81643698efa03740728ed6867f0cbc19f836887a3123422880e08783122442580e0873b107407042a98f560e7408087012942043c3d2921d293e0f041ec849f05c244d415443c1821e43443d582a502010e76a50810f27be48721c6c40701c1029605284bc86c745bc02242a9853e126c0a68f0105520afa14fc29d0299081e4ab81ed857e0a9c0a641bb8b1a03820c4c59101f70f4c1ce40e181f617440dd83bb03da0624070801d07da524c04d884324b5)) (q (ReplayFast.packedGroup 6 0x66a084c1090a16043c0f841098a161c043a98100818303040f683d909cd03fe285810f06b61c04080875307e6141c014843b06860eb42df87ab081209cca2983c527f900ce283850b00660082060c49b05420afa019c0330e4614da019c7230e3a141c28584e101821b8c1f9802901fe07fc1ea803303320a8c08783f503ae0eac09740ff87e600a490d810f28ee097c37180ff06660f741d585b881ff1eac0f983af05560ac429d822100a60bba060c6e30a0e142c1f980290e02040408480ff07660304113843b033204be1aa853a8183142c2838701020204241f9802901fe04641a187ab06fe5732019c0330182504208cc3f3243903fe380810101fe038a084c50b020f0fcc2ae40ff8dc60d6c0c8819906920ebc29d40e3887611ec0cc810e81bf0f6c122948481b3038c06c80df0a16041206fc249243a04bc06f824909aa0424a3f8e6101fe01ac7e18205057d03fe06f824909aa043c084947f020e398426481b9048a03640718119005201e418b8297055a0b2413882b501fe12a40804119ace2141c16c41098372092426a8009078a02d4af5810681bf092490e812f0992092426a80d901c609d478b80d701a639847709535090656d401c95e71faa3f647c4937d009a19442a98fc308624a04b6240d98492036426a80df243a04bc78b80e581ba3f5a06fc0e50492037c131815c81cb092406c855d06f5037e12480d909aa5a8ca3f80df2d5604ba06cc24901b2042408c95e701c9046612483830231052e0bc85550aa23c3a08cc0d900c2042400f8249069e0762084c0d90492038c2f081c3020a0d4408c92f9069e0da4af380630cba019c2b7810903ea56dc1019084823304142f080d90492052caf3854d02320e5c970414b80c2018c0f5806703e9046608280e301b20924046803f29721bc408c96a30525046612480d92bce070c1a78119051a0da208cc0d904920d4a06cc249039e0e0c06c81190486052c00796d8839f073c2f0824900520bdc28e41cf84920e0c08c801f04920d3c0e7415d869e04640ae8fd683b31e243bb8f4301ba421a0e7c7890eee421a072c249069e0e0c00f87890eee0392084c249069e0e0c084811882f33d442a98f10825f0fcc087837a8233046427096d882330464270849701b1046607480eb069e3982084c0dd01d6042408c80eb09c2599a08cc2631e2d038e08481192d8604bc014807b01c605e40e1c109070505e60ae8e6081c704241c1810502f25b0c084812f005201ec08c8e6101b638d407181992d8e032c55a8b07242e091414083c500d6394c66a8e830e4e1fd4188955526823a6a0bcc50f025f04bc88581b882bb039c0758e94826f3f5c0748e60825f04241c1812f05a65b0c08c80bb020e038e07380e31c5904beb6381190a125b0c08483830176037a08dc313062a0c4c08d8b9506862e2208dc35906990466084809481b3036408bc6a501b603ac71d40d980ee0362084c3f3005a05fa082c403056a0ac456140c59cca112c73140479ebe56dc79f402d8032045c06d80e707e6553c1dd93f927b206242e394a3027e042403a80cf0fae1f540ec85e1053a1b841ec83e9003a05e468d8e430fe656348e282850be6097425f8e8b1d9a01343a78ea92a463b0a00cc3f300324fe49ec813f0212044c04e861a803300641bc802d045a061403792b52afd00b600c83f306f217e408b80db07764fe4a51811300ea453ca528237011605dc082812f162a0abc1528bd8803300641bc8047047e022c01683f3012e17e406283d91e02453c1cb82910bba0a3a062c379008e08fc0458081005a046c0de83f3012e1f5408b80eb01b605740c180c501963d7c3c485612b6e178409b811906bd03160c090851e7e1e242b085eb0bda1c24062415d86f2046c08b80db298a032c79f404782360de41f98225030a061c03780470776528c03a914f02ba073a08dc379256a0fcc1bc80970faa5574ad081c32da605a48a283b7023656fa0e1c3790301045e1f9826f06ee045c1bc81c307ee001a0e1c379012e17e43c486ef0bc2106c0fb81c3088a0414331808b2202061462480f30ac2032c02380250d4a38ac2f692e883870de43c4841b03ee1bbcaae823f005a022c0e1842326120efa0e1d1931016073a08bc3f306ee0de404b87d5022e001c3c486ef2b6e1cf496885e1249e170492e851f18c2198c08d96eb0a8a101c11c411787e60ddc1bc80970faa17e4137876f03860bd41e68399076e045c37043cd86f2106c2f080970faa17e41f4839f022e1b84b6995a1036e1914a628763220214948d48568822f17843b9925d022e460c11f808b0a210bd61bc80970faa17e420d82f50ee646cc92e42f58dc25b4c043919d0116440417a823686ef09bc1f9842d000e12241e68575091e124c1bb961b07ed124e1f9857506ea007437081d90c410f3621683cc891f09bc24491930539122624483f2885b0fcc21684898fae0622216c26f07e60a743c486ef18d615d48c9917d085a1a641ba83e703b24092216c29d077245141f481d9003a18821fbc7910f323f721bbc0070f321fea137c3f307b2523c8a2954f07764fe49ec813f08a6044c8b280750dc2453c06785e1003a0ddc0ecc1d9056609ba1bbce6f0a2e48fc12a84bf01c23fb217fc11505fe0dda1f9c3f3022a0fdc153849b29120afa1fbc2ff0299) (q (ReplayFast.packedGroup 6 0x39ec81d8e92818b03140d2c0e108b23f8a0b6c16d08b20384850416d9d6e112c7564117822e3aa42258eb4822f1164070909e804f0744344868b000618ec31c86350c02009c01581d1046e11040fc911d022e3ca47a98f651e5e3da47a282590e0e0f8cb9741178a2a14442e180ee8057180434580030c7608dc22086890a2a144431c85eb022e0ea4015808100c605b495486ef03ea052c15e416d8d1249240b3d10b02b70ad4161402b8d121a2c28a8117000618ec11b8511223a0a4c01583bb0d1609f400c8364805700ac0b34117800618ec11b86890d16145428885c30c7218d4077c061242e46ac267402b8b021f6a013c02701b602fc001863b0d121a2c31c863703f20fdc00386ef0bb6447418180ef034a094c40b8707236a3fac5d18fba804f036c05f86010d160744001863b046e110434486390c6a009c0159159052500ae1578252804f3fa47fb86fd1f71000e31a82350006009c06b80db1cd5009e00180db0006035c01382350c7618dc30f81f91cba05b47374003804e045c0019381046a18ec31a86370c3e07e401580e7032e38cc0b68e3e8057045c0019381046a38c434580e1004f045c00193810c72009c015413188da03f2015c11700064e0411a86391c6e036c731402781ce14d2001c0030c7206ac11a8e9f0d161a2431a863b03b2426c0fc903300562ec440486fb0ee2447484e40038d161a2431b86350c7218ec0d581d9046a187c0fc81e91cf23aa4752825903d6398c0fb81ff0262205c8da863123c606c47258027059a49140018e5502b60bb2098c05f27ae49d413a8f411d4d000e32f805f06fe0c0c0ed8817103646d4403863123c6392c0138003248a39540ad813083ff18e411a81ab03d218dc75483710dde1e4475541f78c6e18e40f584bb03d206ac11a8ea90c0a18043c887851d5507ae31a8639046a06ac0f48ea50d161a241fd8707223a3a9a0f4c68b08b10766115904b046a116474241ab8d16038411a863b0c6a18dc30f81f9035639ec75a8eb302db00dc5d18811109e14bc0b6841283571a2c225416d8d16045c3448304822f18ec0e182350c7206ac73e822b0c6a18dc344868b0c3e07e40f481eb03b207dc75d8bb10a5e20444278413093a05b41fd870705fe3af40149201022d07de07081eb83d24294750904d1762202437d8771214e480406b8f4683d307a47508459212d07a6070844b1d5d073e0e790a4837306e485341d981c23afa08bc07b022d05b624e822b046a070c31d86890d1607e42888e7d02da0944a9288090df6171c0f4911d03b107a692d843c83b307647578e87269a3af20ecc44f03721dc4828416d8c7612742888e7d0c7218d431b860103b20fc424e8511071a07a412c849d0a2210040b684bb057a04fc1f6802900f63aba0f4c3012352588c43641d99d76073c18080d71ea9075e2f68338839f185485b41c38d121a2c0e181cf09022cfa0e7c1cf0d16070c344846f0c6a18e431d80eb1fd2075c60a82591f61075e31a863909c202ec26541cf8c6a18e4270868903861a2c23784cb0c761804230844901ba03ac0eb81cf03b211047fb41d988c239aa0ebcfb308820c0471941cf84b202ec60a41c38d1611aa0e0c1c30382118422f8e96838741a474a846720fd0706748845120d506e622784612171068e0d190bb1d7e113c85440a7814e16c20d5ce7d296a00dc75041a38346427c22a8ea88347118411140ed8b7a03b20cdc44d202505ae2ce859f02d506662278e9c82d70c9c2b440b78422043c17283dd0bee1f743a990252036096c35982591dd205ac7e080b7295d055ea3b815703321f4c1ca419982ae064607d83fa831f055ca3b82df095e1f4c15581c082af237c1e487ab02ae1c040808bf7015e126c0b1c93d0c8a058a0abc93909360fec122916b28ee0f2446f80b5015e0aa41e380750f2e00a40f883ff031e0d740ab418f8ede1ddc3bc840f07fa0db40d186df066d055e24d82450e920aa40f887a50e02024c09c845b078e09ac15c819b0356177c8a988c5118e232441588330fde0b6c16b84ad02ae0e1c44283fc82f3468c08440c987760f641fe93fb0192130425e81f1280605762c380fc81934514064414d9d82113c85e414185da1302097c29b09660eec24a9653054e0b72086c24507b60a0c251410987b209141dc9235061e589cb51914904d20ba412640ff87264b02071c0210a1d030696488208067131c1d64021804200cc28580e327be255c06040e38a16141c010810700660fcc05680e30372136ca59839704960d8cb5180c7247e1734291818e81c70f6c1e2824503d102b624d82a303e5008601985070a160fcc3808101015a038c90e802107b20bec8b1918d2c4a0502071c5070a1602b401983f30e020404010921d01fe0bea056c50b015a0a8c24d850b015a0f7c38081010a0e038c1a5816a81c7142c08781f10a16043c1f980ad0576038c380810d0201038e28580ad07be043c1f982bb0e0204042838029088610cc07185bf078a0424aa981ab0ea60ebc3d888b9117e20b43f882d707160f92084c3df01c61c0408086a7079e0be207fc3d902f2139a056c1090a161c04080850709c204bc07f83ff029a124405687b481ff142c01980ff02ba142c01981790a0e00820bcc3bb07b20c3c1229627009e45ac394935682bb043c060412f8a16) (ReplayFast.packedGroup 6 0x2c604e83bb10e64d7c8b88023005602c2055c15f015502c605880a70dc2030c062843700f61302062d6a10add029e2bb8077014e065c3f381252bf212fc07381ac814f1364af7807b0a8e0caa04ec3f3004701dc01182ed012e00b204dc6e10972563c36e8511013e1cc42d883a3037a029c2b48477086a11c432481348047171c03d809b04ba09fc2f0809d00f2053c9ec93f9008200ac06b802301b645948cc924507b205c4b1180cd02ea3f6c06285870345035e03d814f0a3e003c921815f0156466400987052c463174096402380f6026c2e385e10be20f9c12e827f013a053c9ec93f9008201dc1dd80c705e20b84053802323fe0d8cb1383a7241216b42b4402380ee032c0cb81710045029e37781cd026a1e1c3a180a6818f4914092857701ea15b42ad80a681370274015809a815705c406b8f088137026c3c4877701ce001a04ec07b00f24f6405585c70056474c1b68ac5157615f404d827f04ba2b0c27d8ab8801f0274063800f0b2503be2be82bc81b705c403b81750785025e09f836f2561017615f81ed05660a841fd80ef093500ae1dd80f10f560fbc1eb802b01261c04080402b81e206241dd83ef07b2032c1eb80972b1200ac2e987c1293e53145fb82e30bea1784a4e82bd028e588c3c480fb087e036a015c0f128ee174c02e8f0b0daa1b049ec8075085e00ac04b948f2b120f5c06582e3021617d42f082bd028e03ee1c0878901b611e423b957081b7140c06d814a81e303ec0788127048a1e9422d87d504ea055c36a83d90fa6527c5fb916501ea14ac289810902f25214036866107a1049e3ea87d30321009631f81e1004903ee3ea87d307f603c413a815701f648d4a74895a81e31f543e9820881ab0354365815704ea047206ac3c90f561c040808bf70ba6071cac7809f023a09d40ab86c507b614cc07881272ca100ce5fb85d30792442c0578139043e058c06a818f054600ca09cc5d30fc20172059d17126be21cc05880f3248a009409d813e8103149c411407f80fe020405987db008a04f40c2817d01164dbc95440b386de1f6a040c7d900ff024c2fa8045012604f403f84771046167c9f6407f819a024c0658045027a0df422b8185076a0c940598267156101161f9816b027205fc09e85e10bda01fc0cd862b2866208ca51852701fa01141b0891b03de14440cf83f90102084c0aa833c83470f2c5e6419f8d2e0dc4001819e82d705ac89c83f282d704e40c48515285e038209cc16b0bea05fc1c7813902d650ba0cfc1990b761a3a0b5c16b027a067c2b781a307a21e0c0bf851f286616742a18639076a1a520b5c13d033e15bc0d183d1033206141b7816b24b603820d4d073068a419a0d1c1a307ae066c8b241a3834613bc3ee41a3827a0c6a0cfc13d00fe18ac0cdc371003901fe09e807f0309066634b800322c105fe1f98249292605fc1f994a30dc104e6070813882ff49742f0813d06de5c6c93781850cde0faa0b6c7dd1ce505363ee95cd1ffe08d40cd4117a0fa066483740fd8faa05fa03ad4a300e903be0d380e281c3041c0f98045243a0d5c022949f2d2a0354151815681ab0f242e986cb1449029e053833a818b0edc1b99113036e5c349389406817f0fcc05f94030052161c23140bf821e4e4c88580bf05820fea05fd21d27be500c3808101058e12cc20f832f03524fd4ad4405f812a01f473040578042144a015c641096d009e34b868f0007000c0e1863b0c7218d431b86890d16009c73e802b00ae08b48d081a3039e02fc168911d00be1c1c581833f2e1a444c3ed405f83723af202bc63b0386009c73e80030c7218d431b86890d1618040fc80c52102429486b9059006e4e2440486fb00be11041808f5522b2015a02fc0030386009c31a80c5210218dc86b863b1cfa07e431c90a5006e4e2440486fb20b21a2485b805f27ae49d406a405780ae038475e40c58c76070c0138e7d000618e431a86370d121a2c300861f046e11048ac80c504ea032c13b40c583f2096406288090df603bc82293d720e103be0fc8259018a203444c88090df603bc9eb9097217642e416880570e0e229c95d8f4b16063bd424e895d2bb903be826844b20a1031606281b12e4641a206ac2751e824352015c1c3004e18e4345802b045a46840a690aa8057009c00181c30d121a2c0fc802a818b00dca9283412712096486b40bfa0d241c42278e94805718ec73e86390c6e187c855905d22da00dc0da88090df618dc871863521b618ec73e819f0c02187c88e90df0cb21a6c02b850d1eb61cec18090e5217a5ce437740278c721a2c01380bf0056031406a91a102d903567478f3901aa3f4a062c02b017e009c1168f3901b63f4a015c0bf004e1a2c3448511093a1454001863b0c7218dc300861f018a08b4220802b01b63f1c2258fc4818b07e407780c5087a12ec08b8e851d1614bc07e411781c23ccc06a8fc4818b03140d58f3301aa3a12077c1f9234203140d580e7096902fe300868b060202fc34486390c6a076407781db018a045c0738e9e822f1a2c31b86390c020c0405f81d90d1218d400180ef03b6045c22c81d083b708b401540ef8a2214542e190a101de116475641d98c021a2c18080270d12144424e80030c7618e431b861f03f2112c0d5822d20861e7c82a41ab81c206ac08b41d18f3e3a420d5c44b0a5e)))) (q (q (ReplayFast.packedGroup 6 0x44000807500ee554c117806080ef00ccb44892d0e3617d2036c033078a0154008800100ea0decaf5806700c101ae033935480c3087403440558066004402a80750b8e178402b803b0aee15ac252925a80af00cc1e2944c80ab00cc03a83c50b8e1fdcaf140318066004403a803100aa578c079949e80ab00cc3cb806100d617840a4807500aa072cb95850080ab00cc0a4808500ae5c6c23a843500a9015e01985e10f4a01d42e3805680d700cc0a480752b6a0234033860b10450186019807500020dfc10e879700525184027c01f0f12051c3bb8fa309ca0ad42624031806600c403a801100020dfc10e879700520f143d285c700d21784027806109fa18fc11b806b00da1dcc28f86630b621e1c968817b068e14a410a814300260c8a036c0330bc201d41e2924525c2099446f96490dd501ae01985e101020544a19812480d3007c0a38789035d0186019946100ea171c02784fd18d6028c3b98256809f00cc2f087a500ea171c02f828b0ee65c6c0968013224d00c60198075002200041bf87970052518412885c70062013c1458eeb082e11c411f93b1042e496c1bf821d003e051c3c4852d00c206843299048809f00cc0188075002200041bf821d0f2e00a4128804f0c961804332866f086a08fc00f814700c3054429081a10b4e1ddc3138fa31d364124094879280ab00cc3d280750b8e178421b805500af1b5c00d8674809f00cc0188075002200041bf821d0f2e00a43d285c7009e178421b80550dae006cb484055806617843d285c709ba147c1a394c70b62015424c80c2809f00cc03a8147004900c60198075002200041bf821d0f2e518402780610062015a030c033009e01d41bf821d28c2199402bc5110381013e01983c50516047c21040118066013c27b80750022093c2589691006613dc31f824f2cda1e5c1e294610f4a09141ed853300ae0f4c945833700d605940199461078a171c030954900d206540c9851104ca10e446f406b84621984255406980660f0424684208023013ca64803300ea0044a4f804f80660f142e3804f0325017e245839c80bb036c01281730139014e8ca8032809f014c019804f016a465202bc0330bc20292027c03300ea00460008385002100961e180db2e41004601983c50b8e0654057824507b614cc03a8291051e004419b833107460b1408681b300da03dc97e400180660f1412293f907b2114c8a8910b291e00044ab80252cd6456489b8a6d04d500960198453078a0f64a47910b048a00044ab860727b202d4057915100ea0bb49fc84f103ce0c7460480c3001f05540ac8d9e800300cc1ec948f27b202d4057915127f201d41e282450702008c00084f12262009406191af048e055468d40018066442c9fc807505da4f644ad830f0d4203bc01980750b8e178430585b1001e000200bc7bf0436005a026c79d26b1010e253842b0f6500ce019849b006604cc14f40338066015c015827507b2024c02187e72d460fcc0609217009a0184036806b00d2013c02f830312ae017403b80eb03e209e43a98ebe80ef00cc02b8e651cbe393c733865f03ba207442d93bc80bf00cc03b870100bd013e019807707b2024c380804f00bf0324080404f806600ac37085cd267e15044ab805d08ba121c2e4404387e601dc019853707b2024c1dd920f00860adc4ad804f0701010e019802b04f2081c064403380ee038412f8115020e04642e680330086017c1bf822900f602140338061015a037c0c680ff0fba05347f880b70512065203dc0430066017c1148115020e0dfc03b80e100f60c5c90b811d0b9a03fc9ee84e3032501ee03b811500660384038808f004217345fb910923ba46ac13c91d905f501c6005800900720c3202fc0430066017c04280770042046412f80711e2e485cb33407184be046403b805f0042039202fc25f0232017c7eb8033022a046412f854901ba3c5a02fc25f023201dc03e95cd22160352021c1f305620afa019c1150232041c12f807700660e1402f8021026d00ce08a8119020e130412f804300f639841bf816d00ee00cc06a404380e2045408380770e02008434696d9015654dc05887ab008600cc08040b1ab8201da055c24104760dfc0ef81e5248101c603881150232130403b807b00421a92038c115020e097c08c8e6106fe01dc352807101aa047405b871d296501c608c80710d49029e1dd954f0165024e88980be80ef024c03b87e0813b393c0b083c2812f033436e82610616385203cc177192d015e02b813f0046130403c8097057d014e8858052812f255c0118057027e130403d802b01d2051c27581c50f120d9c0108fa880ef00ac3ec4071a21601f202bc057004601dc0388097025d01c602b80790046255c15f4057804600ac03883f300ad01f6071851280af01dc014807b00ae01f404e80cb286a454408496d9242e10dc2e783d0813b01ec02b807702e21a9203ec02900f6015c01480772db25c2cb118143242e02aa038c02300ee00ac1dd910b22e24d7c439809d016246640378071018a02cc03e8381014e52bc2a0823b038a1a3407381a480fb0eec058910b013a4d7c06280b3233201c40378873004601dc01580d700fa10542ab848681af01dca5540c58046043c05f837302e20312058c09d2216008c06b80b106e602fa06bc02301b603168b283d90929) (q (ReplayFast.packedGroup 6 0x16005801d0a9e053c0488479090600140bb8033007e42647fa8f850a6200d4232886f22f21ffc2088633006e40dc85882cd020500fe0a7854f003a002c0bb87a10067419c839820d1efd0016048848308f200740c18005278600cc0559072806f00dc84c862f218100de3128623213d00ce3d08064800b02442418479003a4cbc0058091006e00cc30080a508f215bc0108013003a00143d0904304021e6c83c929520ea4b4482186531f36187c181925f22b21bec83b888d007d00ce23c80330112025c2d680a50ade00740c18021005e01bc24180130cd64dbc125832900a219243de86dd130e1f6a028c2f30f7100fe3818446800b024423c801d0042120c2a7814f20e63e9c01f805120a6016c1838005218e075432c82751e8242fa002c0051035014623c801d090641cc05280330112025c2d6856f0306002c009866b26de0cb412583290f3e430417387b8807f11e400e8483041e41ca01bc4790066022404b85250b5a15bc010800b0906004c00e803f00a242648398fa70c6600dc02e90530cd64dbc196824b25e201963cf90c080bb07f402d830700ba431c0ea865904ea033485f405d902e46d40da9389059a1da48604051814a11e42b7800b002600743d0879b20f202a48be403f88f2120c00e932e802700bc01280430a3e1974349934f00f20242005c02f0016010c32e93ac801700fc005864700ba01ea005c345002600fc00e8051206e40bc0518045001602442f380651f3240ac1058066814700bc009834500a240dc03787e90f3640e2028c02f0026101400e80510352028c03787e901571e6c83c40a3880a004c00e81a91faa00fcade84291e7641c40f780d11dd901461a28013007e1e840288045001602442f380651f4e414c0fe8067860e2aca028c7a1068a00bc009801d010611fc03780a300ee1fa40bb813d00a20bf48608f8520a60b3c0fe9734802700fc03384750121002e00580130121009e0178027033202e2040c02703321062019c081006502a607e803280eb01d401940a586fa00ca051c36b006502760c4803281335c6c0194097904600ca049c25d0065023e1848032811b033c01940858aea00ca03ed233006501ee04c803280ef15940194073a91600ca037c255006501b63b9803280d70c7c0194069897600ca030d3f900650176ba4803280af528c0194055a4b600ca029d4170065013e9ec8032809749b40194043a4ba00ca018c767006500be2f08032804b170401940238fae00ca00dc509006500562e3803280231714019400f8e9a00ca004c0330b5a1e942d185a90b5e17c430481d700420024ac6809700660e7c2d785ad0b52168c2f881d700421ea41d287a7051e0a548ac840c801300cc00785a30b5216bc2d685f103ae008430487a50022002462e96890211004601985a30b5e16b42d485f103ae00843d287db0066168c2d485af0b5a17c40eb8193032a0104065802100ea003c30481bd074a0e7c3d2826b05aa490cabe801106e6255c92280c701f60af2008c033019601d40148251002209b43d78d49005e353a008c03300ea008c239937d0085003e1cf9165001300cc3d285a90b4617c42d785ad03ae00843ed4003ac5e1462000c0330b8e0f140c9803300120044001800100ea0e1400792cd023601a2007c3c5048a003c1ed91af002a0092007c033002201d40008385001200540a283c52bd6000c1d187a5073e5ea400d8335015e02ec05a92ab018600a4a14800e804b14ac0294015806601d400080110006079c08d837b00e601a4004c033078a171c0c98033000601d400a800900e601bc2bb8822802b00cc00a84e8803709141d381bd2371005601980110006000403a83c5001a0054b0a852701ea0444079801b25560f6c08681bd2e7a0c9401291b8803700cc2f086710ce615ca008c033000607840ef8075002200c40278c6100aa466429281e325a218fc411801b03a6049402584ba803700cc00181df002200c40278c610f4e184c2f081a70b8e006a02ac0330f4e184c2f081a7078a171c970801b0a55013e0198031000607840ef863f00ea0f142e38193006617848cc806c806300cc001801103be01d40a381a7005218fc00085c700620dfc02e40318066077c0f084f1011e142c0df8060804b00cc03a80bb00ba00a2008c033000607840ef863f000201d41e28245043a0dfc008806b004a16ac2d683a7050e02a4293804e804b00cc00183c503be00040f0806b00621e242f080750b8e0094b0c856a804b00cc00181df0f121784000806b00ea0dfc10e863f0ace0c840198075094a0092018c03300ea0dfc10e83c50b8e586401988e3009d004601980750006078431f83c5048a0e6c1d183e100ad000e01980750536000c008800101b1000e0198075002200041bf8055006208fc03b868d0006054c3c64003806601dc03a801100020dfc02a823f000618fc10e803100f611dc012847d028e49142f085770ad2493c25d407b806601d4008800106fe015411f80770d1a00c492a4077806601d4008800106fe015410e805700ee01ec2bf82930db2009203dce9d08d2422203bc033000201540088075043a0dfc02b823f000608dc31f8025028e1b64a0f85e1080e15dc20e82930e3e045a036c5770ad901ae0198075053501560198055078a171c0ca95fd052601ac036910b0062) (ReplayFast.packedGroup 5 0xca00dc03d003600b403581ba807b0574a018043000200f200cc01f007e0ec2003c0070031007600e82328093001c0964047803a021a021c01d0bad00fe00e830a807b00743744035800e01ca019c01d164900c600385b0803f0074066401b803a2c745938b2500362c6a006c00b001a05ba00dc6e50bbe124400d84cc802f0074003801506c6018402783bb07b20fa4b138041235e0e9c175915b22b2474409280010eca5ab416585392c4601a4af5801f0632005a017c007006100b600e87da803f08f402f400d80e2003200ec0070039006e06984fa800f006c003857d0005006e01782bc800f00bc09f802f003e15f40168007003600a42798484805b00bc016801e800f00bc00f8007005b15f451e4007843200bc00f8777000e1e2494581050bae59b4374402788f20152012c0f110ed008e0778002803b006c03e4019804a147c01e401787b6461c8c483d30742134a009c39100c1000e00181408017000c1244005876e1752001c13f00ae001401180030102009c03b80a70a21000e00280850016009402b80430a3e11dc23e8003001e1cf4034400b800a008c00e801300160dbc1ba8093010a00bc00a804f077600fc04e807507ce026a009c11300c1002e0028023003a061c0898005002e198c3338023010a024c005804d003a00d403a8f630025005e03a80050016008c348863b0c0a00740c2813d033a0214049804d006a1e1c009c01701d9002e0118093010a002c03a86dc801701d40028023012600740c3800b0a4a19340278023008202f40c581fb229e0332005c08d000a008c00e8187009600bc0278041097204aa002c013005a0eec03a80150066563c027809f2c4601840bb958d003215c402b8085000a012c017808b001609ec3f983d909f209b4023400b810a008c03f813d001500160028427005e009402b851f262202640bb840a805b01241b7802c8093015c0248185030e012c042802f0dc2013c01f8075022612e409580f90301012602481850276061c07985f2809353040c2813d030e4dac0c0856124b2012437784248097168c0048054804315f400f40098732002200dc0210046006c0dd80288047027401182488023004402a4039802a01841dd8523024500d6b1b91c306ea00d2006c00d0072023a022c01100b100fe046813e806f00bc012872e806b44a4b694033805e01bc009400b8116020c005948704f5002ea438005084e0f640059116803b022c0028427005e120c03b856b0ad204f4635401986f20072009c249008a00b2005c1c9012d0016002808b008a0064124400580160014046400b8016004c0418130800b001401d80390095))) (q (ReplayFast.packedGroup 3 0x255c377401b80020034012815c801b000401a80f100020044007800d029e001c39e816912ae1e1a008c00f00221764009c02b00010046000800f0f121cf4971801312850036a5e800c801f00040118005001e01b423c802e801f003c00280110ade1ad401340118002053c031919900c1003e00083d7001e4444370400f800a000402980f1002218f423c800f0e7e26f43b4400d8dc2180c1de80f1008900160a78001000a00dc0114005829e0254000802b009e00e400691131e020a641b9839b000a006c1df803f003e166a00dc01d008e5c32000c03d0066059c01e8b1b003605740108389005a00042ac402d82b6) (q (ReplayFast.packedGroup 2 0x5401a80f1000a024c02a80090062005c05080190dbe0124922941f00d900160ae802f000a001c000847f00d2008a003c001029e003c008800d0036001c009851b00764df401589432b6d004e0a780110036001c007800d0002004c8be864509be56da00dc00d0002006c09080608037006c000800f22fa) (ReplayFast.packedGroup 1 0x40018005001628f2002c0010556002c014910b1469000e001800180020184002812102b900160dd814f01de000402780410aee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36683 : (runProg 6 (evenMask 217) (s36683,get4 s36683 0) p36683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7462 u80 80),(R u1 Z3 1)⟩,⟨Z993,Z4595,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6612,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z175,Z3761,Z7707,Z175⟩,⟨Z1186,Z4979,Z1186,Z1186⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨Z2651,(R Z6805 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4196 u15 15) u79 79),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1359,(R (R Z5242 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u8 Z2050 8),Z5960,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,Z7029,Z2840,Z2840⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4336,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1463 u124 124),Z5335,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6272,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3041,(R Z7247 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R (R Z7485 u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z1009,Z4660,Z1009,Z1009⟩,⟨Z1761,Z5499,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R Z6700 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7740 u64 64),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5027,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6840,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4220 u15 15) u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1393,(R (R Z5262 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u109 Z2115 109),Z6036,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,(R Z7077 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4386,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5363,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z6341 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7349,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7565 u64 64),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R (R Z4928 u15 15) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1814 u103 103),Z5540,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z6744,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3880,Z7784,(R u8 Z310 8)⟩,⟨(R u93 Z1286 93),(R (R Z5203 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R Z5761 u103 103),Z1966,Z1966⟩,⟨Z2769,(R Z6862 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z558,(R (R Z4247 u15 15) u79 79),Z558,Z558⟩,⟨Z1415,(R (R Z5283 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2182,(R Z6112 u80 80),Z2182,Z2182⟩,⟨(R u113 Z2928 113),Z7125,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z926,Z4454,Z926,Z926⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5388,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2356 109),Z6420,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,(R (R Z7410 u64 64) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7625,(R u65 Z115 65)⟩,⟨Z1128,(R Z4958 u103 103),Z1128,Z1128⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6782 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4078,Z7815,(R u8 Z366 8)⟩,⟨Z1336,(R (R Z5223 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨Z2786,(R Z6935 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u44 Z575 44),Z4286,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u60 Z1431 60),Z5313,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6192,Z2231,Z2231⟩,⟨Z2991,Z7163,Z2991,Z2991⟩⟩,⟨⟨Z968,Z4538,Z968,Z968⟩,⟨(R u24 Z1620 24),Z5425,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7466 u80 80),(R u65 Z19 65)⟩,⟨Z997,Z4607,Z997,Z997⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R Z6628 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3765,(R Z7711 u64 64),Z182⟩,⟨Z1192,Z4995,Z1192,Z1192⟩,⟨Z1867,Z5633,Z1867,Z1867⟩,⟨Z2667,Z6812,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4202 u15 15) u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1369,(R (R Z5248 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2070,Z5976,Z2070,Z2070⟩,⟨Z2846,(R Z7053 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4350,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),Z5341,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6288,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7296 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z7490,(R u1 Z37 1)⟩,⟨Z1023,Z4679,Z1023,Z1023⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6713,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3854,Z7745,(R Z244 u77 77)⟩,⟨(R u24 Z1214 24),Z5038,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1941,(R Z5726 u103 103),Z1941,Z1941⟩,⟨Z2736,Z6845,Z2736,Z2736⟩⟩,⟨⟨Z522,(R (R Z4226 u15 15) u79 79),Z522,Z522⟩,⟨Z1401,(R (R Z5268 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 Z2128 109),Z6052,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2880,(R (R Z7081 u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4406,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7375,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7586,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R Z4932 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5546,Z1819,Z1819⟩,⟨Z2574,Z6753,Z2574,Z2574⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R Z7790 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨Z2773,Z6876,Z2773,Z2773⟩⟩,⟨⟨Z562,Z4262,Z562,Z562⟩,⟨Z1419,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1419,Z1419⟩,⟨(R Z2186 u108 108),Z6132,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩,⟨⟨Z931,Z4492,Z931,Z931⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5397,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2360 109),Z6440,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7415 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,Z7689,(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4962,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z1835 44),Z5577,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),(R Z6787 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4088,(R Z7839 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1344,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1344,Z1344⟩,⟨(R u8 Z2034 8),(R Z5824 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2801 63),(R (R Z6945 u64 64) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z579,Z4306,Z579,Z579⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7169 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z980,Z4554,Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),Z5433,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2459 u64 64),Z6556,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3320,(R Z7448 u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7477 u80 80),(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),Z4616,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6668,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3795,Z7725,(R Z190 u72 72)⟩,⟨(R Z1196 u88 88),(R Z5004 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1873 45),Z5668,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2676 u124 124),Z6829,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4210 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1380,(R (R Z5252 u15 15) u79 79),Z1380,Z1380⟩,⟨(R (R Z2079 u72 72) u103 103),Z5996,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2853 24),Z7066,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4362,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5347,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),(R Z6308 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7304 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7516,(R u1 Z42 1)⟩,⟨Z1030,Z4716,Z1030,Z1030⟩,⟨Z1789,(R Z5524 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z6733 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3868,Z7761,(R u78 Z282 78)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5194 u15 15) u79 79),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1947,Z5736,Z1947,Z1947⟩,⟨Z2750,Z6850,Z2750,Z2750⟩⟩,⟨⟨Z536,(R (R Z4232 u15 15) u79 79),Z536,Z536⟩,⟨Z1407,(R (R Z5272 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u44 Z2151 44),Z6072,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2889 u88 88),Z7096,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z905,Z4422,Z905,Z905⟩,⟨(R u29 Z1505 29),Z5375,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6384,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7401 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7597,(R u1 Z91 1)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨(R u44 Z1823 44),Z5553,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),Z6765,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z355 8),(R (R Z4054 u15 15) u79 79),Z7805,(R u8 Z355 8)⟩,⟨Z1322,(R (R Z5213 u15 15) u79 79),Z1322,Z1322⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨Z2777,Z6881,Z2777,Z2777⟩⟩,⟨⟨Z566,Z4270,Z566,Z566⟩,⟨(R u60 Z1423 60),(R (R Z5294 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2197 44),Z6152,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z2958 60),Z7143,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z936,Z4518,Z936,Z936⟩,⟨(R u29 Z1564 29),Z5404,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6500,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3304,(R Z7421 u80 80),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7697,(R u65 Z129 65)⟩,⟨Z1146,Z4969,Z1146,Z1146⟩,⟨Z1845,Z5593,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6791 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z4104,(R Z7845 u64 64),Z429⟩,⟨Z1349,(R (R Z5231 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u8 Z2039 8),Z5841,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2817,Z6990,Z2817,Z2817⟩⟩,⟨⟨(R u44 Z583 44),Z4318,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,⟨(R Z2240 u108 108),Z6228,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7177,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z984,Z4564,Z984,Z984⟩,⟨(R (R Z1657 u80 80) u88 88),Z5444,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6572,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3339,(R (R Z7452 u64 64) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7481 u80 80),(R u65 Z27 65)⟩,⟨Z1005,(R Z4644 u103 103),Z1005,Z1005⟩,⟨Z1753,Z5489,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6684,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3813,Z7735,Z194⟩,⟨Z1200,Z5017,Z1200,Z1200⟩,⟨(R u109 Z1917 109),Z5694,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2680 u124 124),Z6836,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z500,(R (R Z4215 u15 15) u79 79),Z500,Z500⟩,⟨Z1389,(R (R Z5258 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u45 Z2084 45),Z6016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R Z7072 u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z794 8),Z4376,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1488 93),(R Z5355 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),(R Z6328 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7311,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7536,(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R (R Z4924 u15 15) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1801,Z5532,Z1801,Z1801⟩,⟨(R u113 Z2551 113),Z6739,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3876,Z7772,Z292⟩,⟨Z1254,(R (R Z5199 u15 15) u79 79),Z1254,Z1254⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨Z2762,Z6857,Z2762,Z2762⟩⟩,⟨⟨Z546,(R (R Z4238 u15 15) u79 79),Z546,Z546⟩,⟨Z1411,(R (R Z5278 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2171,Z6092,Z2171,Z2171⟩,⟨Z2893,(R Z7106 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z921,Z4434,Z921,Z921⟩,⟨(R u93 Z1528 93),(R Z5382 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z6400 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3197,(R Z7406 u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7607,(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),Z4952,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z1827 44),(R Z5560 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),Z6775,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4064,Z7810,(R u8 Z360 8)⟩,⟨Z1330,(R (R Z5217 u15 15) u79 79),Z1330,Z1330⟩,⟨Z1996,Z5796,Z1996,Z1996⟩,⟨Z2782,Z6893,Z2782,Z2782⟩⟩,⟨⟨Z570,Z4277,Z570,Z570⟩,⟨Z1427,(R (R Z5301 u15 15) u79 79),Z1427,Z1427⟩,⟨Z2207,(R Z6168 u64 64),Z2207,Z2207⟩,⟨Z2978,Z7149,Z2978,Z2978⟩⟩,⟨⟨Z959,Z4528,Z959,Z959⟩,⟨(R u93 Z1581 93),Z5419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6520,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7438 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3741,Z7702,(R u8 Z158 8)⟩,⟨(R u24 Z1155 24),Z4973,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1851,(R Z5609 u103 103),Z1851,Z1851⟩,⟨(R u60 Z2636 60),Z6796,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4190 u15 15) u79 79),Z7849,(R u65 Z447 65)⟩,⟨Z1355,(R (R Z5238 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u8 Z2045 8),Z5853,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2836 u103 103),Z7011,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z594,Z4328,Z594,Z594⟩,⟨Z1456,Z5330,Z1456,Z1456⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6252,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7199 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z989,Z4576,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6592,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R Z7457 u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7463 u80 80),(R u1 Z5 1)⟩,⟨(R u24 Z994 24),Z4596,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5466,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3762,Z7708,Z176⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨Z1863,Z5620,Z1863,Z1863⟩,⟨Z2660,Z6807,Z2660,Z2660⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4198 u15 15) u79 79),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1360,(R (R Z5243 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2051,Z5964,Z2051,Z2051⟩,⟨Z2841,Z7034,Z2841,Z2841⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4339 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1464 u124 124),Z5336,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u44 Z2255 44),Z6276,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3045,Z7257,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7486 u80 80),(R u65 Z32 65)⟩,⟨Z1017,Z4666,Z1017,Z1017⟩,⟨Z1762,Z5501,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6704,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3824,Z7742,(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5029 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1936,(R Z5717 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6842,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,(R (R (R Z4222 u15 15) u79 79) u103 103),Z505,Z505⟩,⟨Z1394,(R (R Z5263 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6040,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,(R Z7078 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4388,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5364,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z6344 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7351,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7579,(R u65 Z67 65)⟩,⟨Z1042,(R (R (R Z4929 u15 15) u79 79) u103 103),Z1042,Z1042⟩,⟨Z1815,(R Z5543 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6745,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z316,Z3881,(R Z7786 u64 64),Z316⟩,⟨(R u93 Z1287 93),(R (R Z5204 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R Z5762 u103 103),Z1968,Z1968⟩,⟨Z2770,Z6871,Z2770,Z2770⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4248 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1416,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1416,Z1416⟩,⟨(R Z2183 u108 108),Z6116,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2933 113),Z7126,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,Z4462,Z927,Z927⟩,⟨(R u93 Z1533 93),(R Z5390 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,(R Z7412 u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7629 u64 64),(R u65 Z116 65)⟩,⟨Z1131,Z4959,Z1131,Z1131⟩,⟨(R u44 Z1832 44),Z5568,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),(R Z6783 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z4080,(R Z7816 u64 64),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1337,(R (R Z5224 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2031,Z5803,Z2031,Z2031⟩,⟨Z2787,(R Z6938 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z576,Z4288,Z576,Z576⟩,⟨(R u60 Z1432 60),Z5314,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,Z6196,Z2232,Z2232⟩,⟨(R Z2993 u124 124),Z7165,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z969,Z4540,Z969,Z969⟩,⟨(R u24 Z1623 24),Z5426,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6540,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R Z3316 u124 124),(R Z7444 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7467 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z998,Z4608,Z998,Z998⟩,⟨Z1733,(R Z5473 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3774,Z7720,Z187⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨(R Z1868 u108 108),Z5645,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2670,Z6815,Z2670,Z2670⟩⟩,⟨⟨Z488,(R (R Z4203 u15 15) u79 79),Z488,Z488⟩,⟨Z1370,(R (R Z5249 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2073,Z5980,Z2073,Z2073⟩,⟨(R u24 Z2847 24),Z7055,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z714 78),Z4354,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1473 29),Z5342,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6292 u64 64),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7298 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z7492,(R u1 Z38 1)⟩,⟨Z1024,Z4680,Z1024,Z1024⟩,⟨Z1786,Z5516,Z1786,Z1786⟩,⟨(R u49 Z2528 49),(R Z6716 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3860,(R Z7747 u64 64),Z247⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5047,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1942,(R Z5727 u103 103),Z1942,Z1942⟩,⟨Z2742,Z6846,Z2742,Z2742⟩⟩,⟨⟨Z528,(R (R Z4227 u15 15) u79 79),Z528,Z528⟩,⟨Z1402,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1402,Z1402⟩,⟨Z2133,Z6060,Z2133,Z2133⟩,⟨Z2883,Z7087,Z2883,Z2883⟩⟩,⟨⟨Z883,Z4408,Z883,Z883⟩,⟨(R u29 Z1501 29),Z5369,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6364,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7390,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7588,(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z4933 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5547,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,Z6754,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3885,(R Z7793 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1304,(R (R Z5210 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1973,Z5770,Z1973,Z1973⟩,⟨Z2774,(R Z6877 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z563 u79 79),Z4264,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1420 60),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u60 Z2947 60),Z7137,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z932,Z4506,Z932,Z932⟩,⟨Z1553,Z5398,Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6444,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7417 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z7691,(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4964,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z1836 44),Z5579,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2613 113),(R Z6788 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4095,Z7840,(R u24 (R u8 Z373 8) 24)⟩,⟨Z1345,(R (R Z5228 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2036,(R Z5828 u103 103),Z2036,Z2036⟩,⟨(R u63 Z2804 63),Z6951,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4308,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1442,(R Z5319 u103 103),Z1442,Z1442⟩,⟨(R Z2237 u108 108),Z6216,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z7170,Z2997,Z2997⟩⟩,⟨⟨Z981,Z4556,Z981,Z981⟩,⟨(R Z1654 u88 88),Z5437,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2469,Z6560,Z2469,Z2469⟩,⟨Z3328,(R Z7449 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7478 u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R Z4624 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1737,(R Z5483 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3799,Z7730,Z191⟩,⟨(R Z1197 u88 88),Z5007,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1886 45),Z5675,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2677,Z6830,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4211 u15 15) u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1382,(R (R Z5253 u15 15) u79 79),Z1382,Z1382⟩,⟨(R (R Z2080 u72 72) u103 103),Z6000,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2856 24),(R Z7068 u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4364,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z6312 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R Z7305 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7522,(R u1 Z43 1)⟩,⟨Z1031,(R (R Z4921 u15 15) u79 79),Z1031,Z1031⟩,⟨Z1791,Z5526,Z1791,Z1791⟩,⟨(R u49 Z2532 49),Z6734,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3873,(R Z7762 u64 64),Z283⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5196 u15 15) u79 79),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨Z2754,Z6851,Z2754,Z2754⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4234 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1408,(R (R Z5273 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u44 Z2152 44),Z6080,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2890 u88 88),Z7097,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z906,Z4424,Z906,Z906⟩,⟨(R u29 Z1507 29),Z5376,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7402 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7599,(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),Z4941,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1824,Z5554,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6768,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4055 u15 15) u79 79),(R Z7807 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1323,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1323,Z1323⟩,⟨Z1983,(R Z5790 u103 103),Z1983,Z1983⟩,⟨Z2778,(R Z6882 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z567,Z4273,Z567,Z567⟩,⟨Z1424,(R (R Z5296 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u44 Z2198 44),Z6156,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z2959 60),(R Z7144 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z941,Z4520,Z941,Z941⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5408,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6504,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3305,(R (R Z7422 u64 64) u80 80),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7699,(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4970,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,Z5601,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4107,Z7846,(R u65 Z434 65)⟩,⟨Z1352,(R (R Z5233 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u8 Z2040 8),Z5843,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2820,Z6993,Z2820,Z2820⟩⟩,⟨⟨(R u44 Z584 44),Z4322,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1450,Z5325,Z1450,Z1450⟩,⟨Z2241,(R Z6232 u64 64),Z2241,Z2241⟩,⟨(R u60 Z3002 60),(R Z7187 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z985,Z4566,Z985,Z985⟩,⟨(R (R Z1658 u80 80) u88 88),Z5448,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6580,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3351,(R Z7453 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7482 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4652,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,Z5490,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6688 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z218,Z3816,Z7736,Z218⟩,⟨(R u24 Z1202 24),Z5023,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1920 u103 103),Z5700,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6837,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,(R (R Z4216 u15 15) u79 79),Z501,Z501⟩,⟨Z1390,(R (R Z5259 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u45 Z2089 45),Z6020,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2868,(R Z7073 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z795 8),Z4378,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1489 93),Z5356,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6332 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7344,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7538 u64 64),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R Z4925 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1811,Z5536,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z6740,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3877,Z7773,(R u78 Z293 78)⟩,⟨(R u29 Z1255 29),(R (R (R Z5200 u15 15) u79 79) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5748,Z1957,Z1957⟩,⟨Z2763,Z6858,Z2763,Z2763⟩⟩,⟨⟨Z547,(R (R Z4239 u15 15) u79 79),Z547,Z547⟩,⟨Z1412,(R (R Z5279 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2172,Z6096,Z2172,Z2172⟩,⟨(R u49 Z2895 49),Z7119,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z922,Z4442,Z922,Z922⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5383,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2334 45),Z6408,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3198,(R Z7407 u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z7608,(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),Z4953,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1828,(R Z5561 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R Z6778 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z4066,(R Z7811 u64 64),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1331,(R (R Z5218 u15 15) u79 79),Z1331,Z1331⟩,⟨Z1998,Z5797,Z1998,Z1998⟩,⟨Z2783,(R Z6900 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u44 Z572 44),Z4280,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u60 Z1428 60),(R (R Z5303 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,(R Z6176 u80 80),Z2209,Z2209⟩,⟨Z2979,(R Z7151 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z960,Z4532,Z960,Z960⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z6524,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7440 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3756,Z7703,(R u8 Z159 8)⟩,⟨(R u24 Z1158 24),Z4974,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨(R u60 Z2645 60),Z6797,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4192 u15 15) u79 79),(R Z7851 u64 64),(R Z455 u77 77)⟩,⟨Z1356,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1356,Z1356⟩,⟨(R u8 Z2046 8),Z5864,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7012,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4330,Z599,Z599⟩,⟨Z1460,(R Z5332 u103 103),Z1460,Z1460⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6256,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 Z3009 60),(R Z7200 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u24 Z990 24),Z4584,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),Z6596,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3366,(R Z7458 u80 80),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z7464 u80 80),(R u1 Z9 1)⟩,⟨(R u24 Z995 24),Z4599,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3763,Z7709,Z177⟩,⟨Z1190,Z4986,Z1190,Z1190⟩,⟨(R Z1865 u108 108),(R Z5627 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2661,Z6808,Z2661,Z2661⟩⟩,⟨⟨Z483,(R (R Z4199 u15 15) u79 79),Z483,Z483⟩,⟨Z1362,(R (R Z5245 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2067,Z5968,Z2067,Z2067⟩,⟨Z2843,(R Z7035 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4340 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),Z5338,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6280,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7259,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R Z7487 u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z1018,Z4668,Z1018,Z1018⟩,⟨Z1763,Z5511,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7743,(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5031 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨Z2731,Z6843,Z2731,Z2731⟩⟩,⟨⟨Z509,(R (R (R Z4223 u15 15) u79 79) u103 103),Z509,Z509⟩,⟨Z1395,(R (R Z5264 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2121 109),(R Z6044 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R Z7079 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4392 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5366,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7352 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7580,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z4930 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5544,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3882,Z7787,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1292 93),(R (R Z5206 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R Z5764 u103 103),Z1969,Z1969⟩,⟨Z2771,Z6872,Z2771,Z2771⟩⟩,⟨⟨(R Z560 u79 79),Z4254,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1417 60),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),Z6120,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7127 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z928,Z4464,Z928,Z928⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5392 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2358 109),Z6432,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R Z7413 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z7630,(R u65 Z117 65)⟩,⟨Z1140,Z4960,Z1140,Z1140⟩,⟨(R u44 Z1833 44),Z5572,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),(R Z6784 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4084,(R Z7817 u64 64),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1341,(R (R Z5225 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R u63 Z2795 63),(R Z6943 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z577,Z4292,Z577,Z577⟩,⟨(R u60 Z1433 60),Z5316,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨(R Z2994 u124 124),(R Z7166 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z970,Z4546,Z970,Z970⟩,⟨(R Z1629 u64 64),Z5427,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨Z3318,(R Z7445 u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7475 u80 80),(R u65 Z21 65)⟩,⟨Z999,Z4614,Z999,Z999⟩,⟨Z1734,Z5474,Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6660,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3793,Z7721,(R Z188 u72 72)⟩,⟨Z1194,Z4997,Z1194,Z1194⟩,⟨(R Z1869 u108 108),Z5658,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2673,Z6816,Z2673,Z2673⟩⟩,⟨⟨Z489,(R (R Z4206 u15 15) u79 79),Z489,Z489⟩,⟨Z1374,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1374,Z1374⟩,⟨(R Z2077 u103 103),Z5988,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u24 Z2850 24),Z7057,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z715 78),Z4355,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1475 29),Z5343,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6296 u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R Z3051 u127 127),(R Z7299 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z7495,(R u1 Z39 1)⟩,⟨Z1025,Z4687,Z1025,Z1025⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R u49 Z2529 49),Z6720,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3861,Z7756,(R u8 Z263 8)⟩,⟨(R u24 Z1216 24),Z5049,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1943,Z5732,Z1943,Z1943⟩,⟨Z2748,(R Z6847 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4228 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1404,(R (R Z5270 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨Z2887,Z7091,Z2887,Z2887⟩⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨(R u29 Z1502 29),Z5373,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7398 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7589,Z88⟩,⟨(R u93 Z1083 93),(R (R Z4935 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6763 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3886,Z7803,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1307,(R (R Z5211 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1974,Z5772,Z1974,Z1974⟩,⟨Z2775,Z6878,Z2775,Z2775⟩⟩,⟨⟨(R Z564 u79 79),Z4266,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1421,(R (R Z5292 u15 15) u79 79),Z1421,Z1421⟩,⟨(R Z2188 u108 108),Z6140,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2952,Z7139,Z2952,Z2952⟩⟩,⟨⟨Z933,Z4514,Z933,Z933⟩,⟨(R u29 Z1554 29),Z5399,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6448 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7419 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7694,(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4967,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,Z5587,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z6789 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4096,(R Z7841 u64 64),Z406⟩,⟨Z1347,(R (R Z5229 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u8 Z2037 8),(R Z5830 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2807 63),Z6983,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4314,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1444,Z5321,Z1444,Z1444⟩,⟨(R Z2238 u108 108),Z6220,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7171 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z982,(R Z4558 u103 103),Z982,Z982⟩,⟨(R Z1655 u80 80),Z5438,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2475,Z6564,Z2475,Z2475⟩,⟨Z3333,(R Z7450 u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7479 u80 80),(R u65 Z25 65)⟩,⟨Z1003,(R Z4628 u103 103),Z1003,Z1003⟩,⟨Z1749,(R Z5484 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3810,(R Z7731 u64 64),(R Z192 u72 72)⟩,⟨(R Z1198 u88 88),Z5008,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5682 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),Z6831,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4212 u15 15) u79 79),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1383,(R (R Z5254 u15 15) u79 79),Z1383,Z1383⟩,⟨(R (R Z2081 u72 72) u103 103),Z6008,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u24 Z2859 24),(R Z7069 u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4370,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1485 93),Z5352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),(R Z6316 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7306 u64 64) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7530 u64 64),(R u1 Z44 1)⟩,⟨Z1035,(R (R Z4922 u15 15) u79 79),Z1035,Z1035⟩,⟨Z1799,Z5527,Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z6737,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3874,Z7770,(R u78 Z290 78)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5197 u15 15) u79 79),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1950,Z5739,Z1950,Z1950⟩,⟨Z2756,Z6853,Z2756,Z2756⟩⟩,⟨⟨Z541,(R (R Z4235 u15 15) u79 79),Z541,Z541⟩,⟨Z1409,(R (R Z5275 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨(R Z2891 u88 88),Z7099,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z907,Z4426,Z907,Z907⟩,⟨(R u29 Z1509 29),Z5378,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3183 u61 61),(R Z7403 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,Z7602,(R u1 Z99 1)⟩,⟨(R u24 Z1106 24),Z4947,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1825,Z5555,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z6769,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4056 u15 15) u79 79),Z7808,(R u8 Z358 8)⟩,⟨Z1327,(R (R Z5215 u15 15) u79 79),Z1327,Z1327⟩,⟨Z1984,(R Z5791 u103 103),Z1984,Z1984⟩,⟨Z2780,(R Z6886 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z568,Z4274,Z568,Z568⟩,⟨Z1425,(R (R Z5298 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u44 Z2199 44),Z6160,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z2962 60),Z7147,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z957,(R Z4522 u103 103),Z957,Z957⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5410,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3306,(R Z7435 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3738,Z7700,Z139⟩,⟨Z1148,(R Z4971 u103 103),Z1148,Z1148⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z4108,(R Z7847 u64 64),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5236 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u8 Z2043 8),Z5845,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7001,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4324,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1451,Z5328,Z1451,Z1451⟩,⟨(R u44 Z2243 44),(R Z6236 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7191 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z986,Z4568,Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6584,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3352,(R Z7455 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7483 u80 80),(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z4656,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6692,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,Z7737,(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5024,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6838 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4218 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1391,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2090 45),Z6024,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2869,(R Z7074 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z797 8),Z4382,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1490 93),Z5357,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6336 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3067 60),Z7345,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7552,(R u65 Z64 65)⟩,⟨Z1039,(R (R Z4926 u15 15) u79 79),Z1039,Z1039⟩,⟨(R Z1812 u103 103),Z5537,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3878,(R Z7775 u64 64),(R Z296 u72 72)⟩,⟨(R u29 Z1261 29),(R (R Z5201 u15 15) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,(R Z5753 u103 103),Z1962,Z1962⟩,⟨Z2764,Z6859,Z2764,Z2764⟩⟩,⟨⟨Z548,(R (R Z4240 u15 15) u79 79),Z548,Z548⟩,⟨Z1413,(R (R Z5280 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2179,(R Z6100 u64 64),Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z7120,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z923,Z4444,Z923,Z923⟩,⟨(R u93 Z1530 93),Z5384,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3199,(R Z7408 u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7611 u64 64),(R u1 Z103 1)⟩,⟨Z1114,Z4955,Z1114,Z1114⟩,⟨(R u44 Z1829 44),(R Z5562 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),(R Z6779 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4072,Z7813,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1333,(R (R Z5220 u15 15) u79 79),Z1333,Z1333⟩,⟨Z1999,Z5798,Z1999,Z1999⟩,⟨Z2784,(R Z6932 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z573,(R Z4281 u103 103),Z573,Z573⟩,⟨(R u60 Z1429 60),(R (R Z5305 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6180,Z2229,Z2229⟩,⟨Z2989,Z7160,Z2989,Z2989⟩⟩,⟨⟨Z962,Z4534,Z962,Z962⟩,⟨(R (R Z1604 u79 79) u127 127),Z5421,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6528,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7441 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3758,(R Z7704 u64 64),(R u8 Z160 8)⟩,⟨Z1161,Z4975,Z1161,Z1161⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u60 Z2646 60),Z6798,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z459,(R (R Z4194 u15 15) u79 79),(R Z7852 u64 64),Z459⟩,⟨Z1357,(R (R Z5240 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u8 Z2048 8),Z5902,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7013,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z605,Z4332,Z605,Z605⟩,⟨(R Z1461 u124 124),Z5333,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6260,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u63 Z3012 63),(R (R Z7201 u64 64) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z991,(R Z4591 u103 103),Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6600 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3410,(R Z7459 u80 80),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7465 u80 80),(R u1 Z18 1)⟩,⟨(R u24 Z996 24),Z4606,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1723,Z5469,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6624,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z181,Z3764,Z7710,Z181⟩,⟨Z1191,Z4991,Z1191,Z1191⟩,⟨(R Z1866 u108 108),Z5632,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2664,Z6810,Z2664,Z2664⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4200 u15 15) u79 79),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1368,(R (R Z5247 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2068,(R Z5972 u80 80),Z2068,Z2068⟩,⟨(R u24 Z2844 24),Z7050,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4348,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5340,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6284,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7285,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R (R Z7488 u64 64) u80 80),Z35⟩,⟨Z1019,Z4676,Z1019,Z1019⟩,⟨Z1765,(R Z5513 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6712 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,Z7744,(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5037,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1940,Z5720,Z1940,Z1940⟩,⟨Z2734,Z6844,Z2734,Z2734⟩⟩,⟨⟨Z512,(R (R (R Z4224 u15 15) u79 79) u103 103),Z512,Z512⟩,⟨Z1396,(R (R Z5266 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6048,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,(R Z7080 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4396,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5367,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7582,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z4931 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z6749 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3883,Z7789,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,(R Z5766 u103 103),Z1971,Z1971⟩,⟨Z2772,(R Z6873 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z561 u79 79),Z4258,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1418,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1418,Z1418⟩,⟨(R Z2185 u108 108),Z6128,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2939 113),Z7129,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z930,Z4476,Z930,Z930⟩,⟨(R u93 Z1535 93),(R Z5393 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6436,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7414 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7688,(R u65 Z118 65)⟩,⟨Z1141,Z4961,Z1141,Z1141⟩,⟨Z1834,Z5573,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6785 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4087,Z7835,(R u24 (R u8 Z370 8) 24)⟩,⟨Z1343,(R (R Z5226 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2033,(R Z5819 u103 103),Z2033,Z2033⟩,⟨(R u63 Z2796 63),(R Z6944 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4300,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1440,Z5317,Z1440,Z1440⟩,⟨Z2235,Z6204,Z2235,Z2235⟩,⟨(R Z2995 u124 124),Z7168,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z979,Z4548,Z979,Z979⟩,⟨Z1639,Z5432,Z1639,Z1639⟩,⟨(R u44 Z2453 44),Z6552,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3319,(R Z7447 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7476 u80 80),(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z4615,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6664,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3794,Z7724,(R Z189 u72 72)⟩,⟨(R Z1195 u88 88),Z5003,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1870 u108 108),Z5666,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2675 u124 124),(R Z6817 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4208 u15 15) u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1377,(R (R Z5251 u15 15) u79 79),Z1377,Z1377⟩,⟨(R (R Z2078 u72 72) u103 103),Z5992,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2852,Z7059,Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4356,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1477 29),Z5345,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2264 44),(R Z6300 u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u60 Z3054 60),(R Z7303 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,Z7513,(R u1 Z41 1)⟩,⟨Z1029,Z4714,Z1029,Z1029⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u49 Z2530 49),Z6723,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3866,(R Z7758 u64 64),(R u78 Z281 78)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5193 u15 15) u79 79),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1945,Z5734,Z1945,Z1945⟩,⟨Z2749,Z6848,Z2749,Z2749⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4231 u15 15) u79 79),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1406,(R (R Z5271 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u44 Z2150 44),Z6068,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2888 u88 88),(R Z7094 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z904,Z4416,Z904,Z904⟩,⟨(R u29 Z1504 29),(R Z5374 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7596 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z4939,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,(R Z5551 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z6764 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3946,Z7804,(R (R Z352 u79 79) u103 103)⟩,⟨Z1321,(R (R Z5212 u15 15) u79 79),Z1321,Z1321⟩,⟨Z1975,Z5775,Z1975,Z1975⟩,⟨Z2776,(R Z6880 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨(R u60 Z1422 60),(R (R Z5293 u15 15) u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨Z2956,Z7142,Z2956,Z2956⟩⟩,⟨⟨Z934,Z4516,Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5401,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2363 109),Z6496,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7420 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R Z7696 u64 64),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z4968,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z1838 44),Z5592,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2615 113),(R Z6790 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,Z7844,(R u1 Z408 1)⟩,⟨Z1348,(R (R Z5230 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨Z2810,Z6984,Z2810,Z2810⟩⟩,⟨⟨Z582,Z4316,Z582,Z582⟩,⟨Z1445,Z5322,Z1445,Z1445⟩,⟨(R Z2239 u108 108),Z6224,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,(R Z7172 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z983,(R Z4560 u103 103),Z983,Z983⟩,⟨(R (R Z1656 u80 80) u88 88),Z5441,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6568 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3335,(R Z7451 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7480 u80 80),(R u65 Z26 65)⟩,⟨Z1004,(R Z4636 u103 103),Z1004,Z1004⟩,⟨Z1752,(R Z5486 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3811,Z7733,(R Z193 u72 72)⟩,⟨(R Z1199 u88 88),Z5012,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2679 u124 124),Z6833,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4214 u15 15) u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,(R (R Z5256 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2082 u72 72),Z6012,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2861 u64 64),(R Z7071 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4374,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R Z6320 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3061 60),Z7309,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,Z7533,(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),(R (R Z4923 u15 15) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,Z5528,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6738,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3875,Z7771,(R u78 Z291 78)⟩,⟨(R u24 Z1223 24),(R (R Z5198 u15 15) u79 79),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨Z2757,(R Z6855 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z542,(R (R Z4236 u15 15) u79 79),Z542,Z542⟩,⟨Z1410,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1410,Z1410⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨(R Z2892 u88 88),Z7105,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z920,Z4428,Z920,Z920⟩,⟨(R u93 Z1527 93),Z5380,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6396,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R Z7405 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7604 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),Z4948,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1826 44),(R Z5559 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4058,Z7809,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1329,(R (R Z5216 u15 15) u79 79),Z1329,Z1329⟩,⟨Z1987,(R Z5792 u103 103),Z1987,Z1987⟩,⟨Z2781,Z6890,Z2781,Z2781⟩⟩,⟨⟨(R u44 Z569 44),Z4276,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1426 60),(R (R Z5299 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z2965,Z7148,Z2965,Z2965⟩⟩,⟨⟨Z958,(R Z4524 u103 103),Z958,Z958⟩,⟨(R u93 Z1580 93),Z5413,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z6516,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3310,(R Z7436 u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7701,Z141⟩,⟨(R u24 Z1154 24),Z4972,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1850,Z5606,Z1850,Z1850⟩,⟨Z2628,Z6795,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4116,(R Z7848 u64 64),(R u65 Z446 65)⟩,⟨Z1354,(R (R Z5237 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2044,Z5848,Z2044,Z2044⟩,⟨(R Z2835 u127 127),Z7006,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z593,Z4326,Z593,Z593⟩,⟨Z1453,Z5329,Z1453,Z1453⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6244,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7192 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z988,Z4574,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6588,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3357,(R Z7456 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7484 u80 80),(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),Z4659,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1760,Z5495,Z1760,Z1760⟩,⟨Z2522,Z6696,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3821,Z7738,(R u65 Z226 65)⟩,⟨(R u24 Z1205 24),Z5025,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1930,(R Z5709 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6839,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4219 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1392,(R (R Z5261 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u109 Z2110 109),(R Z6028 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,(R Z7076 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4384,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6340 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7347,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7559,(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R (R Z4927 u15 15) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1813 u103 103),Z5538,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z6743,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3879,Z7783,Z300⟩,⟨(R u93 Z1281 93),(R (R Z5202 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5757,Z1963,Z1963⟩,⟨Z2768,Z6860,Z2768,Z2768⟩⟩,⟨⟨Z554,(R (R Z4246 u15 15) u79 79),Z554,Z554⟩,⟨Z1414,(R (R Z5281 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2180,Z6108,Z2180,Z2180⟩,⟨(R u113 Z2927 113),Z7122,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z924,Z4448,Z924,Z924⟩,⟨(R u93 Z1531 93),Z5386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6416,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,(R Z7409 u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨Z1127,Z4957,Z1127,Z1127⟩,⟨Z1830,Z5566,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R Z6780 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4076,(R Z7814 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1335,(R (R Z5222 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2001,Z5800,Z2001,Z2001⟩,⟨Z2785,(R Z6933 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u44 Z574 44),(R Z4284 u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1430,(R (R Z5308 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨Z2990,Z7161,Z2990,Z2990⟩⟩,⟨⟨Z967,Z4536,Z967,Z967⟩,⟨Z1606,(R Z5423 u103 103),Z1606,Z1606⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6532 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3314 u127 127),(R Z7442 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z7706,Z165⟩,⟨Z1167,Z4977,Z1167,Z1167⟩,⟨Z1857,Z5613,Z1857,Z1857⟩,⟨(R u60 Z2648 60),Z6800,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z475,(R (R Z4195 u15 15) u79 79),Z475,Z475⟩,⟨Z1358,(R (R Z5241 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u8 Z2049 8),Z5956,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7015 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4334,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),Z5334,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2253 44),Z6264,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3018 63),Z7239,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z992,(R Z4592 u103 103),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,(R (R Z7460 u64 64) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36683 ok36683)
