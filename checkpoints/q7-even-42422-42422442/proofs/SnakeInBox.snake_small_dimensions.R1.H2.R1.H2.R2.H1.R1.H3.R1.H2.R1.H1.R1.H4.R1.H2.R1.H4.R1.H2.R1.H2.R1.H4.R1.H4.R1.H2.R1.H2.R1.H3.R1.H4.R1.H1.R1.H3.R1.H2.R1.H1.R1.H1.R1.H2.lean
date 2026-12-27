import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30334 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131952670957608) (lf 14497022040) (lf 548869)) (node (lf 128104447402121) (lf 963857187447881758) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513254010252525640) (lf 139653010866262) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 963880277192015939) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227842879528) (lf 1135002775152082988) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5973401685) (lf 747682760227078164) (lf 5973401685) (lf 5973401685)) (node (lf 9408965512754617893054) (lf 891813890819145742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136283283) (lf 17047486659) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717040857256) (lf 139649654308910) (lf 101717040857256) (lf 101717040857256)) (node (lf 17114587295) (lf 138001997414448) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 8560027923010472411158) (lf 3424565) (lf 3424565))) (node (node (lf 1843359) (lf 7896125283639350624284) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 138554572718134) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1130537662727225452) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 9002902910864219226148) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 963864884029186092) (lf 1062968271664152664) (lf 1597587)) (node (lf 8633859947400709554314) (lf 138554572521502) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544200349672429731860) (lf 101165472743432) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104664461525) (lf 12349177868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537246859) (lf 123158993141827) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950764670996) (lf 1080973873275011116) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 123159866671304) (lf 101165137092630) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326217) (lf 8781623034677966864398) (lf 3326217) (lf 3326217))) (node (node (lf 5838659591) (lf 1144001177239928860) (lf 5838659591) (lf 5838659591)) (node (lf 1564851) (lf 1080963978207084596) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 127555698122856) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1071939182068629526) (lf 3506497) (lf 3506497))) (node (node (lf 99517413531813) (lf 138553498763292) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1135024767264014408) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 82472499068936) (lf 16040943787) (lf 16040943787)) (node (lf 954848888547205148) (lf 12349390886) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 1006706695) (lf 963865983540813870) (lf 16375513168) (lf 1006706695)) (node (lf 130303739076749) (lf 1135002774883647528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854716052) (lf 698139315498287116) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140204310192311) (lf 6051198666989325418510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961593097067773902854) (lf 17047248974) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857885867424759972) (lf 1135023665873322028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 137999715532836) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 1062930883168043028) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551422750854) (lf 1008900885000323100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 139650056962100) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 15973179502) (lf 16443580645) (lf 16443580645)) (node (lf 3342673) (lf 8707836062781040951318) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120682653817520134) (lf 1080958479172468766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557845983430) (lf 1135024767532449868) (lf 127557845983430) (lf 127557845983430)) (node (lf 132507057627309) (lf 891787497708060680) (lf 132507057627309) (lf 132507057627309)) (node (lf 774708756708950046) (lf 1107976775717748774) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 13355835527) (lf 138550546030644) (lf 8781623065464292442182) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 963862685006020648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 747682759824424974) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 8560027918612425900046) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1204243) (lf 131955757965398) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 7822239238048180518958) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 16845684774) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 8560181044298291658772) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 1080962877084827676) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1135017069474545718) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 127553751547984) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 12349374500) (lf 3211625) (lf 3211625))) (node (node (lf 26940786663461) (lf 1144013272002232350) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 16913268814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203907735783) (lf 130851011411976) (lf 140203907735783) (lf 140203907735783)) (node (lf 123158389833758) (lf 15838576688) (lf 123158389833758) (lf 123158389833758))))) (node (node (node (node (lf 1138821) (lf 139649252352040) (lf 16376070260) (lf 1138821)) (node (lf 128105521160329) (lf 139648580567070) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 16913400032) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 131954818703432) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1008905284120641580) (lf 12148170899) (lf 12148170899)) (node (lf 729175) (lf 101165472841748) (lf 729175) (lf 729175)) (node (lf 3227907) (lf 1071957875914293262) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 17047715907) (lf 117110136283269) (lf 117110136283269)) (node (lf 499763) (lf 1144030865262280750) (lf 499763) (lf 499763)) (node (lf 843877) (lf 127553751547952) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 91269531746326) (lf 3408183) (lf 3408183))) (node (node (lf 319523) (lf 954848888547295260) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 1135019269705793608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 6051171642093026263048) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 774708756574732316) (lf 8781623046772594769956) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1409359877) (lf 138550009159724) (lf 1108013064030961768) (lf 1409359877)) (node (lf 26941055082509) (lf 7379472340983537303592) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230484) (lf 85221278613512) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135041812513980628) (lf 9395896332) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11610988677) (lf 139651668271180) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 7896125292435443646508) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 1130512368188047382) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 7969669061156398088212) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 7379454319987958022172) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 1135017069340327988) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 135252279255158) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 101165136740374) (lf 3211591) (lf 3211591))) (node (node (lf 125906229469349) (lf 139654889439260) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 138554572865608) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429720636300764741676) (lf 828752500516749320) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 123155771842588) (lf 1062950678270148646) (lf 123155771842588) (lf 123155771842588)))) (node (node (node (lf 1543626759) (lf 138550143377454) (lf 130856380121176) (lf 1543626759)) (node (lf 1062952877763674252) (lf 1008905283852206120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254295) (lf 85221546786828) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 6124994650483552600078) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11745222795) (lf 123159530078275) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 1135024765384966188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 1130512369127571492) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 101165002522644) (lf 3522845) (lf 3522845))) (node (node (lf 5972860937) (lf 6715398554930970476572) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 1144030865664933940) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813)) (node (lf 3539285) (lf 747687701318516772) (lf 3539285) (lf 3539285))) (node (node (lf 127005338443943) (lf 7527055295275178770462) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557845983368) (lf 139653010784332) (lf 127557845983368) (lf 127557845983368)) (node (lf 9298240007368016167116) (lf 12349145096) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 810737553727979550) (lf 1507376) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 7305658333200028598407) (lf 954863182198366262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 1080981569588084776) (lf 131404458746023) (lf 131404458746023)) (node (lf 118211661586583) (lf 10403037198) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 138552827101251) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1144014372587618350) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 972868789379727398) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 1098959680724140052) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020038606860) (lf 819740899323330588) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 1008918478931460150) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 130852286480464) (lf 16040911047) (lf 16040911047)) (node (lf 3244397) (lf 1062950678135930916) (lf 3244397) (lf 3244397))) (node (node (lf 57727649128487) (lf 1008906382692761630) (lf 57727649128487) (lf 57727649128487)) (node (lf 129756131049612) (lf 17047715918) (lf 129756131049612) (lf 129756131049612)) (node (lf 140203773452463) (lf 8781541966586139164680) (lf 140203773452463) (lf 140203773452463)) (node (lf 138549405138974) (lf 972886377069330480) (lf 138549405138974) (lf 138549405138974))))) (node (node (node (node (lf 1138823) (lf 819749701120606252) (lf 1062958376059502662) (lf 1138823)) (node (lf 1044936279962468488) (lf 1144030864188538910) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309199059) (lf 118757658681432) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 8560036924712169029644) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 139651399090243) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 819749695416352812) (lf 16308920467) (lf 16308920467)) (node (lf 729161) (lf 891797948303196180) (lf 729161) (lf 729161)) (node (lf 3482023) (lf 127552879132686) (lf 3482023) (lf 3482023))) (node (node (lf 954862087049461892) (lf 6715326497336932417564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 1144031964773924910) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 134150821412912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 8781397859094644441110) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 1008922875233206300) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 138551887511624) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110232232) (lf 78074452492296) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 810737553593761820) (lf 9076870031144286797860) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 2483200005) (lf 900815593925050414) (lf 129755660517446) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 1080958479843557416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134705007239381) (lf 1044920334828765192) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041811574325428) (lf 134149814779916) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 13758734477) (lf 117658683621454) (lf 13758734477) (lf 13758734477)) (node (lf 134702859493557) (lf 1144026467081486380) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 8707601874500905631764) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532423) (lf 1144006674798149660) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 1008918478797242420) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 2056272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457353) (lf 1107986673470193686) (lf 3457353) (lf 3457353))) (node (node (lf 8412526040113757855906) (lf 1008898686111252510) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852041) (lf 131955086180428) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057873069) (lf 747672308155727880) (lf 132507057873069) (lf 132507057873069)) (node (lf 131954482839580) (lf 118758396592166) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 4764917767) (lf 918833290969448500) (lf 130857453863016) (lf 4764917767)) (node (lf 26941189349415) (lf 7527172394363048755240) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215151126) (lf 891797947766325260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 675618014800035854) (lf 7986913385) (lf 7986913385))) (node (node (lf 96217938911371) (lf 131955624009812) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 139653010522156) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 1071957876316946452) (lf 3473695) (lf 3473695))) (node (node (lf 153937533632520) (lf 1008901984511967260) (lf 153937533632520) (lf 153937533632520)) (node (lf 1135011022027194524) (lf 131956429193268) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)) (node (lf 3490135) (lf 7969741127546529169444) (lf 3490135) (lf 3490135))) (node (node (lf 100617059360903) (lf 1080959578684112926) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 131955623100494) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1044936277747367944) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 918823944785068062) (lf 127555697705008) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 4899282953) (lf 123157516673078) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664260774) (lf 139653010489384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 85221681266702) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054572732) (lf 101164599607310) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1220629) (lf 16107962531) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1080973873409228846) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 1098969578946330662) (lf 6376054863) (lf 6376054863)) (node (lf 3359023) (lf 9003074038853966594068) (lf 3359023) (lf 3359023))) (node (node (lf 10551816850382935736334) (lf 7822320292945868685340) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499761) (lf 138550679552054) (lf 499761) (lf 499761)) (node (lf 15503777959) (lf 138005219033168) (lf 15503777959) (lf 15503777959)) (node (lf 3277173) (lf 118758262374436) (lf 3277173) (lf 3277173))) (node (node (lf 57727112224777) (lf 1080973872335487006) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806791) (lf 131956429455444) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788341934) (lf 666609713886167052) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 139651064250398) (lf 127550328799280) (lf 139651064250398) (lf 139651064250398))))) (node (node (node (node (lf 1204363) (lf 94568939372588) (lf 127555697705040) (lf 1204363)) (node (lf 11611234443) (lf 1144031963700183070) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 76971183046668) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 24740957888517) (lf 954875276826345539) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987412517) (lf 7527172396562072010796) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622493385) (lf 1071941933398343700) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 891790796914212878) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 7895918118056491204636) (lf 3691175955) (lf 3691175955)) (node (lf 1548467) (lf 138554572652590) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 2056376) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 82468741185558) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044227608610) (lf 1008923974744850460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 963880284776317062) (lf 1135023667752370248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 666607517010395144) (lf 16040960235) (lf 16040960235)) (node (lf 900805692213452828) (lf 91264834207782) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 10000375941) (lf 107214061289518) (lf 14496235600) (lf 10000375941)) (node (lf 130303739125925) (lf 7527055300772736909352) (lf 130303739125925) (lf 130303739125925)) (node (lf 990910679573217428) (lf 1130537656016338952) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204310421687) (lf 972854491232206860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171471) (lf 16107724878) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 138550008463404) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1107970730551590934) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 101165002260500) (lf 3424537) (lf 3424537))) (node (node (lf 963857191810515078) (lf 7527046286976412385308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499765) (lf 963869282075787316) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 15570526312) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 127553416003606) (lf 3359055) (lf 3359055))) (node (node (lf 1368103) (lf 7379472335485979164702) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 1008922878454431820) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823949) (lf 747672310303211528) (lf 132507057823949) (lf 132507057823949)) (node (lf 139648916750364) (lf 8560181054193896308774) (lf 139648916750364) (lf 139648916750364)))) (node (node (node (lf 11208302727) (lf 123157383241780) (lf 135255768875116) (lf 11208302727)) (node (lf 61026184060943) (lf 1135017068535021608) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415315) (lf 1071941932861472780) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 828752500919402510) (lf 7986815065) (lf 7986815065))) (node (node (lf 1171597) (lf 139652205142100) (lf 1171597) (lf 1171597)) (node (lf 11437512784544503480342) (lf 7379508373079091216430) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305045) (lf 137999849750566) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 118757188632596) (lf 3195173) (lf 3195173))) (node (node (lf 1286299) (lf 7379508363183486566428) (lf 1286299) (lf 1286299)) (node (lf 516127) (lf 139654889635892) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 11006246948) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 7822230222052832739358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625501773) (lf 131955757334606) (lf 59929625501773) (lf 59929625501773)) (node (lf 61029808201775) (lf 9127460872) (lf 61029808201775) (lf 61029808201775)) (node (lf 954849988058832926) (lf 13288128560) (lf 954849988058832926) (lf 954849988058832926)))) (node (node (node (lf 11342520453) (lf 918844280247222339) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 7527055302971760164908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1062934733740933134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678942) (lf 972855590743572494) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5704687637) (lf 16913268803) (lf 5704687637) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 954858784151945262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603743) (lf 12349038640) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 828752501456273430) (lf 3211569) (lf 3211569))) (node (node (lf 10671546511) (lf 1135017067729715228) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 1080981570527608886) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 1130538760896692312) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 135250937036836) (lf 3449251) (lf 3449251))) (node (node (lf 92919941079177) (lf 7822338308443889827870) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 139654084591700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990184) (lf 9002677717688710758412) (lf 132507124990184) (lf 132507124990184)) (node (lf 918841537642201128) (lf 1062968266563715120) (lf 918841537642201128) (lf 918841537642201128)))))) (node (node (node (node (node (lf 90119) (lf 131954482937896) (lf 15570763880) (lf 90119)) (node (lf 101716168319113) (lf 123155906150430) (lf 101716168319113) (lf 101716168319113)) (node (lf 184723389923404) (lf 138554572980310) (lf 184723389923404) (lf 184723389923404)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691))) (node (node (lf 80396297311661228071944203) (lf 123158724673603) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 85222083657748) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 101164599869454) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 16913399971) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 1008922876441165870) (lf 12416630964) (lf 12416630964)) (node (lf 15101321433) (lf 10402529328) (lf 15101321433) (lf 15101321433)) (node (lf 3506485) (lf 8707601875600417259542) (lf 3506485) (lf 3506485))) (node (node (lf 1843357) (lf 1008918477186629660) (lf 1843357) (lf 1843357)) (node (lf 47834058006599) (lf 139654889652278) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388457) (lf 1108016360619688046) (lf 132506789388457) (lf 132506789388457)) (node (lf 734173611149213724) (lf 9076689887159191650340) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 7158066364012550996100) (lf 123156846370860) (lf 1071975470918910040) (lf 7158066364012550996100)) (node (lf 1417261) (lf 139654084149278) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 10402988040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 972878683977744396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11610988683) (lf 123158994116684) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 1135017068803457068) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 10403102742) (lf 778333) (lf 778333)) (node (lf 3457291) (lf 9002983963562884136974) (lf 3457291) (lf 3457291))) (node (node (lf 5838921751) (lf 6346436651858344083484) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 7527172400960118521908) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 127555697860712) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 1107967979624464406) (lf 3522881) (lf 3522881))) (node (node (lf 95119098552453) (lf 139653010391068) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852103) (lf 1144031966518755400) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772246187) (lf 7305586267904576503816) (lf 15772246187) (lf 15772246187)) (node (lf 963859940924637212) (lf 891813892429758502) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 1543577607) (lf 123156980588590) (lf 16509747280) (lf 1543577607)) (node (lf 846771849111306380) (lf 1144009974138388520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 698140415009931276) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 828743704826249230) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593105863866925062) (lf 963886879429279828) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759956) (lf 1144030865128063020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 101166076878884) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 1098959680723877908) (lf 3440925) (lf 3440925))) (node (node (lf 1543675913) (lf 1080958479038251036) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 1008922876843819060) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 16846274670) (lf 15638241445) (lf 15638241445)) (node (lf 3375445) (lf 9002983967960930648086) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 1135001674700914718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 1144031966787190860) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127590605) (lf 74772159791112) (lf 139104127590605) (lf 139104127590605)) (node (lf 774706001822973982) (lf 8560262118987189125158) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 11208417415) (lf 139650057658420) (lf 1071975465952673872) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 138549740027944) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441649815) (lf 85221681004558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 9076536752677232869390) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 131955757334595) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 7896026214343152943150) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980353237) (lf 891803996086911014) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 9002902902068126203924) (lf 3211559) (lf 3211559))) (node (node (lf 10478020865789331144716) (lf 1135006072613273628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 1144024268729286710) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 138004279394384) (lf 15638257863) (lf 15638257863)) (node (lf 3309929) (lf 891813892295540772) (lf 3309929) (lf 3309929))) (node (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 17047486542) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 134149546344456) (lf 132507192058031) (lf 132507192058031)) (node (lf 131952335372318) (lf 15972810800) (lf 131952335372318) (lf 131952335372318))))) (node (node (node (node (lf 1204357) (lf 139651064332328) (lf 108863999836230) (lf 1204357)) (node (lf 828755251310133384) (lf 1008922875367424030) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 17047617760) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 138551887462467) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 1144013272941756460) (lf 16308936883) (lf 16308936883)) (node (lf 5973385289) (lf 101165002874900) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 17047716035) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499755) (lf 1008923975952810030) (lf 499755) (lf 499755)) (node (lf 876647) (lf 138004279394352) (lf 876647) (lf 876647)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567))) (node (node (lf 1351843) (lf 131951864954908) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1144026468960534600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 6124958618387998687240) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 774704902311346204) (lf 9076770951952484466724) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 2483101701) (lf 139649520787500) (lf 13288210502) (lf 2483101701)) (node (lf 59926672416805) (lf 7527046293573482151976) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771155) (lf 137997836746760) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980596) (lf 118756651761676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472325) (lf 139651667558467) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 1008918478260371500) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007711) (lf 85222218137622) (lf 1007711) (lf 1007711)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))) (node (node (lf 118208171532435) (lf 7527028272577902870556) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 1144024268595068980) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 13288824902) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 972878684648833046) (lf 3227975) (lf 3227975))) (node (node (lf 99517413499013) (lf 6346436652957855711262) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 139654084493384) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194458083372) (lf 90169080578056) (lf 1639370194458083372) (lf 1639370194458083372)) (node (lf 123158389817372) (lf 1071957877524906022) (lf 123158389817372) (lf 123158389817372)))) (node (node (node (lf 2617368583) (lf 138551552753710) (lf 134154915053656) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1135006073418580008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 101165472776204) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 675618012652552206) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671480967) (lf 123159530987604) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 1144031964639707180) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 972867689868099620) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 972878684514615316) (lf 3359007) (lf 3359007))) (node (node (lf 153933104447496) (lf 7379481341585722294300) (lf 153933104447496) (lf 153933104447496)) (node (lf 12684992669) (lf 1008923976355463220) (lf 12684992669) (lf 12684992669)) (node (lf 1099008067021611172) (lf 108862053679174) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3359063) (lf 828753601907441700) (lf 3359063) (lf 3359063))) (node (node (lf 100616656707719) (lf 783713201815928862) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 138554572898380) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 891813890416492552) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 810734798842003486) (lf 108863999754288) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 1122313) (lf 963870386754863158) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 1144031964371271720) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 16845488142) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664527037) (lf 747675608838094862) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013723795) (lf 139652339359830) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7822320302841473335342) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 1044926383417786406) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 9002983966861419020308) (lf 3457321) (lf 3457321))) (node (node (lf 10537312397) (lf 1008906382558543900) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 1080976072969388086) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 138004682096720) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1071957877390688292) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 1080963976730689566) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 1008923978502946900) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144046262788374758) (lf 9076770936559321677832) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 138549068849182) (lf 1044943972181000240) (lf 138549068849182) (lf 138549068849182))))) (node (node (node (node (lf 1204359) (lf 900814494413422636) (lf 1071965575314260038) (lf 1204359)) (node (lf 1044936279962452104) (lf 1008923974879068190) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14295916691) (lf 698140414741495816) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 101164465389580) (lf 7852679221) (lf 7852679221))) (node (node (lf 1155085) (lf 139651400097864) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7822239236948668891180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509781) (lf 85222083919892) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 129751902421006) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519248516) (lf 7379409283991684235292) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1007659) (lf 131956429144110) (lf 1007659) (lf 1007659)) (node (lf 1892581) (lf 138005084799024) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 101165136478230) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 1080980469271134236) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 139651399139400) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080992018976014504) (lf 828743704423596040) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 810733699330375708) (lf 101166210220070) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 9463472261) (lf 900815587818102830) (lf 130855172161606) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 1135001675372003368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237781) (lf 1130531058946473992) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 891789697402585100) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 117653516173379) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 954857684640317484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 3326223) (lf 9002749779680795328532) (lf 3326223) (lf 3326223))) (node (node (lf 118209782210711) (lf 6641602571436743295004) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 1135019268363616308) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 14496784472) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 108861718052886) (lf 3440973) (lf 3440973))) (node (node (lf 8412490009117514285188) (lf 1080956280149180446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 138552155947084) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 828753600028393480) (lf 139104127639757) (lf 139104127639757)) (node (lf 138549405122588) (lf 127554489745446) (lf 138549405122588) (lf 138549405122588)))) (node (node (node (lf 4765048839) (lf 98961281540148) (lf 134155988795496) (lf 4765048839)) (node (lf 26941189349391) (lf 900812289685913640) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511405016791359471638) (lf 85221547048972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913369) (lf 8781325797102559870990) (lf 7986913369) (lf 7986913369))) (node (node (lf 96217938911367) (lf 138552693514324) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437260579116744491030) (lf 138554572636204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1098979474081218580) (lf 3490079) (lf 3490079))) (node (node (lf 237595) (lf 1080959578549895196) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 138553498959924) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535)) (node (lf 3539287) (lf 8560036937906308562980) (lf 3539287) (lf 3539287))) (node (node (lf 127005875364007) (lf 1135002774212558878) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 138552692867150) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 1062950676256882696) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 918821190502998046) (lf 129754720993328) (lf 918821190502998046) (lf 918821190502998046)))) (node (node (node (lf 9740205152082650513412) (lf 138550680248374) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 138554572603432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 137998239399950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548160517701820) (lf 9529851918) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946329107) (lf 16107962435) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 1135017068937674798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 1130537658029604902) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 9076897043945958047764) (lf 3457327) (lf 3457327))) (node (node (lf 10551960965571011592206) (lf 7896107269240841109532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926021685296) (lf 1008922876978036790) (lf 175926021685296) (lf 175926021685296)) (node (lf 9076870068535266164902) (lf 1130533263338471512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 127554355527716) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128457) (lf 1135017067863932958) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523106831) (lf 138553499222100) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983726) (lf 81373255860236) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 774711505823563816) (lf 129749620490288) (lf 774711505823563816) (lf 774711505823563816))))) (node (node (node (node (lf 1335435) (lf 954857689941966892) (lf 129754720993360) (lf 1335435)) (node (lf 15772000427) (lf 131956429013022) (lf 15772000427) (lf 15772000427)) (node (lf 8929188018558074372242) (lf 1130494775062216712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 972854491231944716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 42334217805837) (lf 963882481382768716) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 900814488709169196) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687700) (lf 738675561106538518) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211529) (lf 7969885230639977381902) (lf 3211529) (lf 3211529))) (node (node (lf 5838659603) (lf 1008893188418813980) (lf 5838659603) (lf 5838659603)) (node (lf 1548459) (lf 139654084280366) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 108864000450630) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 972859988790083606) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 1080981568782778396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1144030867007111240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 8559955857719852957704) (lf 15906726091) (lf 15906726091)) (node (lf 918820090991370268) (lf 972868784883105830) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 11074117765) (lf 954858789453594670) (lf 15570108496) (lf 11074117765)) (node (lf 130303739125901) (lf 783718699374067752) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406036) (lf 1107970729612066824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805995245751) (lf 1062926485121794060) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43432789794827) (lf 16912072771) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460773) (lf 139649520091180) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 3473689) (lf 9932505108) (lf 3473689) (lf 3473689))) (node (node (lf 963870386419851410) (lf 774704903049543708) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499757) (lf 123157382545460) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 16846225512) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 129752439291926) (lf 3457359) (lf 3457359))) (node (node (lf 30239724216359) (lf 7527046288075924013086) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 1080980472492359756) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917)) (node (lf 139648446259228) (lf 972868784883367974) (lf 139648446259228) (lf 139648446259228)))) (node (node (node (lf 13355786375) (lf 123157382455348) (lf 972886377069412422) (lf 13355786375)) (node (lf 25841409253391) (lf 1144024267789762600) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748119) (lf 1107970729880502284) (lf 119311441748119) (lf 119311441748119)) (node (lf 958569) (lf 90169483231246) (lf 958569) (lf 958569))) (node (node (lf 1171593) (lf 139652204494915) (lf 1171593) (lf 1171593)) (node (lf 101717107957927) (lf 1008905284254859310) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 101166211096614) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 127553281785876) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 7527082315773431414812) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 900819986267308086) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 891802890870849572) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 1008905283181117470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 138552827101262) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 118756383326216) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 963857187447791646) (lf 655408) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 13490004101) (lf 109956397858883) (lf 13490004101) (lf 13490004101)) (node (lf 3288719405) (lf 783720898397323308) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678910) (lf 1044913185855242254) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46732801187861) (lf 16913268931) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 963865983540903982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 1269808) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 90170020102166) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 1144024266984456220) (lf 12819095703) (lf 12819095703)) (node (lf 1630403) (lf 131956429209654) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 1071984265065775208) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402149) (lf 7896125284738862252062) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644899552838074382) (lf 139654889898068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175186156) (lf 6051207673089068548108) (lf 16175186156) (lf 16175186156)) (node (lf 963862690173468712) (lf 1071975465952673840) (lf 963862690173468712) (lf 963862690173468712)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138549740724264) (lf 15839199340) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 131951999172638) (lf 128105521160357) (lf 128105521160357)) (node (lf 184723389923400) (lf 139654084608086) (lf 184723389923400) (lf 184723389923400)) (node (lf 16443662547) (lf 828752500785184780) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 123158725681224) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 81372115238932) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 972878684111962126) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 17047617699) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630952) (lf 1080980470479093806) (lf 12416630952) (lf 12416630952)) (node (lf 15101305049) (lf 16844980272) (lf 15101305049) (lf 15101305049)) (node (lf 3522869) (lf 747680004737122326) (lf 3522869) (lf 3522869))) (node (node (lf 15033680028) (lf 1080976071224557596) (lf 15033680028) (lf 15033680028)) (node (lf 56630687948871) (lf 918844280381472840) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474212521) (lf 1130538762775740532) (lf 128108474212521) (lf 128108474212521)) (node (lf 711654507528044572) (lf 8560262117887677497380) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 1089541) (lf 123156845584428) (lf 1108004267937939544) (lf 1089541)) (node (lf 26941055131685) (lf 139654889455646) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 16845438984) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664330421) (lf 1062950676525318156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13758472331) (lf 138552156643404) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 1144024268058198060) (lf 101716973740181) (lf 101716973740181)) (node (lf 761939) (lf 16845553686) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 828744804740546580) (lf 3178765) (lf 3178765))) (node (node (lf 30238650327059) (lf 6420223628153316507676) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 7822320306140008218676) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 130854233006190) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 12349259798) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 138554572505116) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 138553499123784) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 675614716265152520) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 963856087936163868) (lf 101166210482214) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 2617319431) (lf 123156979802158) (lf 127557845188696) (lf 2617319431)) (node (lf 1062952877763674276) (lf 7527082322370501181480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 81373390077966) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9961593105864873598982) (lf 963886874261880899) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002839869819446395028) (lf 1008923975818592300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 11007123492) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 12349243412) (lf 3473693) (lf 3473693))) (node (node (lf 5972877333) (lf 1135001674566696988) (lf 5972877333) (lf 5972877333)) (node (lf 12685058221) (lf 1080980470881746996) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 16846323828) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 9003056025554968707094) (lf 3391829) (lf 3391829))) (node (node (lf 100617059377319) (lf 1144008873955655710) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839325832) (lf 131956429389900) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 972852292208689160) (lf 139104127590573) (lf 139104127590573)) (node (lf 783715955963707422) (lf 8707836071577133973542) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 13355901063) (lf 139650056871988) (lf 1099005860212703312) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 1080980470076440616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415255) (lf 101165472792590) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 747675606690611214) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 131955758227542) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1008906383766503470) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 1044916484390387732) (lf 3227943) (lf 3227943))) (node (node (lf 10478164980977407000588) (lf 1144013271868014620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 918834384776822838) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 129752774836304) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 972878685588357156) (lf 3342697) (lf 3342697))) (node (node (lf 57727112241189) (lf 7527091324072197799966) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137707210) (lf 16913399886) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735727) (lf 135249057988616) (lf 140203907735727) (lf 140203907735727)) (node (lf 131951999082526) (lf 16509747248) (lf 131951999082526) (lf 131951999082526))))) (node (node (node (node (lf 1335429) (lf 783720904101576748) (lf 972886383511928902) (lf 1335429)) (node (lf 1044936279962468516) (lf 1080980469405351966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839151123) (lf 17047716064) (lf 5839151123) (lf 5839151123)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 138551888470088) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 10403086356) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 9530114062) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 6198817663272125448220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516147) (lf 1080981569990737966) (lf 516147) (lf 516147)) (node (lf 843843) (lf 129752774836272) (lf 843843) (lf 843843)) (node (lf 3506487) (lf 747680006884605974) (lf 3506487) (lf 3506487))) (node (node (lf 1368227) (lf 138548934721564) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 963880277192065096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855486620552901755048) (lf 639585917098639368) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 783715955829489692) (lf 8781695104366632828964) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1409392645) (lf 139651064365100) (lf 118760544075846) (lf 1409392645)) (node (lf 59926672416781) (lf 774711500119310376) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 972862740790706184) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 127552744914956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11611119757) (lf 139651668533324) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447589) (lf 1080976072298299436) (lf 103916265447589) (lf 103916265447589)) (node (lf 680011) (lf 972859991139221526) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 738671705970737172) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 7822176177757792567324) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 7822338320538517733428) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 16845946950) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 1062950677196406806) (lf 3293511) (lf 3293511))) (node (node (lf 125906229502117) (lf 6420223629252828135454) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 139654889799752) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 7305649318299359805448) (lf 139104396091627) (lf 139104396091627)) (node (lf 131952335355932) (lf 108862791794726) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 4764852231) (lf 139649655005230) (lf 135254426697816) (lf 4764852231)) (node (lf 1062952877763625100) (lf 7896026211044618059816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151174) (lf 10403020812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050110474928310) (lf 828744804337893390) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11745222791) (lf 131955623747668) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 131956429127724) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 1044936278552674324) (lf 3408159) (lf 3408159))) (node (node (lf 153937533648916) (lf 783712102304301084) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980091053) (lf 1080981570393391156) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 138001997496390) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 91270471270436) (lf 3408215) (lf 3408215))) (node (node (lf 127005875314855) (lf 7822203200455068467230) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 139654084526156) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 101164197216264) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 819744752982736926) (lf 12348686384) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 2751537159) (lf 963870381587324982) (lf 2751537159) (lf 2751537159)) (node (lf 131404458745999) (lf 131956429094952) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548161054703836) (lf 7969741115451901263886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161207443) (lf 139652338729027) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 7896107279136445759534) (lf 135801968418967) (lf 135801968418967)) (node (lf 9298167940976408625308) (lf 1062940781927301158) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3391789) (lf 9003056024455457079316) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 1080963976596471836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019320927797406) (lf 954863182198456374) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577781959) (lf 138005084799056) (lf 16577781959) (lf 16577781959)) (node (lf 3309935) (lf 108862657576996) (lf 3309935) (lf 3309935))) (node (node (lf 26940786647049) (lf 1135007172259135518) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 1080981572540874836) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080995317913796782) (lf 78074720927756) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 139648916766750) (lf 1062958370958917680) (lf 139648916766750) (lf 139648916766750))))) (node (node (node (node (lf 1335431) (lf 918828892922937388) (lf 1107994372333289542) (lf 1335431)) (node (lf 3154485291) (lf 1080981568916996126) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 9395634188) (lf 7852564533) (lf 7852564533))) (node (node (lf 24740957888523) (lf 112163272900684) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 1008906383632285740) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 1044920335634071572) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 138553498910766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 135250333057072) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 10066722838) (lf 3506491) (lf 3506491))) (node (node (lf 29140078370853) (lf 1135023664799580188) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 1008922878185996360) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227)) (node (lf 819744752848519196) (lf 11140464678) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 10000343173) (lf 918829992434565166) (lf 134153707094086) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 1144008874626744360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 1071941932593037320) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552835717) (lf 15033024579) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 963864884029276204) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 91269397528596) (lf 3375385) (lf 3375385))) (node (node (lf 118209782145159) (lf 6715389547731715719196) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 1144026467618357300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 14496522328) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 10066984982) (lf 3457357) (lf 3457357))) (node (node (lf 8412526037914533249156) (lf 1144006674932367390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 139651667574860) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725)) (node (lf 138548934631452) (lf 129753513033766) (lf 138548934631452) (lf 138548934631452)))) (node (node (node (lf 9597689991) (lf 954862087988478004) (lf 135255500439656) (lf 9597689991)) (node (lf 26941189316623) (lf 7896107275837910876200) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 1044920335097200652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974953) (lf 6125057700878335901710) (lf 974953) (lf 974953))) (node (node (lf 783713206178758790) (lf 138552692867139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578646) (lf 139654084263980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 1107975678689460260) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 108861583835156) (lf 3522847) (lf 3522847))) (node (node (lf 253979) (lf 1135002774078341148) (lf 253979) (lf 253979)) (node (lf 516151) (lf 139653010587700) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 8707610890496253411364) (lf 3359067) (lf 3359067))) (node (node (lf 6715398561535624495238) (lf 1144009973467299870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053954476615417994) (lf 139652204494926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1071957875511640072) (lf 1957999) (lf 1957999)) (node (lf 86866653634590) (lf 130854232637488) (lf 86866653634590) (lf 86866653634590)))) (node (node (node (lf 11342520455) (lf 138550679461942) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 139654084231208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 972862741193359374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 891790796242944014) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3557007381) (lf 16107962563) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 1144024268192415790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6375989279) (lf 12348424219) (lf 6375989279) (lf 6375989279)) (node (lf 3506479) (lf 6125057705276382412822) (lf 3506479) (lf 3506479))) (node (node (lf 10551960982613777399830) (lf 1008916278163341340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1080980471015964726) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1071975468972752984) (lf 1908841) (lf 1908841)) (node (lf 3375481) (lf 129753378816036) (lf 3375481) (lf 3375481))) (node (node (lf 10920940892388331929608) (lf 1144024267118673950) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 61028331806735) (lf 139653010849876) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107241) (lf 666609716033650700) (lf 132507192107241) (lf 132507192107241)) (node (lf 783718705078321192) (lf 130849266335792) (lf 783718705078321192) (lf 783718705078321192))))) (node (node (node (node (lf 1597579) (lf 954857684640227372) (lf 130854232637520) (lf 1597579)) (node (lf 11745452171) (lf 138553498779678) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 85221278351368) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1098955282677366796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887652997285959254020) (lf 963882476215304259) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363464594523139899412) (lf 7822320301741961707564) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311374647496) (lf 747682760361295894) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227913) (lf 1071934784022380558) (lf 3227913) (lf 3227913))) (node (node (lf 3691241495) (lf 1080950782456741916) (lf 3691241495) (lf 3691241495)) (node (lf 1548443) (lf 139654889586734) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 12349300816) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 1044917583901753366) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 1144031963565965340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1008923977697640520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 6124994647185017716744) (lf 15906726059) (lf 15906726059)) (node (lf 85767142006812) (lf 1044926379994775590) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 11074183301) (lf 954858784151855150) (lf 15838576720) (lf 11074183301)) (node (lf 103915460010125) (lf 1008901985317273640) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109332) (lf 1130538755527983112) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204310323415) (lf 1107962482066587660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43433863667727) (lf 16913031246) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 1008922876306948140) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1130494776941264932) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 81369229557780) (lf 3490073) (lf 3490073))) (node (node (lf 963870385950048390) (lf 7822194192156302082076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499741) (lf 131953475567668) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 15838961772) (lf 7852564517) (lf 7852564517)) (node (lf 3178833) (lf 1044917583902015510) (lf 3178833) (lf 3178833))) (node (node (lf 88858040197222780681601030) (lf 7822194193255813709854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 1144030867275546700) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 101164196954120) (lf 139104396091597) (lf 139104396091597)) (node (lf 139651064234012) (lf 1044926379995037734) (lf 139651064234012) (lf 139651064234012)))) (node (node (node (lf 10134610055) (lf 123158390014004) (lf 1062958370958999622) (lf 10134610055)) (node (lf 61026049777679) (lf 1135019267558309928) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 698140415144149006) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597337) (lf 7305649321597894688782) (lf 7852597337) (lf 7852597337))) (node (node (lf 1155209) (lf 123159664312387) (lf 1155209) (lf 1155209)) (node (lf 101717107957911) (lf 7379517380278345973806) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 138001058676774) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 129752305074196) (lf 3260709) (lf 3260709))) (node (node (lf 1269907) (lf 810733700068573212) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1008916279908171830) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663)) (node (lf 3342691) (lf 972867685371478052) (lf 3342691) (lf 3342691))) (node (node (lf 8486322024707295297670) (lf 1080962877219045406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285802504266) (lf 139652338729038) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203907735787) (lf 127552476479496) (lf 140203907735787) (lf 140203907735787)) (node (lf 123156242350110) (lf 14496235568) (lf 123156242350110) (lf 123156242350110)))) (node (node (node (lf 13490266249) (lf 109964249645128) (lf 13490266249) (lf 13490266249)) (node (lf 3288719401) (lf 1008901985585709100) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443547838) (lf 1062927584633159694) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99516339626131) (lf 17047486627) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 131953072914478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 2056240) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 7305649325995941199894) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140077751713934) (lf 918820091125661724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 138553498976310) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1108013062084804712) (lf 132506789404841) (lf 132506789404841)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 1080976071358775326) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523156041) (lf 131956429471830) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175186152) (lf 675616913140924428) (lf 16175186152) (lf 16175186152)) (node (lf 123156577935400) (lf 13289062470) (lf 123156577935400) (lf 123156577935400)))))) (node (node (node (node (node (lf 1106053) (lf 138551552704552) (lf 15973417070) (lf 1106053)) (node (lf 128104447385737) (lf 138549068939294) (lf 128104447385737) (lf 128104447385737)) (node (lf 184723389907016) (lf 139654889914454) (lf 184723389907016) (lf 184723389907016)) (node (lf 16443662515) (lf 90169349013516) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 131954817695811) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 101165002088468) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 1062950676659535886) (lf 3219847) (lf 3219847))) (node (node (lf 117110136348821) (lf 17047716003) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416614568) (lf 1135023666007539758) (lf 12416614568) (lf 12416614568)) (node (lf 123709958095064) (lf 118757658394672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 1144026466007744540) (lf 303139) (lf 303139)) (node (lf 98530627489893313900199942) (lf 7822338331533634011208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789159081) (lf 76974940848136) (lf 132506789159081) (lf 132506789159081)) (node (lf 756694358065217564) (lf 8707836070477622345764) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 872488965) (lf 123158389948460) (lf 1071984267011932264) (lf 872488965)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 891797947497889800) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134705544077493) (lf 108861046964236) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537246853) (lf 138552155930691) (lf 10537246853) (lf 10537246853)) (node (lf 99517816152213) (lf 7822338316140471222316) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 891797948437413910) (lf 1007709) (lf 1007709)) (node (lf 3195149) (lf 82473304375316) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 6641584557038233780252) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 1080973873811882036) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 138004682702958) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 891813891356016662) (lf 3162439) (lf 3162439))) (node (node (lf 99517145063557) (lf 139654084132892) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 139653010751560) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 738665108900970504) (lf 1941613) (lf 1941613)) (node (lf 123156242333724) (lf 1044936279760633894) (lf 123156242333724) (lf 123156242333724)))) (node (node (node (lf 4764803079) (lf 123158389964846) (lf 129756868477016) (lf 4764803079)) (node (lf 1062944631225090188) (lf 7822230227550390878248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 747682759690207244) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 9002677718788222386190) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671480971) (lf 123159530725460) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 1080981569856520236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 891802896575283236) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 891813891221798932) (lf 3490077) (lf 3490077))) (node (node (lf 5972877321) (lf 1144008873821437980) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 1135023666410192948) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 16510050422) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 8781713111068560949270) (lf 3424597) (lf 3424597))) (node (node (lf 96218610196615) (lf 7379481342685233922078) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874296258696) (lf 138553499156556) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127393965) (lf 1044909887320358920) (lf 139104127393965) (lf 139104127393965)) (node (lf 783713201077731358) (lf 8781623047872106397734) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 13356032135) (lf 954863187500105782) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 1135023665604886568) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 138001058480142) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 828753600431046670) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 138552827732054) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1135007173332877358) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 91269867634726) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 1062930883168305172) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038606868) (lf 7527091322972686172188) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 7896125297933001785398) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 138004547862608) (lf 16577847527) (lf 16577847527)) (node (lf 3195245) (lf 1044936279626416164) (lf 3195245) (lf 3195245))) (node (node (lf 26940786663433) (lf 819741998834958366) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960038027404) (lf 17047617614) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203773485231) (lf 891787498379329544) (lf 140203773485231) (lf 140203773485231)) (node (lf 131954482855966) (lf 108857020432432) (lf 131954482855966) (lf 131954482855966))))) (node (node (node (node (lf 1597573) (lf 810742501865848876) (lf 1044943977549987910) (lf 1597573)) (node (lf 1044928033423917192) (lf 1135023664933797918) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 17047716080) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 139651399835720) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 7527091331768779194412) (lf 16308953267) (lf 16308953267)) (node (lf 729173) (lf 16845537300) (lf 729173) (lf 729173)) (node (lf 3449251) (lf 118756785979406) (lf 3449251) (lf 3449251))) (node (node (lf 954862087519248530) (lf 6346391615862070296604) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516139) (lf 1135024765519183918) (lf 516139) (lf 516139)) (node (lf 843811) (lf 130852286480432) (lf 843811) (lf 843811)) (node (lf 3359035) (lf 8707610882799672016918) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 139648446349340) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 131954817744968) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 828740405888663560) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 783712101566103580) (lf 9076843009546522525732) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 2483134469) (lf 819750800632234030) (lf 127556637229126) (lf 2483134469)) (node (lf 59926403915789) (lf 1008900885805629480) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319253) (lf 1130522262853320712) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 129751768203276) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13758603405) (lf 116553870327875) (lf 13758603405) (lf 13758603405)) (node (lf 103916265447573) (lf 1135019267826745388) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007699) (lf 1044920335768289302) (lf 1007699) (lf 1007699)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488007) (lf 1080956280014962716) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 7896125296833490157620) (lf 1400987) (lf 1400987)) (node (lf 1597603) (lf 1269840) (lf 1597603) (lf 1597603)) (node (lf 3342663) (lf 1071957876451164182) (lf 3342663) (lf 3342663))) (node (node (lf 6641602578041397330052) (lf 7379454321087469649950) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333810761) (lf 954875276826361932) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057873101) (lf 8707601867903835865096) (lf 132507057873101) (lf 132507057873101)) (node (lf 131951864864796) (lf 11140726822) (lf 131951864864796) (lf 131951864864796)))) (node (node (node (lf 2617434119) (lf 900818886352986164) (lf 129757942218856) (lf 2617434119)) (node (lf 1433647) (lf 1008906383363850280) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 16845471756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974965) (lf 82472901722126) (lf 974965) (lf 974965))) (node (node (lf 11745353871) (lf 131955623100483) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 138553498894380) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 1130531060825522212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 1062950677062189076) (lf 3440927) (lf 3440927))) (node (node (lf 153937533648904) (lf 7822203199355556839452) (lf 153937533648904) (lf 153937533648904)) (node (lf 16980091037) (lf 1144031965176578100) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167)) (node (lf 3424599) (lf 7305658340891777351716) (lf 3424599) (lf 3424599))) (node (node (lf 127004935774343) (lf 1008901984646184990) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772262603) (lf 139654889832524) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 972878683709308936) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 900806791725080606) (lf 118759604551728) (lf 900806791725080606) (lf 900806791725080606)))) (node (node (node (lf 4899020805) (lf 123157517459510) (lf 4899020805) (lf 4899020805)) (node (lf 855780147877691534) (lf 138553498861608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122609976533143) (lf 1130512367651176462) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054703804) (lf 8560036925811680657422) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7748434236364146507923) (lf 16107962403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1008916279371300910) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 9076843000750429503508) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 1144014371379658780) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 963870381587415094) (lf 516145) (lf 516145)) (node (lf 16577781927) (lf 135250333057104) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 11006509092) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128485) (lf 1144014371513876510) (lf 57727649128485) (lf 57727649128485)) (node (lf 129757137707148) (lf 1144031967324061780) (lf 129757137707148) (lf 129757137707148)) (node (lf 1144046262788374702) (lf 8559928838321111941132) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 139648580476958) (lf 118753162035248) (lf 139648580476958) (lf 139648580476958))))) (node (node (node (node (lf 1597575) (lf 918841537910636588) (lf 118759604551760) (lf 1597575)) (node (lf 11745468587) (lf 1135024764445442078) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 1130493675550572552) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 891789696731316236) (lf 7852433461) (lf 7852433461))) (node (node (lf 42333143932939) (lf 954875282128011340) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 1135007173198659628) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 1130531059751780372) (lf 123709622509769) (lf 123709622509769)) (node (lf 3383707) (lf 135249460641806) (lf 3383707) (lf 3383707))) (node (node (lf 2080563219) (lf 7822131141761518780444) (lf 2080563219) (lf 2080563219)) (node (lf 1564861) (lf 139653010538542) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1507483) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 891795194289455126) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 1144030864054321180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789314) (lf 1080980472223924296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 7305577260705321746440) (lf 7449976939) (lf 7449976939)) (node (lf 819740898585133084) (lf 891803990382477350) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 11074084997) (lf 95668451000366) (lf 135253218738246) (lf 11074084997)) (node (lf 95119232770189) (lf 7379481348182792060968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269854716114) (lf 1130534357481406472) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421719) (lf 8707754992490189996044) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7527046286980775231620) (lf 15033983054) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 123156845674540) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 1098963531296833558) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 747678907372978196) (lf 3408153) (lf 3408153))) (node (node (lf 819742003734659206) (lf 7379472334386467536924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 954862082686828596) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 16846094424) (lf 7852597349) (lf 7852597349)) (node (lf 3539277) (lf 118757322850326) (lf 3539277) (lf 3539277))) (node (node (lf 8412526040113556504708) (lf 6420241643651337650206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 7896161338824648720460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091621) (lf 7305658325498614562824) (lf 139104396091621) (lf 139104396091621)) (node (lf 138551552606236) (lf 135251071254566) (lf 138551552606236) (lf 138551552606236)))) (node (node (node (lf 10134560903) (lf 963869287243235380) (lf 134156257230956) (lf 10134560903)) (node (lf 61026184060967) (lf 1008916278968647720) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748167) (lf 1062934733606715404) (lf 119311441748167) (lf 119311441748167)) (node (lf 974937) (lf 738668407435853838) (lf 974937) (lf 974937))) (node (node (lf 9597722761) (lf 138552693776468) (lf 9597722761) (lf 9597722761)) (node (lf 11437512780695877238806) (lf 139654889570348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241755165) (lf 91269867372582) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 9932767252) (lf 3178789) (lf 3178789))) (node (node (lf 221195) (lf 1144009973333082140) (lf 221195) (lf 221195)) (node (lf 516143) (lf 139654084329524) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (node (lf 3539291) (lf 101166076002340) (lf 3539291) (lf 3539291))) (node (node (lf 8486322024707362447522) (lf 810734799580200990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 123159664312398) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 108860778528776) (lf 61030076637231) (lf 61030076637231)) (node (lf 954852741804097566) (lf 135252279214128) (lf 954852741804097566) (lf 954852741804097566)))) (node (node (node (lf 13490004103) (lf 139650191876150) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664227982) (lf 139654889537576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310388927) (lf 78070694674446) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704491029) (lf 16913268899) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 7896125293534955274286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 12349300784) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 738672805482364950) (lf 3178801) (lf 3178801))) (node (node (lf 10551960982613777399822) (lf 1080973872201269276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 1008923976489680950) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 1130537661385048152) (lf 7047028777) (lf 7047028777)) (node (lf 3424633) (lf 130852890460196) (lf 3424633) (lf 3424633))) (node (node (lf 101716168335525) (lf 918821190637289502) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 138554572963924) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507124990184) (lf 8707529812508821061644) (lf 132507124990184) (lf 132507124990184)) (node (lf 918826693899681832) (lf 1044953867785797680) (lf 918826693899681832) (lf 918826693899681832))))) (node (node (node (node (lf 1335443) (lf 963864889196724268) (lf 1044953873154637912) (lf 1335443)) (node (lf 15772016811) (lf 139653010407454) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262711230546) (lf 137997836484616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 134706483601589) (lf 1107962482066325516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9887797121270128132100) (lf 123158993854540) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716799950764785684) (lf 7896107278036934131756) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123159866687688) (lf 85222217875478) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293449) (lf 8560262105793049591822) (lf 3293449) (lf 3293449))) (node (node (lf 5838725143) (lf 1134993977985187868) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 1008906384169156660) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 16845832272) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1062931982679670806) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044026257412) (lf 131956428996636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 1080981571735568456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 828744803935240200) (lf 16040943819) (lf 16040943819)) (node (lf 954852741669879836) (lf 1062940778772693030) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 1105927) (lf 963865988708352046) (lf 15972810832) (lf 1105927)) (node (lf 130304812884133) (lf 1080959579355201576) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364884) (lf 698136016963354636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 8707836057283482812428) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9961448981879698046982) (lf 17046290499) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 1080980470344876076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 90170355744804) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 972858889278455828) (lf 3375389) (lf 3375389))) (node (node (lf 963870386419851398) (lf 7895981168451274506268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 138550545334324) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 16846258284) (lf 15906709733) (lf 15906709733)) (node (lf 3244369) (lf 1062931982679932950) (lf 3244369) (lf 3244369))) (node (node (lf 88859811084653856798556166) (lf 1008900885134540830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 1080981572004003916) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091565) (lf 9127198728) (lf 139104396091565) (lf 139104396091565)) (node (lf 756694358199435294) (lf 1071947978161913894) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 11208351879) (lf 131953476263988) (lf 1098987168514834502) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 1144026466813050920) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881943) (lf 738675560569667598) (lf 122610110881943) (lf 122610110881943)) (node (lf 860249) (lf 7969732108252646506510) (lf 860249) (lf 860249))) (node (node (lf 9530605704) (lf 123159665205334) (lf 9530605704) (lf 9530605704)) (node (lf 105015777091751) (lf 819750794927980590) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 11141341222) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 891794095449096212) (lf 3309861) (lf 3309861))) (node (node (lf 1269899) (lf 1008905283046899740) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 1080973873946099766) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 138003205521488) (lf 16040927463) (lf 16040927463)) (node (lf 3178857) (lf 1044925280483147812) (lf 3178857) (lf 3178857))) (node (node (lf 1384489) (lf 1135006072747491358) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493458444) (lf 16107962446) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090799) (lf 129751499767816) (lf 132507192090799) (lf 132507192090799)) (node (lf 123155906060318) (lf 15570108464) (lf 123155906060318) (lf 123155906060318)))) (node (node (node (lf 900812293645844612) (lf 954873077803057219) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703017) (lf 1080959579623637036) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 698140415546802196) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 12349194254) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117108525670547) (lf 17047486531) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974313) (lf 138550142681134) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967038111) (lf 108862053597232) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 7969732112650693017622) (lf 3391797) (lf 3391797))) (node (node (lf 1302685) (lf 7822338307344378200092) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 139653010604086) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 1071986464089030764) (lf 128108608430249) (lf 128108608430249)) (node (lf 3416479) (lf 8707755005684329529380) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160359) (lf 1144026466141962270) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513254010252525640) (lf 138553499238486) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16175169768) (lf 828744804203675660) (lf 16175169768) (lf 16175169768)) (node (lf 123158389915688) (lf 1507408) (lf 123158389915688) (lf 123158389915688)))))))
set_option maxRecDepth 524288 in
private def p30334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a126c0c70045091e123831b049946ee02d90c0a3730204061511183d244428dbc05b236b15a486042fb87760dec23082faa36716642e4507986c241e20edc1fd00b2063488a856b04ce09a40ed51b180b207f48b246e98e2e1ba20edc1db235f0b6c19a51118312095c888510fa21e15e2858c18d05e242c28a5d14b0af146b6127813b02de03128d5c2e7060946a60c682e70ade075a8b2c18d22c944be2b6912e8e8b1dfc3a25081a1020dca0e0c18903810776031818d05e207728d3c16b02151d2e0c6874aa34b13642835149831245223a5c2e50e95455e2a99156a347018485251658ade459234fc7590d3e01ca3b2c067214511b635087650af1119e2368466a26f019489b442d885a133a8d0c37b00ca11c41ce47678efa1d9a356c77b0d59467e3708280a33b00d403f519b82f204e2387c7810e1e0c528ccc3a100fd465e1a282c6a2af06240f39156a32b01cc2ae83750d421a7c38b87590e5e1b9c1c5812322b1464e3018644a3230fdc8c2918ca31f14fc2cc85f50b9946362aa83f707110e6e1bd8563077a0e6a8c5c18d0e95435e89c80c28883063486b443d887a12d42205189888604ea8c3c389230b030c8c1c6b10e55460628a85eca2ff15842c5510b865209ba370d10b0dc145f618d826ea2f711948bcc2e9027545de15b8306a2eb0ba418242a5855e0a9419a517384ae290a89bc56306f644da8b8c5050866128289bc3b9226d45be2908523004545b61ba82d1228a45648a8d1510e59119e23384ce85df181c19a42eb85d60bbc19a516b8bea458a8b4c18d03b5459e00c80b68bb7095c2ed516585ce076a8b1c5990bd945862fa855f0bd9457e2fa85eca2bb1b04366515b843e0cd28acc1890aba070286dc56521b5455e12a81bea2ab07142f7515386ea1564222838aa2a31d64373514f897e0f928a6c5250be5117e22f845b099d452e880875ea293095c0df447b8a4a18a223cc479097a11ea859c0672165451e1689130a28b1564225838aa2871d6434f514180ae01fa17dc56d00b60e7217cc2f906420bea89fc5410b1d44c60c49130a27b062412a81bf227702fc89cc6e50d631dcc358513788c60e7289ac00b000e04da899c007027144c62a9804f03810e5e1bd8396859301841cd42c585920c64162474b80ce1d2a897c461072d04fe25c84b306ca19f209dc13f002604ea318c18b007606ba316c0e50215174e31885170c59173e2e985150b9d19fe18f83170cfd1bbe3b786eea25b0854131512b85e20ba410651298c0618aa893c0e502711d9638b876485570aac085419b830e00bc117819a8c9b16642e846498c92147c32641dd8ade0772385c7790e1544961748474a24710443075121831e08640114727808e1c9a88fc0150a6144762ae838986ea0e223b8c37500a60e2a3b5c76b0ee1446e1438334a23306342b58530a22f17c434c40ed81da116c20d5107874e441a88ac1fd0ad601640ec511380e61b6636c877d0d351bee3b986faa22315e40df910f8be21d7a885c77b0ded441e883910b00e54436880873c8e4f0dd41c480730e4e442e3bd86988e8f1de43a351098a62199c30484cea20f0dd40c486e10e4e070431a838aa20b157c2c54777862a1c643c0870e8d1f1a3c3bb5103805e37ca880c77b0e4d43fe25d84cd07cd43f60c3819aa1f709bc2f650f988fa127287ac66721e943de35486daa1eb181426750f38c4a19c2878c0e5021943be280836b0cfd43b627083e6a1d7199427e86410cf943a60aa835d023a05d2873c15506be02f40bb50e58c42186c29850e388a21d3c367467389ce19ca089c6630ce219cc30185450a61043e087800b02251a1e0c580370a920ad410181b48d0b00143438684a1c3167c1ea439f80ca0e7a35cc7790d710e7e1bd84710ada0e7a86fc3690d0143762a181fb0b19436e0c682e503fe076a86cc3650cf5435e2b281daa1ab15042c550d3851e0cd2868c28705e9433e00c8138a19b039409e46818cca1a02865c217048531f663e8c7b099d43263b090c78efa1b62862c5632181430e01e82bd022102460af809087330dec1cc50c186f60e6a85fc5690ae209c2859c37b216542f627a8ab6a1771a4436850b98cca19fa85bc5990bd542d633281dd0ad615bc34050b38ae20e6a858c56f03b542be0c681dca15b039409b50ab820a03fc01150a9842e09d2853c4e1087142961bd839ea1470dec2b8839ea14306342b881dc8d531dcc35447398f021ce23b4c7730ed1427e30186288e0b136c1f346958d2a1c1284ec4dd21370d2484cc6630ce51d2e2b881da8e771e043a546918d221cea376c77f0dd9425e2c383c88ea31d6c3a8474f8d1e1d3a84ac7010ef21b0a33dc6650cf5424e10b82708b2715842c445918b22144c2c950918a3e14942f5508f8a2614542f5508d8ace191a845c2fd065209e2844c18f03220cd2843c217049142161e884cea1070d5483950818e361b063bf86c0a0ff06841a282428dff1dfc37f507d86fa0dfc267507b8902102c2115079850e41d283bc33d12f141d610b834506691a5e34b874b08a141ce14282d4a0e31b5c2f8c77b0dc117be2f7851d0be11c8e34a87228de71dbc37946f18f021bc2837c0e5004541b6207843aa0d71c64365c7810d951b4e3ad86d28d8f0d1412246938d261b1a834c3cf07c9419e2d2832f099d) (ReplayFast.packedGroup 6 0x159454d83f31ec646c489f8f80953739743ac80591bf6080403f80330aca294c7ac858f0a7e091c13f8a9a9bf71d6402c876f1cba39047b78efb00923db41f9916d1ee52e3608080ee8eb3396c7a687591ede0fcc7208e5d238e1cbc3748dfb01ba380c5c6855d009a049c8f24dfba38e1cac358804d07e63bdc12a80c30102295606e8dfa8eb31d648798f6c8eb3396c72e8e411ede441c8e18eaf01ba476c1f98f7d1e9e3d6c7048eab0aa6020452a811f0eb1476e7578a531d563d3402491db238e380c397811d0dd247960e182551eb1470e8838e5d1c823dbc8e18eaf0092077c06e91e51e9a44f408e8e02a3cb3df47a78f5b1c12154c77ec08123b13abe77e83f31d5d478e52a811f135d478612a81bea3bf080403f4e5d9cb639047b78e5d00b21dbc8ef82010aca01fc89f81d90066093c77d80491ec246c42c7853f1f020fcc7038f7501020f6c3594f819f02193c7c151df9cba01643b78e589cbb39047b791071cba037477d80491eda0fcc7b083050596381c7ac80811e9a1de62ae82550ef1477618b82fc800b001406146b38d66030a72ecf4d1ede390488381df23ba082477c80491ec63d5c1f9855d1cba47628eed1071cb339647b751db8aa615747be51d984aa419a780c55f0b1d3bd62b0858e8d67100c35987409d5f3bd40258efd1e023bdc0f48eaea3af2bec0938adea3ab12f428351cd8ac2464a8e5c28d01dd47267b38f4b03d23d5a002c6b10009455e26283e6a20f016c1cc50f380b61d7286bc50102f9422e27c85069993331c66484ce9ea70d848454e6386520bf2730c68b0dcd39067b780571c82002c0198e611ea604e40b78e6321ae396c1f9804d1c063d34858856503b2093c06286b10e560e242ac8f78a1af015c730875d1ed93d4e02b8e610eba39040058f6f0ef6441c09c4e619cc23d4c7b791c31cb53d4e72d8e6300ae3904005813d027205bc7308f6f0066435c5298f5305ca3d827a9ceab1e9a380e02691c70e561ac406080c5010209547014eab9efa3d3c0f48f5a9cc701e47204e6180ae0e6272cd0f31ed9390602b8f6f0732390403f81df040208247ab8f4b1cb23d8c2ae804b04aa0fcc7554e4180ae01fc02b83991ede3d4c06e8e4103fa39647b38f63009a397e2a883f322ad39061068e411eda0fcc73091c91cbe127c0c0917b0caa398a8e4ce61041a2e740c0813b05d219647314b9d89122e727a9c1df00ae0e647b791cb239a07f406e8f5323870fcc7b64eab837e1b9435880c31cbb020406e8e049c83077c7558e5d1e92470c89e8e41059643328e1d1c306ea395c7a48e030312447489e8081005a1cbc165868d01c204f2888c6cb02e93d4e8e591c91d560e948e18f532222383272ed1d51cba39548a2d14522394756202873d0be244048ea8f7d223a3d4a8ead1d31e9e470c2a88388a3a7012c12a8553037d47463898404a39f15a41ce51cd9ece0e947b151cb9cc20e9472e51c99eb60e947af516d8aa2455e1c49145a21a101289ed11d227345448ac511184aa02042ae90669d57397470480811e9e3d6c12a804b1d56030c07286b1027a1b9416581bca20f060424f50d7a1ae43ce1d28f72a1af015c1cc8f6c9d5f157412a877f8efe4472755cf5b1cba3d3c7578e0903120954025802d0102030c35786b10dca06f40df82cb0a1a04f40708684814302840114e41a3863ab47208eab216b471c2ae82550efd42468488644a0cf030c89c81be8f0309741fa8afc8eff1cbc37481be8efb15ac0ec477b9ee20e8c7b64779a1ae070a3b9c2cb02751dbe2b8839c8ebb158c1ce475b8ab6441a3acc04b22791d5e2a991108eab063485a473f8cd2419a39ac04122ad1c96029916c85570dd48a240e781ce0aaa38bc66321e5059e0a9816682e305540b8417782aa05da0ccc1870331067e0c3819e832f061c0cb419d830e06720b4c15302d1058e0a9816282cb054c0b2417582aa05d20b9c15502e5070e0c481c2837b06240de438b86ea0e2a0dfc189037d0e1e1ba8386871b0dd41c646d58e4a1b52364c7250d911af63ad86bc8d1b1c5c34646b38e2e1aca350c7170d411a2e3ac868a8e5b1d6439646ab8eb21aaa041c76f01051cc63b787348e2b1dbc39846eb8ede1baa380c7790e011a263bf86888e231e0438847078f021c1a389c7730e7d1a9e3be86a68d071dec34145118eba1442258c75709611c463aa84b0862b1c5418a46a38e260c52344c7110629020e3518082800b1a2400246838d060012345c68b00091a363468004a38f157402983f3071147162b48396a31b01348c6515980a64562164c37b059144560c69114a247199c891419b8a76066a076c37f01d94476029911c8cff13e433f51038062440a870c37d21c119ce3318672a1cf13d487350dd8aca4372077c15d01dd183e333860e8443063c11046798cca19e233ec6650cf907660c681d883af06340eb43d586fa0f520b6c15902d906de0c581b6836b062c0da41b1831606c20d9c18b036507560c681d48b4b19a42d246718cc619c2337c6630cdd19b6331866c873b0dec1ce429383220a4a20dc37f083506be0c581ae82fb056c0be46758cc619d2858c063216146862b691a0a1b7018c86d50eb86ca43aa877c66521dd428603390a0a38701340298e54a3830ca419182f4a37f008c29081d8a37b09ac2f7474b83fa)) (q (ReplayFast.packedGroup 6 0x1f42c383c4a3db057c0ad80d5049e47b240bc1b3031614640114815863a0cbc1248d3d097613341f692cd02ba057c40a881700454b4e96981e103da3062969ccbb03ce3052968d2d103de07a465d52d1999a078467552cf80fa083a966cc4d07b634ba965c22b18891c5e27183490e2d06c615a81b0a593026c0b452c78b5e16e429852c58e161c72961c6692583167c26752bf825604c401152bd88f211f420784a0a577103c24a8438a5730af495152b786fa0f9295ac5b70b5a14c2959c61d0c4614c2958c51f0a2618ba957c3c90786158c85252ad84560a82955c1c504e54aa62cd83d4a54f0d3c33852a5a1c2133a941c4eb250508d619d827b0469496e18d8317038e496a951c549036d4a860e3820a84ef13f433e427384ee0c8c1394235842a08d294fc5bd07c94a762f29296a3834704138529b8a8606da94cc4f9252f0da485c52958ade075a949c41701dd4a4625a8476a51f0cfc0ca82a0a51b151c0d952158a8a48542e6528b8c12106a369c2250539098e3698262a513151c0d846f58d121c2416946d38da61bd2943c1c504e14a162a485470ce94a0e1a79098a503102c2408450a4ff18e431f927d8b7649ee2d88530a4bf13741a684f906ca426433e90b90b6a497a933c34d24cd49d60549274a4f3068415f52778aca162293ac0a3004549ce0d0820aa4e30a1c161526f897e0faa936c5750cc11a5614f86950e9149ae26e8670a4d31c2c367526789ba493a932c56b03ad498e2f2836904e2498602f8274a4bf159c0894f9d83c63e7292ec1d124b7033413752598d921d2292bc547036949560d082c0a4a7103c23a525180be008a927c5bf213149362e080b1049142ee15b85d287f342ec1fc524b8ada0e5a924d0f50c5d491e07a8166a48b0ca412252438856133a920c38308a948fe09182d4a47b033c13a523b8aca075a91cc549036148de1ea84cea46b1b0435b5221807a4882919c03d035d48c60e2826ea45f150c0d84da380ca0e626ced22f1b46014c0288d9c9b4748bc6db804f1b4548be0218045008e3c2a916c543245700dc0d950f3877a43ca914c5ed0a2a1622837c05d20dd489e2ae81bea227444c8e151ffa3fe0cd2912c05f1c19430e21a90c2a33701748cd522382464562910c0e90215487e0159113241148762a985390af1486e1b585010cf9486627c867ca42f01848da469f8d3e1b9a219c05f08654856292862ea42700ec0d951f7807a47da908c5432209483e0ec907922d1483603182e522d1482e01e8549057a06d2237c46f2149482629c91c2a1c3022487052078076037a902c6fb0501480e2a883ad0056480629c846ca3ff168411051fd8a4a1454317454f8a72153c7c591c2a3f7009c2a7846d88da01ca22ec45d08ae133a8fcc2b30215452e2a783f1229545262ab9148a3ef08142a191f5856606d28f9c065218947a62aa802723d147c61e785a4a3df0a1c17b51ed80e647ae88b81bea3d30fc439351e78ac647961dc858ea3b715942c74f7780c63dda8ecc57103b13de61568f78a297452c1c44efd80963bf28e1c02f045243f28dcc463220d46162a481b4a30712cc23b516d806e01fa8a9c345210d428e05883e89f1f016403f4f8d8a8606ca7c5d0c70ec215e27bcc23d035d3dde2b2854322d207640da907903653bee19182488737016c1cd4e5b806e06ba1f7c55303d606fa1f4c3e9096e0fba3bfc55d00a6095c1f8877e9c1b09ac3acc56b215d0936072824d224d10ce135877c885b10cc21641d582de0612062ce5b018a0754100805901ba15940ec824f0eb20efc1d08f6f1df60fcc7bb804d1c1a428c8c183869eef3bec0268f6f07e603140ea820100b203742b281d9049e1d641df83a121623ddc7058f8b010215648c34f7787e601347038f79010246148a94efb83aa1d641de8f6c9c1b3dc42238efa94ab1b240b441d5818a1d641d08f6f14aa0fcc0268f61236203740ea8f8f1c1a156404083890e561ac4061824f222a3e3412c8f5e83ab3dbc52a83f3009a1d641d0855107121cac3588f61018a01640fe80dd03aa3d647bb9115049e428a7bbce0707e602047bb8f83809a463412c91849ef70a1c15f4eaf8ade076252ac0c50eb23abc23f83bb14aa3dec8d886551f053dee3ac8eaf07763d8a757c0c522da46c47578f7d1ef619647c151ad851e448a8b6ceaf1ec5428e77d8e07009246e2848c21f0a61075617291ad03a93d3628e85c89d5f031402c90a295371684043c0870441295652a8f7d077e3dea52ac3bb077a3e12062c0c51cb51dce2b39090818b3d3454d804d0eb20e847b791c70e5e1ba42ae8f5904aa070c1f9872b0d62031408e8a9b009a1d641d08f6f238e1cbc374855d1eb209541f9872b0d62030c0408a550ee6031254dcf4d1ede1d647b6804b07760ef406e8a9b1c163e147ae8eaf0102154c0f491d89537012c8b68f730aa607a454d91d90102381a8b6c65f1ebd423e84791048ee705bc3b981c2a16b157c29f85f50b153e4629f858a9d5f3dec02d8eae9537016c1fa8a9b214a19642b685691f213e2627d85069f03136c2834b6f86ca0cd2500ca01023a2dba7a7c4dd0cd93bde2b490a49d5f0fd485285691f113aae15b84369cbb136421c4e41809642d2701c16b021d37ee26d83e495370fd485285691f191d6672d875900b21dbc7b78dfb0402) (ReplayFast.packedGroup 6 0x155462c8c8901bd291639381e703da311c6228c4b23ee436c97448b998461fe41eb8cfb0a9e4c1c69c80031a560e9c45c918f1a8247a40f381ed19be291466248b999f6153c9838d39184634ac1d38003065e0c7412188b90bea35048f481e719be29169878d1691730c7419782430316000c2a78d390a7e05740af88b901be008c9728c748ff31fe4611492b83f610ca3fcd3070ff220561d38d2a8ff3313467d854f260e34e400184cd065e0c7425d87f9032607b412183e71a56463c8f48d408ff3331c67d854f260e34e400184cd065e0c7426184bb09921fe41218cc9102a077c9698cc321b6459464d847d19aa112c87f8aa8902b47a440a47f9998e33ec2a793071a72133425d83e7223a1fe41028d1a8ff3057c0ae818b02b24b9c515892b0ff2008c01e81ab192203d452252e783ce4c34671511d998e009c67d8047223a1ca4395872f0d4e1c4c35083ed00e6077c0f3840107e247b66a091ed18d144762a78d39223a000a8f6c43319bd447601391ed1a2e4c3c973911d19bd4b9e1f883f3216a133419784c3064a12ec264815f02b609c4973530fa3ee436c646814319450aae1558d46a61715942c551ed808e077c0fd820519b6471c2ae91ed18c9331e001854f260e34e426684bb0446331c34e871307ce463c6a0840107e234aa40ac81519a5331e2a793071a72331c02380450086338c65390db1a35331e67d8229004e153c9838d3900e6079c9858ce3198e4c3668d90db23ee329c0a18c90a6174c34200873d22020e242aa930aa61b0fc4985c2230a9e34e400184cd09760f9c8c78d409933334c69291f719314c1e2a793071a714c2669983b11a5d4c1e86283b925f312ec261850702b2056c0c252f58486173a88bc073222e4522977c15d02b200f48fc52e1988e33bc6718f8318c14b6e13892daa573009c6264cc383da330a90fc1ff0b15480e01580271889383601e92b898eb068c2c54c5f83f6162a2a7c54f0ed34b84611454f989a33ec61187690cbe34cc611854f02be05740c5837b004600f464686db82864be4651454f99f6308c32f8c5f0a9e331436d8c7498bf009c0f9815f02b615440238727243e3dbc8f483f319a6317c8f680d504d632ea2a7c1f30aea133426184bb0992332490f854f008a01040218d5519c631b465384331c1a0b941094d759a56480c6624769804e07cc2ba815f02b634ac69785510e4e47a41f98d4118d24bbc3b44c7583e6487c2a78045008235d467492f518e9482629285d08db707cc1149209243e1b6c02080430df60a0412792f925b63172982cc4518a2480e02392029f0702041fb8f82a60707bc904530182ba056497fc03d02194bf62cc9118a5f7079465f4eab82ba056425d84c9021a3aac08552f982ba056c2318138a5ef06ac12152f183be07c467b91f5197d45be0ae815f22dd4b96197832502be056c2af856504e203528e1c51d0ba1205629f84cd097617d42cc83e70b99000e67d80031a791cfe55380f712710fb6040809e80070c741978249102a1cfc0018c23189a133425d83ed25e200d4646822d259a01e451581ef00f634e401b803525ca157c8e1913ea5cb056449c831d09760cac26482c7087e2a1407d8aa6a387056449c8035006e0c741958209057e4b92001c00318993226023815f02b603541358c471533079c2ae91ec88db011c29a81f3075a154423647699a72337c0f980450aa647b2354c3a10766485c6a74003899a12ec1f58003045a0c741978249259a17fc55640038e7e20540128a990a7607b40018047222616ae1d38d2e800707b429d91c30db61da4116806b004a000c1d080df242e352c1ed85aa800707b429d91c30db61aa4116911300064b3404f4a998e7e08b440a831d065e092426684bb25ee2a6401e81a7040a0fb4966815912722a1407a8c88953308b4035831d065e092426684bb25f20fac7b780df155a161c90b8a99074e331a97cc3db1edd4bde97b822d063a0cbc12484cd09760fb497c81e719bd4be69668a2aa5ef1cfc8fd92f582be056c977c26b01a947ee03580de8e7f12ec26688150986132439f832f064a47ec13892ef03be4bd40f681f3001a003c18e82491a72345c2b2832b0992459466285430a6206c430752f598460cbc19291fb25e7036c13a52efa3f6093c40a92ef189a08b414086f9218e066c978cc23006e3312977d1fb049e205401292ef2596331429d90fd240b481436d52ef865e0c948fd8271102a00f4976c15b191a050c6518d1725d70b9489a52e99882050c62151fb902a47ec6a092cb25d2311497581df03de078462a92e3188d4bae29d8597004a4bac87e52e9a3f635042cb92cb25d2331429d819b25d71b6c3b492cd0b514ba666281df03de078469c92e319bd4b9e06a8c7ca3f747ec6a052e581ea2a12971c56503b147ee40a8037063a0cbc12492e3189a08b461192e519be07642b885651a5634e402383ad0a6a07cc8fd52e584ae079c51352e3806e077c626822d18464b8c66f86e184ae155c02282810dc206fa971c1f71a2d4b861d98d2ea5bf4b3469e52cb99a24b2c62b4cd1845208b466852dda5ba096412a8ceea5bb133426184bb0992318412b8c7ca5b7057c0ad80d4902b205467d52d999be0954634481782ba057c40b52d783be311c0f081e9188a3e3462a48159a7a20541168c4ca5ab))) (q (q (ReplayFast.packedGroup 6 0x1dc0014a2799f6153c02d805900aa0c94197826f0a9e00fc90140038006164240acce9028a3202406c15d02be063403380228aaf09742ab83f520cd04960c486ad0be206fc0de80bf0a1a049434143eb83c60ecc2a992008007000c622832f063a0c942a78249000e00fc06f805900b609bc67d84cd09760fac4068d6518a631c4673822d04aa4b3453c480d901a30fc6238c5125ae0954972480d82b2203463c8ced1aa6020412a83f30d6629ec04d894c901b0f6c1168a2b04fa29e2001c00308db03342a74003988a0cbc18e8003049211b2001c055000511b6622846d1aca314c681822d192511b64068433188a11b2354c3a70d5111b62a78c23000e018440a8c4918ae314464992cb1f1a205c2368c54902b133425d83eb1846153c0038c93102a08b469e4815902a34341ed822f197e3e348f683c514a12036622832f063a313440682490bf2001c02a8f8d184632246688d0d19da289c6bf4c899892311c0f392cb1911334666892cb045e32fa668c31d065e09246494a2799a2095c513516f83d644c2626c15f02b6017c06a4c45a2de4b642a7805d00be0c941958c45074247e2622d2d922de153c02f806100aa308c02e80070172467c626930f188a17f2989cd031ad24c468a48ce6988b153c01f800702ba0c740ac84c3064a12ec195815b030a0c14183850709320bf424b810d239a4ae416380731f1a1a7411187132622311420253119a0635a46208ce6a61f130c986c32521713136261832f064a09c48f68a53217245146265307a60a079c67383f119c54c1668183f119fd451613e8d0319fe335c1f89144989b05640ad8b0112ae275427a833d06b205dc3658b1d0e3216fc6268372a33f130c197832504e20cac2fe853f1dea42e417e919f14b5294e68781e719dd26be5298a37017a26ba977cc77074a31b2974d2db25cf0fd41f98d54a3b3019c8ec52db899a130c25d84c918e231f41f88c6ca5b3153c96c805901bd4b6606f854f00ae45bc192832b00ee47e62fe853f230f3bd417e8304a2df0cbc19285990bea153c01f916f01be015c02c805b00ee09bc8c392d923f24b6c63b8d61106e353c972c3f314754b6e0ad92db18e2317463683a523c54b6e0ad8d2f1cbe2a648f18ca6a3f3130c26491f8a5b312ec26492d10d0e4bbc21f9203a5b2480c67181e91a9d4b6663b81e918c1480e96c8d6107e6480a96cc1e91cbe339a901c159106e32544a680f715f1397e1d28e5ea30f34246318d0319ae33fc1f983a5228945be2a7859922de461a8fcc47d0ace0c1487585f2a30f153c2fa806100be015461191ed078a0564066805d0ed2461c49447698ed234e28f6d1ed19ae07cc67551ed83ce07ac684519f95ea09f466b81bb16c5461e2fa85990a9e005400b832506560c1417e85670be618e429892c70a8e16ec7c58a33013629728b7c05d00be005400b831d064a12ec1958671060e0c14959856705f945861d98d4a9f174c1462a4cc780be037a649cd3d099a12ec1f5831d259a42645574c898a9e00fc6238c4118b131360ef8f8d25a5310612b919f2291289e7c692d3144d28e61168280907314fc2c6481782ba0564014920323f231022a7cd2f0a9e20340c68cfb02ba057c626881703be08040fc883906f64b9241ccd39153234ac6628551260614e47c54817907228e440b8a99874a34aa40bca391072203440b856b03b2093c62685d5037234ac8f68551009a02041f99186947320342a7818d102e15ac0ae815f06f6322401148398006205c85a8d38902f13342a7880d097606341f38a99102e0c7419781f90486000c03c8838945b481498148179a5e153c406832f064a205c01b916f1471205e67d854f101a2a6440b84cd097606341f38003065e0c741218839145a15c4644c07b218128b66228a2d1a7207bc6624c459a560fc46a0483982ba057c01185190a4e17f42e64817844620e401b88169533153c406832f064a08042b28a39a5e6076241cccc7189920366448cfb25b2203241bcc7704aa33aa41ac59922c1203651c8325065e09bc18e8c930486056441b880d0f1a026c87f8834906f34bc67d8a39064a0cbc1378837063a324c121854f02ba057c6228a990742008c41c92d1198e01e45134839899a130c25d84c925ce20e2622ccfb064a0cbc13788371926153c266815d098612ec264815f1532008c62292d125d20ef496d52e9a5a2133426184bb09924b9e86292db99be07846644c4580f601e451b4a39864a0cbc1378837192634bc2a78cfb18a2311c61f8c4503c209541bd815d02be20e48b78023218201f43fa4839899a12ec1f3807b00f228ec51b83fd147120de6498d2f0a9e33ec197815d064a057c41c8c8904de4b6c6238c3f188a07841f98255147620dc972c07900454b6e192832f191209bc18e8c93048634bc67d8cc518d2337c11483f304aa29ea88ec32f064a4b6a41ccc891071331e1148cc490730cbc6978cfb064a20e2649cd2f0a9e33ec197815d064a057c0c5803700462a64644883984de4b6441c8c9187e631a2644c0db0a9d31d61df858e95330dec69548b99926050c655454f8a9e34ba3fcc1e70aba1c9a2a7cc2325721fe467d854f260e34e400188b907fa2916695804707e20fcc6a08c690b3217d42af85ed04d62a6466f48b998464c1c45c8c51074e33ec2a78d39148a) (ReplayFast.packedGroup 6 0x133426184bb09921c9c36d8c7d07e635a236dc3f107ee31c2236c04700e61a642f8854f00be11b436d83f126211b6e02380730d3244042a7805f0db60e2c02e85f119de488c65a46db8aaa157467745ab8702309c96e922688db1fe4393855519dd02d667d8007004a0aac580832f064a11b42d58565016a154436d827503b207fc68d8d2518ca155461646db800e1aa606c854e816b0aac2d58565000e153c69e853f0b3217d405a45ab99be11b4003854f1a7a0aac29f8b010aa216ac2cc85f50abe02d605a8599001a003c34fc31d0976314c2f545ab83720094003911d0b5631b4638877f18f516ae02281b900e61a642f8910122924c4c8e38d548aa316ac695446d800e153c01c800708d902d62e480b50b9511b664681490db634ca155c06b0ed20aac69c43eb831600ec01142ab9a5e0aac236803925da0aac236803b0aa2331466f804507d511b62a8846d06f62c040ae815f101a1a7c35480730d3217c467d8cc519be062c39a802300c231a2354c15d02be00fc0228023031632ea34fc2ab0aa211b41bd880d16021a7c58091430ec6487466f469f80e6011402080d918c11546236837b055601ac69e8025005600a44068cc5191a151c60e8241036e0acc108446d85562c0469e846d004a00a46ba8c8d0a8e09040db82b31a2d11b66978b011a56154439380d919210aae580854f184247ec02f82ab186a11b46238ce319de47a4673446d9602153c8fd805f0556308461a846d2572154c2a7803f160201cc34c85f107de1a7c12b8cff260a1c9a34fc54f007e2c042a980730d3217c40e082cb22020c9402e84c31aaa32d4392838b1b06110c85c864888db153c01f8d0918aa33ac6bd8027222d0aae34f8d3d0b32153c8fd805d00be308458086a908da0aac6a78ceb195e1c945138d7c855730848fd86a90a9e00fc58082ab0dce450c95c807285572c0461091fb0d3e11b469e85990a9e017402f8a270556338c65391471ab50aae2a791fb00ba017c01f82aa8d531aa46b083ad1a951a7e69e85990a9e47ec02e805f184200fc34f875b019a205a3adc54f23f6017c6108015002e01ac5808d3d02b24b1c29885470b760f1461a820f1f1624a4514809b14a11a7e58085670556353c6288ce3194e352c6ad802707661a7c8a342ab9602310c01382ab187633ac65787251af90aae1d680730d3244041558c9d19561d6c65c4c4398aa310c6238c5b075a1c9240bc54f000e31e40138817189531e6580854f007e30848fd805f00ba31e46408c3b19d646546574c818a3e34f42cc854f00ba017c01f8b0109860c941d6855100e61a648a185f122021d8c2f9838b0af219f429b860319e232dc091913098f3353c6288ce3194e352c01383b300e61a642f891471ab6196c3018d5898c70c7425d8c538226130c192867c988b071c2f64c35986a0eb461dc3a71ac130d68b08d4e985b0fdc3934c218a9e01ac609c06101bd2c0669e81df14a630b48f68c35183a153c0338a7983be294c6168c35183a153c58091ed00be018c19784c3064a132460981f31a9e32bc63b8c3b184231e413a8d7b08fa35f412c8a789877353c1f98d609827294c61691ed03be30d460e854f00c6304a61acc351a1207c465f4c3583e607b46664c2d8006308a610ca5303be47b42b58b01241a304c0f981ed195e33342a38c1d0a9e001c0da82b302863252609ca5303be327c68481f1197e151c60e854f000e4bc40a18c82960334840f98cf694a7077c6098c1d0a9e000c6118a53198e3082529ca5303be14fc6098c1d188a45fa529cb010006077c6098c1d1846153c031806500ba42d40388a530a9e00fc61381e71892318c12e8081232233fa613d2e119ad2c060ef800318460c941958b010aca0bf41828c2096032c0497c4c2199b6079c67b4b019826077c60e854f000e3e3429f81b5002e000c611832f09860c941958c2105ee309c85a858f04e242e452983a107724c1c8a28b00984f0cbc192805f03ae42d413a4c21831614fc19584c9056a183c93d858a983b00ec6294c138a7e000c0ef84c3064a132460c8c1d1842436c60990b5186a31e485c8c29187630b48f38c2708fa3202616cc3b0cae30b260ec0031832077c60e8cbf1986436c29f84c3064a42d463c90b919aa32248f386571995322666a8f6f19a6326c26684c30976132423e8cc91903112c1f88bdc983b077c0f68cf7216a307463cc32f064a46a49309164983b0c9426190b52172345460e864f1a21307668a90db0aca14fc90f913f0bea30741dc86571a0d30766878d15193e130c2648cff08fa4c142258bdc98334b4c66b8cbf03c6307260acc19182a30c262bc64105f9306660c8ceb03c6333260cc1eb03e232ea60acc1903ca3052629c547048206ca626c07715f5000e0018d16987f035c2a749cb84ba0fdc8eb89ca8007000c57d80571945000e0018a2b800e00cc2a7481582ba057c29385290045000e001811503be0c941958afb00aa016402d8a2b0a7e30fc40a83bf230d205608a84c3099211d4755881503c2031261fd0b50a7e016c02c805514f601dc77a4afb81ba153a53dc4c3022a132423e8325065e09bc6818c6319fe335c6878d1525ce097453cc44b15f528ae9688d0925f6335a001c1df0a8e06d400181b2944f159c2f640038482153c159868703be12ec264843f144e)) (q (ReplayFast.packedGroup 6 0x14041b5805e99ef33dc5be4d158c821a02688c34919fd343e04981629a1b42040b148158b7e2052684c5af23e1341e0d08246997317a42f38cb89a0716fc9414cd1a0fa044a02fc05f19a231c267fc5bd0ce533de53781bb162933c60c88cba99df19a410d8334859b055436586f1059a1c3a069c15d051241d2068c0d301a108d611a86ef8dde1b12676c06303b113b627684ce99d718a41614ce981fa040c0114ce78c520b12671c4f521d1336e27083e499af41ac0bb405f83ba1d5402f875a99ab1c6436590e717bd334e289918099a348943aa806302f93336091814c99970ca418d832f19693326194831b058103460688022998f2ddc08f89e8998b0a2c3074cc3807a06ca65fc823104e14c2390c6bd0e4123c647888f50a6132ee144802299730d1483a9089051614c265bc4e1189610da131d0e706be098a166c25f059a05c2631c63f18c532d68449091066932be1ac835513d132ae01d8f8c993b0d5c64e4ca780be45a2651c305193f06841074c9d86aa2b9264dc28b0669326628b85130c95325614582c699270cd4844821b0a6132460d68246991341ac1b9413d803204f2641d07103393206304853098fb0f241e0805b2149022e045822098f706ac1234c7985460cd263bc5d518e314041b5868098db041c0b64c658bd214c2631c6390a613186208843698bb0d640bb4c5b8bce47c262cca2913b531561b1833498a7086c2d244b18daa12c2628c12709e605d2626c345034220541634c4b898a0f92623c1a90425311610e88169887085c36342618baa09820c9c193042530fe1a281ad1877085c1224c358bbe178c298477980a61de2287c3a50a1d155e025855683f707ec7bb45ab8a7a16aa200c4011a7130c61a09246985b0d1492a415780964782041c157010529461a18a50984f014c91341b18a9206c2237c56908dd308602b9126982700ec7bc4b9d83d2474a57dc37b225d1cd62a3873495d313ac9534a99840e48b23b7c0670edd29ee1b485e90392424a528c4d72591291626b9081259128ee1f283e9098a024c21f80f102c528de27c83650cf928a62f290ee935f438c0ba492986460c5c122483789e6047c0ba481786c248c2258c3cd09a612c240ac32906320684122480d84e209d404292508ff30d1492282c08eff171c339476986d2179433d475b86d6435a39ac03b048206da16cc54525f90b5e16c830d05ad0fbe02283ee8e4f362c0f08d888e4b395c73281e31b191b6e2488b9c8d3f3a8c32d8e9e87d705740af83ea8d3716642b485ea8b570a6c0ce450f80a6452a236d10f037d02d602e80d48083010461180b500aa30fa05ac46d15f6016c05a84c99a5634cc1d18d2e88db02d45808afb065e130c19284c902b6016c03b805900ae01d41378475146e478c64f8c9d04aa317205ac46d016a016c57d40b588da02d457d4401953234ba05ac0b508022c04197832502b6016402a826f0b56352c6368a990a1d16ae02a8c691602100405a832500b20cbc02a826f02b6143c1d28d2e8a1f01d44d740b5816a353c0208c311a122c0419783251ac22bec02c80550a1e4bbc137883707e601d451d4401989a1002287c05900aa33ac7208c7688030f1405ac041016a0efc61140b5816a100423680750b211426103824288db01046114401808211b205ac041160234f419784c3064a17d485c80b50aca15842be82710802153c611805500ae290c96e8a7b193d10060208400816b010405a846d8a9e100606e8c22816b34f429f8041184601d42c74041808202d42a842ab87ee352a05ac06b016a304c2a740b581b234f41bd80b5101a0aac197832504de143c02083a1055647cc1bd80b5101a33ec96e8325065e09bc02083a109860cac66f93091a8244bc34082fd080231a46518d4707ea0b4456f4401995635bc1688ae8808301042368d2a8083142406c837b016a2034200804500823182200c32506f602d4406832f04de33ec2d588150a120aac69e85631602457c20045ab8a120aac69e837b016a203467d8b01065e0c9401f806104de1004287c56322d510066a08d2f02b2057c2878223016e0f5c66f91490dca1c4c20083f518d1143e6208cde8a1301ac2a78c13160233ec236854f21fe00fc00a80171a7a0aac29f806b18a2009c03986990be2037c02f8ce3229235542cc85f50abe143a236c46d257211b401585091989143e2f5850f0b91142669e82ab19f62c042d58d2f19be390406c8c6888db1424236804707022c0406c80730d32440434d92db25d246346b4469b96021c9c2aa8d408b5707ec60e450988da34f4155853f0b3217d428485c90162172a284c2ab0abe34f42fa859908da33ec05a815902be14242f6824f0d3602dc1eb8047160201cc34e87131a7a14fc2cc855f0b560e046978a4508011a6e0238b0100e61a7437d8cfb04460a022d5c017223d14262af85f50b3214ac296869e88db34f4155854f002e005423685990bea157c34f85088a1f166463145098a9e34f4155846d0a12017c29f855f0b3217d40238b0100e61a642f8832f063a172c12185ed049e489c85a820519b514262af85990bea0cbc19290fb216a157c2fa8599188a153a236c047160201cc34c85f10d36153c1ba8cfb0556133426184bb099211b42d580630db61424287855518b231f465a911301021a140718c988db7) (ReplayFast.packedGroup 6 0x3fee0ae92d29f8f118c9ad4e79a6d202da736cfc71cda3a8412b8e789f8f3f1c7fd8f9aa6d300640865367868605a29b2c31705ed4d8e0088007016d46fe0c691bea6c3370c0f18f98a6bf3e840f38dc8a6bb0d6441b535b80ca0e729acd34b1bb54d5e1a48674a6ab0c8418b82c081d303a4086535383c207b46dc534d83164d329a8c4eb0ce94cee850821098db0d1c6364b8d88262e32995c28b267531560ad8c549aff35fc995534f867a05a29a5d34b20894d360c78244a6970eb481653498a8e174271dc22b045238ea23dc54508f617429a3c5410a860b02751c3451d454d161a1827f14894d0e1a492b30ce935fe6bf934303d236ca9a1cd7f1ba1354e1448d52a413145c9044d53865a0a2c6a9533d85664cf299bc18b266d4d060558022971b0a245c6533f8a8e48aa8e1c51323852906520827b14654cf615a843ea677187c89152438c3e0b1a218c43124854ce616282c3068a06ca649c34519254cde0c6820aa66b1b04528533384fa369a998c321062e0b1a997c33d0676251263cc2ad18f12dbe332828716dd4cb6996932f03ca07c46d9532f9b5207ac7a5532d9ece3e9c0f18dd0a6573e4c6de81eb1fa14ca628f841aa23b1b2c8744cbba11232ec19a4fc784b209547e34ffb84ba3fea78dc51f0a2618a24dbce1b045e3d724d5c9b7135a09ec4d549b784fa09fc4db4ceb8586180c88e8cea9b8b3c6c6e281431d7d0d7e13d8fce827b004409e425b86be055412d53278a561464317515f86d6457a992c359143d4a9e0a980fb254e48b2991c35f106d03ae0ad80eb02f918c6944863107d14c8627190e50ce14c7e244921f823e44bc41b470f8c2e487a12dc6cb0e0e1c3c0b8825b05a54b4619a82db04dd478608f8d9e998f47846634607a5a2181a692c35d1a494c762a4862a81d703ac19a51ff80320a348ff531989ca10e289ec3a122790bb6174830281d70bb4075508386aa420a149c1b50026145c1494c81a0fa32042675239a4724a24336515f82b61994844915e81d703ac98c531b9686120c5a553198c160a4a98bc28524470d74911531582da482c12152cd81ea4b32989c285243d4c4619c829ea613089c14e5307882a133a0e4c1c90d79094612882d2a21315b48844d258d9e1c2c6925305842a0cfc3444d25850a349297dc5130a8e444a8a6c51f22994be625590e8a5e31bfc14f42338dda1a2414c82328c0f181c63252ef869a0cd26b0c5831ac14bb6121859925cf151c2e4521f8682487c91652e5811a0f5274fc36b0cca056c84490990b6a3a7a970c4e1087d4b760498242a5b315d4035820e999b122466647038682054c37e87030e1e1a4c2538c30a5af42546184419883203ba969c66705220cd2968c52b00420a4a966c0f913211dfe1a6877ea597062c0c6820ca43f03ec90f52c98b7a19b2730c3751cc14b161aa8b7e9a2b161c2ff46bd841a1af4108461586ca3452309c6130c2a144295cc617053d419e2b18530852f0d8c8334231852e08c2730c0531cc2309a88fd11f0d854a9e35f86c30e1e1c0436946bd806e4a8a18ac6bd0e0508961128314a4f70d641b95269848649162a39244a4c30a3419a5255807649462a181b4a48f07c47e85245806e06d291fc58b0a8210f291ac543048d420e9189082994f15946535231a58a0dca916c34109aa03ec0b34c5186ba3142913c12316154896009810aa447049c27982d524d205d290fd095053d4876124824500764612901c635180131962f38c64a403161c109412f825e1d6a8fdc007021947e6161803d058147b61a4862509c619d25cac491091e2e52390c721029d47a61c783c6a3cf0d541b951e38a86150416251e18246047450951d78a4a147432551d38ade192a8e3c06304e546a62b78210a33f063c0c68270a32b3f4c7ab822f1c25464615f911d036546360e48272a2b719a48ad45cb8a3a172a8c3c12f0252008a64dc6671935460601c803b058945ae13a826f0ad645a25f5c48f17d54586275815925063a7c2cc90eea2bf139c33985b31d3d452e31a923ea28b105c267426183720982897c6cf223f1ae40a648a3913e228c011511d857e15241614c55850e31526bec4f3090635f288bd0eb17f9444e106821300b242ba887ce7d045e395a87fc035021943ee2ce85cca1c7161c10850d780ba04da849c4ff02f934ce1438d32a123135407b848f0851419e27f813302f91bbe37782309a1317746844f9d898e12e421c4f778a0241f26adc55f1ab53d7e31a840b135f13cc4d74f49a46a05426e3c4d51eed369e6d38f5f1f3a371a6d3cda703d607c47a44f8b8af617e27bcc4d5067a3dde07b81669d57015402c826e9d470ca415482449d3f198c90d90ef0a02159c6684db1868a0af4120816c9adf0d141518d6e9b4f369c0f28db09b1b03dc83d4d8b8a42149c2f54d4b868a06ac6a54d89801e00840864d83868a188c2e2866e9aff07cc0f38fa69aeb35d43674d7d881626ba6bdc4fd252d35d635c814e9adf08e419a4d6580ae04da6b0c57d0a61356e2b086809ab30ca41214d558b1644142b0867a9aa7106c26742a7854e0cd26a7c7070d7d352e01982429a8f01647574d4180b245a23acc0590eb134e607882c699730da465c4c3f8b7630fa699c13305ed349608e82d498db13946364d21822a0bf2687c0f11a1d346e10d824480bf)))) (q (q (q (ReplayFast.packedGroup 6 0x3f22287c37b07620eac815450b89f23e02263c0dd1c723dbc1148fee89830b7c8d7446d8a2614742e643ef82ae142c2d443ed81f203d44964333948e03dc493432da59a29220fbd1611b7d066e114802f07b6066c87b83ec83d707bc7e641c1a1324a0c26e818481af05840c24055866601540e0918b00ce15c40fb80d700d60c9c19681eb216642941e4846308c2125465882f70286325c01e82b31c0631ca0f5cd19066601540e0918b05ce200a02ac3ef066607dc06b80551a7614d467e8ce1008a07ac3ab824f272a350a1f7cd3f03160ccc2a381f70a1e1db469d40d78a1e035c0fb8d2c81af035c199c50f1a59035e06b8d3b184a0fbc1bd84c70cce062c29b83330cba19646c08d850b2e1cb42b6927c86670dec33484cb0666130425c818b1ae635dc2a38651221235e21f7c05b006e07042ed40d781ae11b469d805b006e07046a185db0316199c334837b0ad214c42a483ee8bb70eec03f446d81ae0dec3348667031630cc61b85690a62152461c86510cba30f43af8c2e81af30942ed85d50b4e131c02a81c11a7633f42fc85350baa0cc4193846d01ae09d463591d927123382236c5a706620c7c1248c4f07b608b455641eb83d60114236477183ce01148f593728edb1dc49cd45db8a1e35340fb8d63191e176a396c6690cc64d222edcd6d0ca219746b8875f1abd165e334866325cd143e26380550cd2199c3318665031634c44e58d3b0a86143c69f85c90bea350c1f888bd0a6215ec5c9450f9a62143c6a183f10a1e350c2aa8c67139634ec2a18d31098e01543348667031622542cb83db0eda313c3968389008e176a287cc670b4e272c69d8543038219a41988667063e062c2af8531001e06cc12481c1086633842878cfd03ce176e06b8c248b2f272c69d8543031633f45c2854d0abe15946a18ce10b2e176a5c2c6690cce198c45e8530912b2ec45c288950af614c2633cd3100aa31ac1f98ca518ce1caa652c04d0cce19941c483870a9a156422186451a91319e1f991d09397143c67e81c103e607a468c8c2519c201648b288028a1f34c4263838100aa070433486630316143c69f8c1d0a8e17246278cfd1396319c1e28ca91a863e0c6524ca98cce199440592fd19c23904652c0db18d5272e3328a5a8a1f01540e0866314b2329402a8381078a143c28989cb1a9232a489c8ce0995346c468c49cb994a272a287cca51a76143c401c7711a91143e6528d3b0a6a34c433486670316200c298856f0ace33842878d42900732942d381c10bfe200a652c18b038201542a18c670cca29d2647d39f1a3d31be33386630c51319e33486670cc6199452d857b100e14c229bc5490a6d272e3b88d3a8dd300f48fa45378382199c331920b1f3a18a202ac0550a6e30941d38d308a6f14dc69644c78382132c25c83e7183a0f9202ac1c100aa00dc9288537272e34ea02ac6e900aa14dc02b8059002e0e840e086690662199c193832d031609bc9cb84c71a9a31bc6728ca91a02354412a85431dea14c417e8d5d0abe0b449c98d56898f1ba429b9397191e015c02c8055002e0e840e086690cce130425c84c7031634ec2a1853118ce4cf44e54c678a263bd487c49cb8a264e5c193833104de13040be83a1065a131c1798d3b194a3bd42af847d18ce33744e58d268dd30e843744cf383123982647cd2d1a620e8c69b4c7383820cc418f81af036a151c1244537874214dc61281c10ec514de0fb8d3b076a199c3328d370ee214dc6a447718ca234649cf8d448dd307048b645118312180416885110dd2070a3b1c05b22d907de0c5854320cd07060e081f71a31070668c939d03824e7c32d8cf28ebf199c332853683834e3c68c81c1273a4e7c32d8c388a6f15b4230864487df351432e8d36838334649cf81c10be21d7c9ce81df0a6e4e841d98d30838301149ce81df03820e841d983ad1a0a2e748a48d6b1a9a485c63941c19a32199c331931d273a4e8c02281df1a324e74689876322861d7c8809149173a154c0e082cb07de093c6a18c6b271a451c652805d272a34b43b88443219a01cc0148c8ea71b350c3348665271a35229d1c53703be4e862a98578a73f199c331931c9a27199c331865b1a264c7615a931ca73b34641028d3aa273199c33286450c8e110c16591390ee1419e334866706f6419a9cdc66909960ccc26084b91a9234b41bd9108a733158c1084da388c6368a9cbcd2d074a34c29cac6690cca4e429c9c3f515bd4e462b485f2a71f080c68c538d8ace17ca29bc5371a8943f611590fca71700441ea5389809607a412a846c9c1708ac70553878abe15ac107538580a2112c1c6515789c2455c21f446d8aa611b29c1c35906720a141b9825b0e314e0607b911f1b8d4dfe2e085fa9973199465c537d823a44bc874537b868a41d467785eca6f310f42079377086e12cc929537780ae46729bac0af07d14dce02281e700e51dc62ae8770a6e313648ea8436a6df03741f441d980b207628fdc01323f54db626d914f0a0d41b626c849320d94dae618915d106d4da62b18396a3e316cc8f843f9817a0fe29adc34102cd45867ef83ad1fb1397e1a7916098b7013472f45ab843e316a018c0310b5511be032846ea5a70cbc02085a7063a09228cfc02b1edd20368cf880c824b0124092424d80ba0932522c34314893ef60f781e11f79) (ReplayFast.packedGroup 6 0x1547b7822b1a090dfe198885c86f70e941d98dd68557003c1bd92e925b60aac6b440218ba217ea00ecf6f26a64d82007c0af0306100400780af0ca2235c26d85a7008214dc485400f8042242c05787b70a0614142008017001e0074331926720fa02dc2a7402180421f9c4258401015e499c44285e50f6e148428c80170a560dfc6c48629093a43ac8578551060a0c0c62681a10bea037410745518f6e345c2cb437f9096100405785e506f6005c00e84d906fe14dc06a80dd184631a4695855107e621f2010c7e71096100405792670bca1edc0108017001e00742ed91bf100e141406e85371846337c0f38cfa91473d2c7ab81e71b5122267c981e51fa11f9e057800f003a02dc3f34885801e007442580b7080202bc27c87b70a0a060406e8537064a0c741978041185219f42d385ff048a34748fb917b1171212e05787e790961eda3d8cc8926b910060578d8b187a1ec44428d8b108e1f9c44488a30a4214641bd84d90b12100429b48a3987a23446c480f7191a165a3f3c7e7187a008400b8499092e3624468813911ca03dc08f8c7f0b2d22166c58885108d212e27c8665002e153c42548858a0a0dfa42ec0550489212e282907c908f1edc0574827867a4e02405c3ad1bb11ffe6e380f71e911ef61b487bc86ff056c1bf41eb83d640623d5c0f926f913a607a814c86ff19947bb41f78b7a4a0a057c4e9015e1eac0078021003a005c47a88fb11ae228c1bf8527104e02dc04d81f709c61c5c3f0c10b087d07de0fb8021001e04346f94527869a16fc33744e9815e1eac27481f7067a003c010801d002e23d447d88d71146135c0b386c10e361b0c3a3861106e61f84293884709c609f446587ff0bb6221424684288a4f02bc3d584e903ee0cf40078021003a005c47a88fb11ae228c26b81670d821c6c29385210a3214ac1b987e1108e09ec65f87f1869a493a3f0c901015e1eac27481f7067a003c010801d002e23d447d88d71146135c0b386bf0d964a7451484fd0fc220dc46f44e989d223d2057c84b11f613ac1a7816d01b202bc57488f50fe207dc1bd9327101622dc42e83070bb6329424f485d9d923b1c1f98e42909702bc42e88fb11ea4a0c2df800f0a3206dc4138ae90042044421a88bd110a176c3ff83070a5f065413f8f56815f23ec38b88cb091e003c010801d002e02bc45187f10a5e240472f84fd0fc2237c24d8139023e32b442548d789ce323a456d22d08474964211488da6ba047c89744e986ae0d64423890114521f821bec27b042a098e05e8262815f0df427480af07cd212e27e88b70962237a3dec5e504e9143e2df8c3a83ef1ef461c88ad0aea03c41bd81f7119603e442e834702da03741e288850942143a0fbc8fb01e222b42ba851906f6003c1a7884b02da02b406e8827036e0f14442888d03ee0c1c181827b041e071442348ad8f7a22b407888d7119603e442e834701ba313a258c4f502aa102c258935c91af22b4078837f09ca10fc28c852b01ba325c0b6834f0c5522b645687bd8f5603d43de885c915b337445687ff0a4e148428c852b19c2235c2504a4789d202bc0b648d7915a1ffc67280f111ae127c0788a4706fe139421f85190a5632a43154ce58a4e148428c852b19c3176c4784cdd86f63372456c37b115a337645e83c31109235e1bf9318915b0dec45688d700e20f144424cb1869e05b246bcddd115b077c29085190042005c2c788ad11ae217407a80f90f56232c24a88df02fe0c1c3f0813923c1235e07887bd0f56240447d884b0fe213f424d48ad915a235c65887bd0f5532c628c852b192e126c3148ca98fe2329627e8900992f189447d48d7828614640ef85210b1e008400b800f0a5621740da862f01ea12543d5817f060e04e477c81ed1e2522b6078837f115a217407a80f90f56232c272843e915b077c0788519001e22b414388d7058e06cc3de87ab015a313e0b68c3989d623ea3dec0f10f7a291e42588fa91af0d2447d48ad83be0c1429081df002e45a429a488d9b920eb47fe484b86fe1894271843e905b0a1431a922290170dfc27184388fe3198c0ac84eb20f91ef607b88ca8f6f060c4468c4f0f7a13e428384d9186e30e42c387b7067a4a7440388d70fe2212c6e3827d21011fc61a983572172179442547bd989e223461c8587121613749338a47191e1ef4405882d0fe222b413f83591489323e1be929e98e7081c0da4c6789ae4daa627cc390a4214641bd8c4f0b11291e26e866306fa0dfc5234c4f878601f42c54c3d82b2137c29b4c3986f60f04446489389ee11ca446c8bd112622f427c850709ba223261bc4dd2115291e0ad8a46985f07bc0f08fc293973fb47ad822f1c2d249e29d90fc917b22f42878927001e005c8cc850e924f272c104892693970dec4e5902f075e40aa4e5c3a9074640ea493c37b1ffe0e8c7fe48bd8a1e22f44e58927041240025d8c4dd170b13dc2834a4789f6133a4e5c37b205922f61bd902d117a249a496c2291c7d249e81c83a5208922f61d085210a32163a44ac5592709200e9a583ab076a40ba3b6c4fd099d1d5e1d48ddc8a1f143c3ab475fa2a20e323abcddb06f640e41d3902c8ca3136c95b450f8a1e0dec328472d81ba38aa328cdd7074637622fcc287068a49e22edc37b25a916a636187470841165e28285378cca13e483e4535a6be)) (q (ReplayFast.packedGroup 6 0x207e08e8cfc8f2306140bd800d003e0c0c085879105a21eb440f848f10622144461481f82f60b443d6880f003e00340858303103e2144875882a90a300340c5801b21d624146c089071d863acc26e866d045216f405b8df8903f0b4400f800d021606340c588570f46230c3ff861700d63bac107849d0b0e23823d6c48911191e46407801f001a042c0c28359002a062c83681390c8e21443c887a326ba047c24486cb10aa1ee43d687190a064a741b9827b0f19191e6a48647111a207a428d06d09b2214407a888f08fe475421d485190ae4d74366886110be1b049648a5110a1223e83684d906b206340c5888d111e0544035820f19621b0438d837304f623ac4708d45107d32c683684d90a46146c52881631136239c0498d1f25921622447c6b70d82294444d88e725922382435c25d04b23e62433c18d031e0d9c6bb480f86720cec40748559d523d0c14d8efe9063123c40d4819878608241e048138912239a323c489103d0d7e332836b21110b466af8d6910a905ee0bd82d1266e4b2c0ef85230a36063403e80dd01b616241af827b106209cc2f2888e86bf06340c58f931f9a384c8ca8e71010217d42ab8fd485a34cdc03e881282f74cdc035817b09220d7c32382d10f81191e323811d023e204440f86411055191e1ac864686bf0b443e0835906be191e0a786b50d9605d427a881886bf063408a811d05f22042168c181104505ee99b80db00d606340c7819105a2045419d835f030205ec137864705ea12440a786b90e3a1c843ebc27b10851c8664e83728c8f0e84421827b0e42119424f435f822a4cdc00a80db00d606340c7801f032204e409b88170c8e0bd4232864106be2132390c4911f9d0d7e248835e8c8f0d94323827b1099191e1a9833b09221c841b942d1a66e036c06e92cb0c8e063417c85230a360e842c4818b1b121f5c433886b05a2047413d87c50bca09ca435c18b1b12063417c85230a36162400a87cd023e21ac27e8cb121824af2658c18b1a8a19e441785f504f64652433c86710ed22a62758cb090df06340c7827304de17d418b81c090cf04743f647d7831a0be40c7818110de0b4413d884306ce09ba323d3370742036c06e85232596146c2c4806b031a063c0c88647102e0bcc6a68641062e0d4c47e884d120e060c13d8cff0f72291445446478a4614b432586470eb60cec27e818b09224a746c281831b121f5c08e88730f2a30dc3ff849310cd1f5e3c187e90ffe30dc24987d69b133c4c77c82291bfd361643787dd1086047413d8f1285a33f5c78982d11f253606431861711b135f62f985fa9af3218430b88d29aef033c1374d739ea207a47c24d719ed23f4c1148e249adb007c006810b1ada06546a48ec49adb062c7b04d6b9146078e6de81e31f2535a607a879e9ac714a4291867d1ac619e26b3c3590fd9358e1b485ec9ac313645c24d5f81ee03e43c84d5d9b2a3b541d38ed69aaf13747c085bd24dd35460ac8663069e42226a6c523031a14b40c882f305f20d943224d49901e03d43c4480990121ff46a2c4f92539350e27a8be29a830c5c17945a58b5a350485c84b3097e426418d85a49a830c5c1919099096e169269bcc3d21b134c631e8cfa9a5b07148684d2b9e523b240a18dcc986b09d461a826e8eaf1d5c6eb4d2789023d7a68fc4d90e0a126426284389a3b1b343608f7899c3338435f4d19843e47c268bc18316f5344e2a0909e9a0b18f431b85308d53085c3544d01842e42a4354c26f210e1aa41214cfd891e4e0267dc4fd0cf133c61ac8ce9a25e05d2211c42302cd33961a4867099c31b2c8734cdf89f2137433e8cad21710fe61fc90e6915b135407d88ac99bb047c6be423f847208fc19a4cd98ac2182c2984ccb89f217ba65dc1e7229132e6116809e996b4cfc1f44cad8ace42642cc8112995301841cc42bb8b3215a4298423d807608f415d92a2994b192c5b78644992f166c04483d4801f003c8374c93801e324a647c00f268532360078cf09913003c65d4c7f801e4c82639c00f19d131a6007918698cb003c63240d1801e0342631c00f1971313e0078cb4989b003c6654c3d801e318a61cc00f24fd2036007880c87d7003c1f54c35801e4bf216cc00f05b1308e007927c9837003c61a4aad801e4afa516c00f2569242e00792c69203003c95948fb801e42aa47ac00f24e92396007925e849b003c12648df801e448246bc00f2231234600790e48227003c0894531801e14c2011c00f0045232e860851d07a923064608ea107e64182460c3f107ea3a6a45ec03718e5039607291a69173003c99b8d60916f15941008d40911301540f781f3182d2216982871a880310046b34027804e1dc243ec2290dc112e602a833109960c7c25c866307ce4bd242ec1e103da306a425c05519b233040f18c1e908f144c322480781ee05923dbc32906360afa1f6c1ef045228b2053c00f014a4d02050c00f014e0282199c3ed06651cce13f8aac8d53003c2a392fc8a6f003c1f5854e8557002c89940afa08e38ac1ed9038802f1d1c399400f802e02bc3db85050a06003a00bc847015e005c28285031216198c83e86a905562302007c00f261a14da3f3c3672479194627c86788bb70d9485c4597815a090a2a8c3431b8d14ae7b48dd303da3f4a290d1c9111207bc0f08fa68a3308bc1148ff28803) (ReplayFast.packedGroup 6 0x77c291851b18e9078e0bd81e302821e7c0c6818b02f630640ef818f060e0c141a48b6f105600340a0866302f6077c1838349031e00540c6818b1832006c6448353060a2dbc38b827f11fa060c3f187b88fdb0cec0bd827f0fda1ec4475479191fa05a43c847278e4e079c0f68e548eef13dc852417b8eee05ec0a0834d0f3e24140c5818f04864d342d3818d01ba083c020882309f231e444f8d628283050447b47f58b0e4b3a3f9c42d09391e0e6b388670f051dde3bb81810ff91efe07a8eb88f0f43ac18247778f7e0d644028c850f0e0cf43fe880110121e7c3fa87f304f60dcc52287190fee1b2c67f87d126ba0d243bb87fa990b060c3fe48f1869218ba0a0c1830281227e291851b0a5a30dc32584970b11208e29485230a3614b447847a78f4e208c522889e846b026c11a8a5098f319941b29088919b13644664c57868a2dba451c40f092611da3d9c3670f91078e0c6818b11461ecc0f14c3b834a30ea626d265252a19e260bc5fd0b3217fa51dc1ab191925b607180490d05001602480810009241e14692929207249c115920491cf12fc25e90ed1a1e429a470c4e311a523661a7935091a7150429f866c919b126428348c3856a461245ec0371f1d0b6e17282db01dd22c60ae88f525a507ae0f58f6e914b0d8410b826f03a2198c1a688a511ea057493048a5869a198c1b0821725a6434c680489b9d96050c6e7489786c20ca41478c348a33146470c423f80aa08fa3c4c35d0f11201e26a880683f701540fd4045808a32ea0c8c19119b1039601c80e490ef1504894433186460cc2439cd1712d921be1f18c9686ff150c45e431f863e0dfa430c0551979215e02a8c1690ab0154667484d80aa3302424c343254d08ce19f8232859b0d6c166483f8cc6334241dc4e1147520c61b092d0905f05748ff46078322181a414c34b26290cae1958d5290370ce484148138a7e4bea408c0551add203e02a8c788fd30d3474f4331866231323eec4fd21be346468247d789fa341433e47cd851e183a3cfc34d0f3d1f2633192ee8f830da419a45978696165a3d9c18d03161e8e45181e103da36ca3cfc5bf269905a60c6818f02d1143e1a6850e8f2b0adc181478386ae2132315c36105f90b4619e84d702cd05a61b488c2828305a40a082d10f06146c006801f0a5a062c0868ce685a305040b4851b001a007c296862b021641b46bc82d08f070a6448342b1a522141a0a0c169120e43ac1818169120e43ac006801f0f06214408682b102820c123c1c51b0a5a214431442d185a23b4a158c1910316465a0b4c16910c2239c3d9881301ea223415845cd881622b20b4c8e7120e1ecc2e6834506be1fa43c181690f1b1afc365935c82d3229426b833d031e062c96e81688f0717341a2818f031602c412146db85fe34b22e6c90710521b6c47387b3067a240c6a2884906ae173236dc27b1206351442445cd86e61c64365935d056306043f4429989b2124c845417b8282060c14c817b0a3614b4158862b060635441b288fc856305040c188f7031a062c0bd82990562050415b84eb02da037410780d90c4a05fc17f8a47030614a428d92830b9a161c43784a1003e005409b8b950fad191e13d837282830a640bd851b002a007c29681410c560bfc323816f030a04dc28d852d0c52215431546478fd2060447b435f82b60d7a0a0c17b001a007c36d814105fe061408586470f821e0c3e480f50fda21cc75d464782f6050417f880f0fba1b6c14c86110c8e0d6400f8015027206143c6836506c2213413d83730e321b2c9ae90e711611e36291818d0a5a06440c582fd0c66191427c90b90f1a09ec3ca935d023e122436786b90d1e053c96c86608f2b23842f2883e8f1b0d6400a818b00360dcc38c871b0d961b049ae87a310ae238452280f50bca226c0b1883f01aa22c42de80bd221d05063ee86db053205ec3e68303056218940a087830f2a1e7c3d18789823a349a0a0c01f002a05040c287cd03821e243e0878d0fd91f7636d829902f6005400f81850eee0bfc15886250f9a04dc0e087890f821fb43c1878d90e61f8a3c4c6630b4e010484487dd0f121e543dc811d06d21e3413d8f148fbb0cf43ee883b105e0da443b881f11b11f76408881b10621f7241dc27b0fc520be417881f10751f8e19e8a4506e61c6c3608f79119a33fc44b47dd823a4e023bbc51b0a5a214431746db90ce06040ad829902f614a4291818d001a007c0c5877706be0dac28082b10cfa0c0c08590b905d21f740be80db041e17b42c3849f0db61f5e6e287918fae208a3bbc18111f90a663c8817f0fc6203c006801f03160604433882310b21e9c085884301ea054c1ab827b042a3ab46428ec306e60a643bb47e38f2205fc0bd82ff0302219c41187a710860cec13d87210e361b047bc88c70e2e23da3eec363031a06440998c568fa3139c96447cd86b20d543e647c584f629123c8c7910f821f743f487ed0fc6060c26e8873259235143c187d10f8a0d5c52248c38bca09c2439c27b10e5223e27b84930a0d21ce3e28d450fc5217e2fa820e90a3124c6b047918f22060c57488f68f2305ec00a801f030a1e4417f813710a2215626c85230a5a1c5c4148873120e240c08e84f91a8a141c424849304f6192c47386351e452146006801f0322062c08682c7066e0d243d9887311a6))) (q (q (ReplayFast.packedGroup 6 0x32c06380228ce70a643d482990daa05fc3ef448782fe1ea2212c1bb05ad0f7e07c83de8843184493643df8c2e10921eecd5b0b110a6621083dd053221e426d888707be11fc2438493110210a447d448786f221fc44585bd0ce619b494183490c221e64456884e87bf0a6421083dd10f2142c448429983020a641ee83790fa60f7c3f787eb0a1633fc3e8847f06360d3c1a4867f0c2234243c287cb0bc205a445687d887bf1f9414cc29903061e7424886d50e9a22cc42888ae85330f7c27a829909221d0c24388510f421c4467f834f06921e4c07c937d0f2e43ac3c7448783061e9214cc49107be1d3414c88e307be1d3414c8851119d0a6619e84f506ea0ddc2438d4508521b2414c883d21ce02f4368869107f623542ea867f19fd1b2627a835902de0dd41bb884121ce02f436886cb0d221c641fd83730baa09ec9bf8730890f236c36a8486891713dc45143df87ba0f7c245874d0d910f7e1ee83df1132136484588aa8d93060c3cd43df88fe0f7444c849307bd121e42888ec87bf1b5444e43dd83061e2c1ef8421110e233c24683dc87bf06040c186c909f24a7424383df186e2144453842110fe1f3c43d88330f3233847bc448788421e2c0c087b5090e21fc24188808f6b0f7c3648c371039121e246848711891ebe1cb924b10d11e2e36484f907be4692364c6c90f1621443f7842911d91e2e36484d907be3e223a1c1830f5d1c460c187b48d93060446d87ef0d921eec3a68421091a2242364c8db0842224424688db09a60f7c484815506f20ddc5748611083e34d43a186c90e210f7e3c583df11da11fc36a886c8f4b1b543d243df920a2404474926709f24a743c5847f084212740c087310f860f7c47e87ce8f870d5c1ac87c68e63208436a87c287bf1c5c26b837701362944362873107be0ff4459885326d61f52485c3570f8924160c1878b08fe1e9436a81810f0923a63c5847f11d21b540c087ea920311fc3c588e391c6060436a87e490d31784328481d91d21b543f547dba18211f23c5c49308fe1e2c0c183dc8f17124c23f881d10d21e2c3c7c1830f751e2e27b90eb253a060c3cb878f06aa1f6c93381810f161e1419d827b06e61c6436590e70f3921a623f874c903b13dc46d87a121d64a74434883d06aa235493387c510391e860c187a087bb1ebc3a688ce802f0f7400b841e91fb11fc210874d0daa21fc249888091f706043e748f7867a420461848bf864a0c743f648a791aa12343ed487586d21fb23edc7db0f6910860c084208fb71d3446a442190ea13e42108183119a1e143ec88a70fb622ee240874c914f108424b8c370fd521d6210886d83021fba432c4dd0a0d1d4e30b88ac8e9b0de42d4c4d501ee16a47bc47458e620f82210c745084230dc1ac874509ba10843a68837170a23b23a6c1830f760cf43a284dd08421b343608f7911b6141c38b88e710ca22ac07a82d08e8b10843a288e909ee141c42884db09be235445387b501ee0b4435f86cb117613d4874887521d624223a2c90909f21084283818309b24d743da8d1d11a910a6279935d09121b3c3a784288d9313d445f41278c6a0d7409389ae8843126424b847f0d921d1421086d589e610a43a986d526b9108646288e90842134c26a889d0f4a0d3c67f88e28d93126424b847f0d9a1d3436484a30852231426a88e90f4a0d3c874886d11ea23b2364c499092e1b2427a84f311651b263a686cd08fe10a446288e908421d2436488ed1ef243a43d2886d069e23d61b287ec884311fc1bc841f0842184407b8ae90f4910a61bc8375023e113a212c425094a10a2475cc2f1ae5239611b880e81a303440be48d1850e49c416382ff2425231e6188d4f20e522f62d98140916301843ae48a589ba19d228cce3b0a31227e29f858e88931124433c4451e4d218e10e809090b300f49284843830227d241fc0cf04e520ae7938f31088a3caa411c82301ea03e44b8482392b203dc59241bd84aa012c0de41f983f222f2404c5450b360502402c1ef0339000e00188a49003000c45847d780061f5a3eec0030fb91ff60018d368577000c15d47fb800634123fbc00319591fb60018cde8143000c05040a78006029a007c003001d1f8e00190668f73000c64747a7800632023cfc00318fd1e460018c728f07000c634453180063192068c00301a114b60018c3c8a53000c61c4523800620fa28dc00318450d7e0018c1a8603000c55642ef800628b2126c0031215078e0018900831f000c47d418d800623d20c5c00311c905ee001824c82d3000c46841138006044a0a0c0030a61008e0018022803f08fc0d9401b85de19c200ac0dd0485003666d84c5214d000e006814102f6077c291851b031a063c0c5858b0a420c1c182890510460d245b784dd2132000c60c400d801a050400a8349069e1e7c0bd81df060e35b442c8c3710c500560068141002a1e0c1ab8c3702d2210a00ac17b03be050467f800d0f3e14a4291851b002a007c296801b186e05a41af8791197e1e9c0ac81e318f20c0409b8d8483c70504006817b03be30dc3cf8791031e1c5c463848f1f9e2dbc182401b801a05043cf88fd105613740c0850709ee1fb2006c1e302821e7c331817b03be0634006818f002a062c00d87b90a420c1c182807f069217fc62a800319122dbc1a988fd092e1fb441547b982f6) (ReplayFast.packedGroup 6 0x144602785108e4b1c9c39242b9868221e2153c2b9054d0f7e24783de900b14e4402485386b2214a3e1c34d0f851b6e1b086da8a23156c28848ff86ae0d644e448fd86ae0d644ea48fb86ae0d644e848f988ee0d2430a81e3096a19bc2db82ef0ff6331231ec68d0e5d18561a481e30ce109de10c821b07a9040e0ac83650c8213f430a8665050e2dbc08180fd26f6237c2b581350fa9092e90d86370c7a43bc1b5815b069a1b5447c87e90f1e19bc13b84e30b4247f467782a9049523e636a836b08ee23a429385490fad1b561b580a90146036436a48f384361f5a476c3490c4619ba475c34903c619ba474c7df048d238e3c888a891bb06dc01e803b11510a4e149916a883f04cc320841e91b722b42ff48d5806e00d43db8d4a919f13f48758c4c916722cc7b7482582821e3c41248819102307a462c663250613ac46248cb8bba05020ebc1d724ca15942fb48c99b863c640a18ebc918b006c3c748bb8b060502459cfbd11650e362ae838c916b395c73d81e51cc922ce7cc81e51fe109de2f78a2704ed22be84c866f09c64ac23b6c6650ed922b629f923488f30e3c2b08478915712cc8a748a7865203bc46f48a3a416091a450c4fd0c29227604692a88f9b10543e6447583ba11d244cc3b9113120f6859883c91330eec99d4891872201a2445c24910fe1722096c12d120d20f69cc883c8f9b18ec3e6483d842220f4105488991d63d747cd81e51fed221e2898f4c910717f460b85f291032224619487f8492151c121487b88ee1fec0a085e119f521e614280f5053d0ed61da8dd890e313f494e486d896a312a434d13521e1216e3fd8cfa90a70d544f7484f86aa0d5c56f484589ce1ee2420c5310fb920f62a185888f67085c3d9483382ba4512412c21b04911f0633282170f8120866e68fa503ce3f3240ec2912525206e2da91fd11b1202e2cf92e48fdf289c85c47eb826a04b401146c783421b1a3f2c4330fa91f7e1b585b10b761f5a3ecc4b523051f5614382fc854f015415347d3a076202c81540d186ce03423e7c8cb099d183e20a860e8f97006420b92368223002408888a88f8f171431747c38b7e421a3ddc28d0f911ed61ea92488f5321bc26747a58a5a1da23d0c013000e04423cec6330df91e6e1af85fa8c57074c315479981ea34323cbc49907851e4e7a981d3189d1bb617f864884631bb419c8357042a08c4982478f8b8a16d40a0478b86c24a1a175c2eb0c16474a147c28f15691e1624c8cb68ee3199c869474d8d061b5a3a4c52d24350006000896c800b0004002451180021442309c0010c251a36000868c8d070004341468b80021a2a342c0010d091d161e0856d18f91ce62e083e886b70d6c839428f94c2065459c423fa10e090c354828f047d094636686cf0d121c2c1284737869a1fb20ddc1bb04fa3e4a37ecd2521d11b1618382f88d2b159c3318a2726f60a1c8eb42998ada0a62291c427028114363fb82bb08e5125627e8317063a42e496187d6890f13f420784e30cc619b484c8621062e0c743eb92c12171113e2b085fc889b15042ff44298b0217fa1bac4e302d219b214cd0a5073e01843ad41078e8a1b12000c29911fe0a641ba88c9020e237445d800086eb0a6447c84e306ea184421487df06d6140414c88f900021fa433690b911e620942d385bd0bca228411a884488530a64083842911b90de627186710cda0c642e185b30a5a1ff4891853086eb0a6445a848706ea216a1bbc7690bca18fc31c82ef0bf50dd6000833d0532041c46e88f90852122407a87df0a020dd435f86fd0e320b4414f88f311420c3494e877f06e6211413d882486eb13c41bc837506ee1ce439d844f022a1d6c22680b90c6631dc1fd448785321c5c47c4427882a3312083c10709fa0a6433e8cfb062e0da44228487092a109a243c29911f219c427388a10cde000414c88f90b4e08d4412852711e5109e14c84871192000408390eb10e233ec47c86112626216c21381e2890f0a6408384fd0cfa0c9418b8cfb11f2103c27192c30f3e109e2f088f287c3199485c930f062e148c267859b2131041e14c864110e218f447c800106ee109c46484d5090e14343fd810710b60d246c181e30fee209433784e70686169c450809b07c2295439b4107800213541a082850c2e03ec34a81068b4b0a14387450d853212562ee88f2890f0a6421388c9053213f447c864110e218dc31e8001217223cc18b82ef0b4a19bc3fd86110c464c4c42d44278c6e18f414c88f909c6109c177866d02d211de2ee85a4884f0a64479441f98e2103c280875b092a11da083c00106f203ec21340018532107c000848f1191000614c841f0002122446e4001853223fc8758299083e124444187a909ca4aec14c84870fbe21c408e841f0922220c47f84fd0f52103c23f80010a1a0dd4082810710b60c0c3a4818f072211cc929863300ae018c007881b1b963e8c74082550ee11d2600890ad1e4903ae075921a890f0a642434723869602b40b646d589fe0c040be46c98436086491b467390de117220fc6d50ce60a6447c88dd11fe0a64479829909fa0d3c1bc8cff1a061d0c94e86c9104a2ba487588c9108a0cec308827b083e1d2439187208e874a0c57485ad02d21cc62f08d30892b11f424a92168e230dac3208d328dab0a643d446c98532232426988a08cff)) (q (ReplayFast.packedGroup 6 0x17a43fe42318d824d9c0b184a7046108ce11985b30b8621043fd829d8c3a109a119c4e726ae16ac42286230bd21f72113c6ff0d82059c0b1829d053e129c117822704652dde19a826705f91ee62e18844844b054c19d80f50449181e24193808b431c64255911c896312cc0be4279906e2dda06bcc0b04f22dec1aa8acd0676035c50d817f133e294452286bf199e1c1c589921b019e18cc3ad811520e62d4438b8cfd17e1119e18188dd042509e660580d721d62b3450d8bfd067605fc244899f09ae2944360871b0c8e2c4c067875b022a1a5c9c08c9681af302c1eb827901ae2b345bd8b5117be13d487486cd0d961b0438c8cad14a2191c5fe899f162635ec2f3846684f3302c06b835907ae43ac5668bdf16a22ff419d83490e2e047c2448bf109364e0466e84b11822267c3198b6f08ce168486c40d7981605bc06b8279052a0f5c33187b906d221cc4cf8cad02b20d3c9418ae9196e2ff423685450c3635ec3038c4e94c31fdc33e47b9852a2b345898a610f712dde5bb8ce317ad1ee60aa887325f21ee2650cb0b16ee2b1409d8cc71942221213cc35904f2135c9b582eba22e302a13ccc0b19820d841eb82950cc643ac4cf8bfd02b213ac1a7928315d232dc244846d0a8a186c4468c4f066214c407890d902da0bac06c827891a30d844684cd1a2160bf246ec34f09d64a1446e4cc198162c4c6608ccf84f62b32660c35916721c643658837222d2cb6226880d13b506961a685bf08ee1fc429384b309c606940f185e11659069619e8b1f16762d0c87387890d9a1b2c5a586c10e3230bc63c8093034a292265fcb7f26262fd20d2c2470492069419187d6956b1fc427182950a4e47f42df8ab4986b0c84194c329051630d265ec789157932ee3b48c450ac246a262ccc5916a9318e2f28c630ed132461a78ae925623112631c44f188b11dc3b4929d0966044a349c27d0d252cb62fb86789323246c4b589910f12266247cc47706ea05a42db8c9105dd23b653090e68e631cc447c480d88ee2cb409f863f11d91ee65898acd16a222145bd4693867a3112112c4d701364d9c36187010d260a1414e8225148906b61a68217048a421c1b4866501a606b440685e90bce318c25d87b8996f4a0c90a8ae88a1b14346984cb18ff6109a656c789105a325e5f8871716a1324e2408bf0992314b48d64481881612043a94c8f85fe0b02642c3490fd917de2b085f6913f470c44f443b89b210ea640c18d048d31fe2dd85fe98f30d5c63bc27d06e531d627c8365146e42e429486390c7e17742ff88ad028131ce27c8365146e42e429486390c7e177445d85fe98e314b451b4c698c3a0bba60ccc19072d31962f18361038a4aac40b85df06520c6c08982fc98970d2433890990c4618741af82ef0bfa15941394c45a10248b261eccf911091bbe04d86ef14a122161ab8285110a191a61dc6c1185d1a561b590ef2436056c6c18c6304961a5261cc52d0d0130be26b934e98473a8c90e4269842e071c1348ffb0319306e43780de8ceb0d342e285410ce923a61a685c51875200e18388e906091eee10b83610f751d5e9ac88030ead30662b4876f04e603341cc47a58792158c1e14791800e0352088d2830b6e340c2758477069e05643328365165a1e94088442584fa48c4212408ba436022c32546978f2230c2252c4a50d2d2796091811f13c92cb623b861512ff144c60c426186ca1a0413082fc91db18e429682ef11d9256e596895b01f225fa596c0f501ee2cb260cc5e10ff92ce619c8372964b00e473c4a61a0d6191e19d83570c8d1e4607a911e889b43bc2f085dd243616fc2938a6106ea180c226862e811743bc2ee8a2924360dac0ad86650c06182c293808b066904f6216810c81170884045813c8ee31e440b641118ffa1784417879f05de1dc454d811104412ad609f844d0a5909962ea8264955b048c4f648e3938209fc4d947a588ee1e942db9098827b04f43ad40b38012001c05988e286b7048c1ad41018fca0402530c52708ee486c877856703c51ef6332836901a6085c1a287bd24c60324400818d25ee32223f2c1a10fc90406332834518aa08641b2828702b633bc08082c70c3e189c649852d0bc231c2080c10902021e0c33f875a8fcb19941a28c5504320d94143815b19de06b40d5852d0f0631c43f2875a94ab086c2964a2d86760ce454547b7869e205c2f1821f0f3d063e07f8c45031d072e05682ff034241fc3db82190f2201d40e592728db718cc36d493986760cf449c4a27867e0a1407c92b893eb01f406f418f831e2ba22f1c5e3231923a61b0911a8b93178c474434b869602b484385c9020b0d2c10b80ad10fd03fe08280ff13df0324066802291a307147318816847f0d840ac834b042e02b411f90a888cf13ac941846d0c2904d63318159069e0d841438335043a456c27581d303a21ee40f188e30f2216dc46840a189d6198c1b08159115204b406c80dd0142074409a827300d20bf4870846693a302b43e1418f831e188430d80cd03a20d7c1394971867a247a001c00301b21f0a4b6c115270124268758b80920f16ec648486b8b0617fa393c72710d639dc12b8e6a8b47168c1ea49058ad633b2480c0df00d2063223ac47508e523a62bd85fc90f34d8c06f45a38b460cd2393cff51f7e095474e46d58daa23a200fc547003d) (q (ReplayFast.packedGroup 6 0x2fd2090c731132209e48ae812082db04d40c784eb195e02841a4809503921c5c57492830c461874177835f0462287c5bf8bf5023a123c6a18ce901e205b406c8c4a8393273c58b8ae50e621c5c58587891605063e05080950e2e2ba4311861d031e21ec6638caf0c8e1c64365873b04f227a45018a0b142613c431a9280826b06140e680a1012a2ba494186230c3a0bbc0e4809501422034992833b143e2c5c538813506be09fc13983731a8602e466b420d979229144d141cd812a0284406818e839313ac1a482ff039a15f410682111c1a03740b641938b7a11dc67f8375062e17842fb867a8257138c33686210c361e6a07dc3191a8102860508095039203ec0958941152a2a240c28ad1065a2adc562815382460bc2095c0fb151207244a080a1152a169455e40fb8392028404a80fb12be2c7c0958b43030a05bc4af8b1f06aa0cec5aa8c59062a2b6c2d385bd04f608d4213412b867633f42a8811d0d821c6c62c864715b503ee16681c90142025418180fb032608cc067833f044e03d40a9836714520d541129093022a04ac098834f042a16f42ec434f850a0c4c2538703118e193c15c4225850a19249018c011a52333411286b6867f28a44d14233850a0cfc113827b162e08cc1969226867f0d544a886470e321c1c8a5899913460cb623b921b090e16dc3fd419392d6064c5148b7e83273274572827b148a2da42de831516fd03ee08792cd190e322c07d8355050a22140c98a291d72268c4248bf4832725442d28b0281f74b34087833f12d62dcc30b848f245a1c3c07d87ff1d961b0c228806b09421c042c3819305410c5623b921b21de159c1ba42cd83920612112c33f0dfe1b4c3444215934608945e441c9869e072410a809518c62b4210ac1c9014202540bf8a95151226fc0aa882d15a2139c3a190bd157a123c3d541c9814223741a78095039205fc10a8c6316aa0d3c1818c630a5e29c2118c44f0ed108560e480a10606237410a84a502aa14bc1968231187a293a10ac1c90142292456d89db193a0cec63b83770e310726050834f012a085418a8b55012a0284181817f042a0b3457492830c42186c2d681410afa072218ac303188a32ec06d85e2859b32445fa8a1f16fe03e4247811d144e0c540a6421581420c0c0bf8467163e2b6c4ed833b042a191c13d871919f20b3405e8b3a88cf025405083030bd22ba494186210c3616b40a0857d08ce1af43ac85fc8bd3025446e80a106062ba494192b12226161c2fa8b9509423f3c7b290230452388c0b580d91d963a1407c825916050dde36590e7167504462de8cda81430254088837715a20254088837716aa028418385e9012a04441bb8a7104fe14bc4d192330f7d17a604a811106ee028446e830714e214bc5aa44af88ee25fc47c432d84fe09ec51e423195b614bc51e4111846204440508307095e025423b897f11f217a490d863905de14b4875832c8bd32a2453e8a2f12822af41ab8692865b126c1968a49263609fc7e7432d893617fc0878581245e2e54297832d1d9508c60c28111812a04440bf8230894b26c429789da84632c5c568818f894a287a050c0a10462071404a837716aa268c0c780cf107e178c40b82970bbe0c6c60084810f3e2fd20c7c185014308c404a837702fe4c9450f81f706ee2d542f487ad1802350c1a784eb06c2071457492830c2216b430986cd0dfe4c4414180a1031e2fd4958848f02263484674461382ee05d405c811518c917a61a784eb06ee03c407c816d17ea03643db45d9814e0fa22d5c5ad0f3d0a7e07a829f029908c604a85ab162e2b445aa8a2d06ae09ec323871b094a287c0bf89a302a608c2257cb1715a209ec1ab8a2d16aa02542578a1f0c8e05fc67a871b134608c652282311792175e04985bd07d116ae23b811112fe061490d86390a5a0bbc43544af812a05bc0c28111162e2b44252c8ed17c511465248285149d108e2429240883f18d4091848922961c2438686890ea212bc228437986361fda178c0f50912333431a84f1053f1a5c25286b484c313541438f7b058203c4308842281f7185c07d922d212a4a3a06bd0e90dfa4df4366865301ad04862a88a511771046e2448bea81af1bfc15c40959816025456680d7178a046c5bd81211436033c0bf875b133e045411985e916a108ce0a9835506760a1407a921b0c6641cc46387090e16129c36086ff0d464c240b1422786aa0cec1b985ab0e3504865ef84f506d232b45fe84fd046619f43ce8b508237035c5e2809502360bc450d411b81ae2f1404a8121222e1eb407b811a8243035c5e2899f069e291c07887ad222d046e5f88099853e0de42d985c30c3614c43fe4095812a2dec5668b13199e0d5c19d87dd143605fc4cf86470e361b042d58551192d0256605884114362c4c6678acd01ae2f140bf85e9133e191c38d86c10aa22fc420f8bfd09121c7434786b90e321bc40a98501059608541ab833b11de2d4407a823109d22f7c11381510132025408a812102360a0c3ad82610d0a1a3405c86330dc644b412f916f0bae1764309866090832b3458987dd99aa191a2d5c1530b55109e4c18153084d0bc6067875b06c6457c90d831b05e209ba2f4c34922bd16ae07a8285044d109e4c18b3116d203d459c8285084d139e1818ca11695109e113871a853f16ac1bc83750c42) (ReplayFast.packedGroup 6 0x2d348758b210d4643a235ecb5109b22d5c8458b508d53060c5a846a389ea2cf234ac92126ba2672349cc092532303a344c06500ae0f120f8c68903de07c460f4689986607b4685467f8a06133a33dc4830ffd19a6087812d0939190610b92ed210d18fe004800704a60352311c0910129184e1af8275866209d22fbc53f236517a633386690281178e19e90811ef1177e1b492188b7f150c62f4597862e3bea2bfcd71045608b4702452f8a86081c2c641c78006303209ac1c7026a41141d990388a4f299c30b8a4a88eb03e407a8996847f0d6423a40ff8e4603fc11f42f98aca0be225ec4b3097a216421c451980ae04e225dc33923cd08362c1820c861f036c062419584fe4d140ca830f0975143e18c93648a1b186c17744f1a346037a276c24d0bf50a6614c921a89d717842fe44e78c6a25ba0d6c66506d2094c06981ad13de169c2e28c35008241d20e7c1df039d108e278842289870d848e041d583aa302225dc3430ddd0fe627a83f8896313546c644298b7210a2253c5171961094e054825282070c7408144a582ba1eea250c15d0f950f861f086788037199c00d449b8a323dba243c487136e08b470544879f0e24b47fc447586ae274a233c27f147d114613a81d30661113e1b282fc889b15b48d1443384fe2492213c27b04fa248a112c22512a50ed61ea84ec86ef01748e34367867a059a194c66506d2034c1a280b106524b4c3e04329868a085c058821d04a6092443f832900450d3e0e987d4843b087406483d1014a0242194c0cd06510cfe1a19380865b144c28a87b8862b41a42f543018eca35fa179c0dd19690bc6139826f0abe0cc2175cbd101ee262a166c0dd07cd0a5e2e4824d08521e6a149c037240d09e62bf8585028109a689d81c284a7085c1a292f684a3428423a424b8be6157c2ff4233847208dc1f441cf8a42396c6bf41298252029c0e74231898a4b82097c0cb025d089613d8942842b024c1f4420d8b7217fa094c129171904ce1b5829711421c4432081330faa0bfc219417182aa0474128817104aa094c37a41e381621ce20ebc3590f6107565148c0c839f486c0e5c63f0c72072612683e8838f04d46ed41a58632477209ac135076a40ea09ac3af07623772090cdd320360e9c808410580ba433c05a40b380121e4204ac07b00ee008a001c0950efe02541a68663000602cc0ad8105042e1f9c06783670f66326c354826f01a602a40c6856b038e018c3c780d1184612cc9ab4105826a0254059817f00060d343318d830e2e06942df844d0a4e1fc475184b509660734090830503ae04140e481cb06460924051830101de063433f80dd0bf617fc4488f008397056c3e481cb04320c020e4c1c916fd072e077867f02f9041690590f1048a091c19181048243073462a82190242072a0e6c0a918f5072e10c8363096612d43c188a7019605f2090c3632416091c05487830241072632492030936046c8124121850e0adc08691ef02420bca09ac09500060684059815b069a360c0d285bf0a4e205468389290c3a33bc09a8140834b000c04a80b30d2a302a09ac57d01ba4e1c2fe410581b205f2059c095000602cc10b8185015a13ac574907f105102ce059818481d70c8c47940b3816603ac182809509d61fc40828a1b181602540758ae900064a0c2758db10b6a360c09a85971e260c8c3eb813a831f0cf43ff40fd8ace0502059c095000603ac0c281a1015a22a4059928315d203f42cb85b50f2a078c46f8075039e49ca09ac0950b7e03ac08e8b7a8243004c7574105962609f453640eb81d606140018095181616fc05688a90396228c57440eb81d60612081c4bb0986298498740eb8006203404a834d015a22a4078810314361eb45fe40a1800e042a001c095014203ac4e881850f86143c01d8003042e0d340ad87e7019e0d9c3d985df04de0a4c13488e911ad03ae605810501420da404a8217069a198c0c280cf0a0203aa082c0a11816025405688a9042e165c01e8105036a05641a68a7b06d22312050c0a102422d4409a8b3112be2b6c5aa8095089a06944ed416d81b20922090c0a1012a0c0c0908d030a4e1fc430884e3031e32fc4d1412181420c0c04a812102da302c50d87e909c6063e04a810f259a0614125849b02363b2a0b6c1d50243048404a80ad115203c4275834d02da063c605928315d216d4217843502d2186c3d68bfd09fa14320c7c5c50c4223620b6d283012a02840bf80ad11521e84856881b01e213ac181834d18162ba4958811322c619e467d84ef198e2ff48528cf110ce3cc2050c16d014202540c78b2d16a9063e05080950b7e0d3429387f1115e138c8fe8d7d156a02520b6c0a103aa04d668180948143028404a81211816445c5a88a1b133e1fa42718c92824305fc50d40a186b202846059117178a2d44633899e8143025405688a901e21eb41754095812a02841a48cff024202540508ad1101a1cc40458717152a2b1465e89be81172034045412181421c5c19d8121012a04d40bf808b258a2fd45bf89a3041a09ec58b80cf06ce33f408a812321263002045c34921de1cc42f0808a826b028438b833b012a05fc1b1880d13462f245fa8a5119fa1b0408a871b0c8e2c5c06784b1189504860508095026a05b4657833b0e2e048448d8a1f14161cc46638cfc824304845bf89a3103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c16b8455084600a41c28cf3004e02ec04140ad80062df458a81710e32191c0aa8acf067a26840568c6d120e2fcc3c48bff01d62f8483f8a6f04fa05620aac00316fa2c540b887190c8e04741aa815506220a0c63c86d314de2b3c36886cf03420d14379870b029a18cc31a82cf17fe2f8467d80bd04c905363ba86b500060b5c0dc87f5174a12440a6814f01e201ac1638421041d05c600186ee82ab000c58a8b7d02aa04741aa817104b61c64390415580062c545be811d06aa055418984ab21d2107c36786cb17fe1ae4385871909fa0b4c16a8647037233dc3198657159e068467d867d029e24a4035885e82df000c5be835502de148c5a9828506720c0c4168c0d17fe21c427e8b1508d605c413d84ab159e1bf40c280ad0c66195467d867d1a4620d42cb47d3842649dc105428f851e1f2e08f812313cd1c3e38789e516cd1f1e28b88468f87185c5fb47c18bd2313a3dfc53f0bf51eee430884d03ce215a3dcc4dd00051ede155807e8aff15fc8ca430b83de400a184cfd11f96316c738426386c2497212fc36119a103fe1ac929d10e21da42598bff0c66075c66e8309067a0cec5f9922313422b3c07f8b7c82b30d6458a80bd21ce23b436886cb159e1bcc38c8b3924f62d4c1858337067a098c12f89a1181a175467b8159015a43645b7890714a91d5633187548f67386c6f881451bf90dae35180f506d51ec65af8977172e0d542f147ab8afa22ea3d0d00d1e4e051c6e5401b8ce2426400d87c68f3b170c45e45f985fe17e2384c3570e111e6e4288bd88f33162c3d285908f2b19e460747939e5237340a390168f231b144c5478387ea37a23acc5db18991d563328c0e8e87047c6ba88368d8b23ec19e83730e321c6c36586c11ef2283458290e717a114b61b2852d0faa1b1239cc2c7050e0c12388c30518ae0c1a224c44920291b561b28c3886f71b541bd87d28e1f279408e89fa8e130d644d6470389fe2fb236ac7d31bba0e9c81746c995f64714328432f865e1b2234fc3db1c590f4e10c80a301220f4c445468f8132266a0ddcbc50d3e11fc38186d51776124c5df868f13fa06ec44646d58e062f147bc86bf0d961c245df935d0da91c26381833d179a2f140c090eb13fa207c5b54703930a060c5e2469f8d3e2f3236ac18113f91a7e5e2869f17761364845469f8d1e27f434f8bc521d6060c5b589850d530cf440f469f977e026427f868f13fa1eb40ddc1bb17951a3e0c08bc48cc30cf43cc45cb89f20c8c10b821b0fde486227fc0990a4613fc5fc85330b4303dc3d644ff813214cc1ac816f08860cf43d680f70912047c9ae81d701ea1b3c3518bf70d721c2c3478c850976053c1b283690c2201ac5ba8b050c6a109413d82d70cc2299435481b909fd14ce29185330302283448e84830242288c24083650d463214510453382c202662918533013221cc2d081831239168641687890d46060c4d28717132502662998183123a1eb424489a706ca2694642809906d71a8c07c8992813313641b284f90cca047c1ac88bf0fda1cdc33e85db066e0c6c1b5863303ae26bc112827f0812026449784cf1016205a299c18102fe267a291c003181113fe2ba8c9e89a30a7c2518696898f0d843c944bb89ba33920c6c18d1159120e19e8cfc88cb000c567436789060d9a1dac36b121e06044a0436b88ca24f44a0836b092624ec1da893e88d7047425d85a1270511961ac894708ca24fc4a2848f128643ac49a8731126624ec27a87aa876b0d644a0811f26ba1b3c3a7894708ca24f424c8937084618cc31a83b488cb250466e87890c660ed651b893486d725144a08c37128d0d9e07c888c862b144c2e541bb81ea1c5c35141a99e5a3b3c0a18dd2834f367c79581491d4904c685b83148243047c09189ea818f031c90d40cf8352148a063c0c721dd032e12685d8818f0dac27f80c702fa11ac232839f022a05fc00185e50bba017c3fd853301960c0c182858303521b54107806b00fa17fc2a280cf086e10f426880f102961adc36083671341033e06e8b951c561a7c0678f511eba39649c48f84819f000c34f8acf098e08a47f48c5b1fed032e2ee87fb0bca017c1b584ff018e05f42358465073e04c4332817f0006056c06580dd02420f042ff8813019d048641a85830a8216041f4937900fe00241da40cb8bba1fec2f2805f06d613fc063817d08ca0e7c1e180cb0b06033e0dd84912001032e3ab82111afe295a063c36b09fe000c06580cf01b603640d387551ab6486c31b80c721de177441a87fb117222b42c081bb059238840908fc9045a2b3a0d3d21b06d613fc06780cb0eaa036c00180c7042235fc53740c7819e017c0bc80db018e032c18183050e06083c15182b3034e4a4c0114703860a160c3fd85dd21dd1bd61a28335191228ec05486f483772bbc52b81bb16b91bfe78d913e8deb0c646ac46f180062682377c6cb0da7439c5f046bd89ea05d21a7c3610c860d3a354c9c1157e1e245634017879a134c1fe80168d472d44351818113b91a8e354896106b205bc5a886a308fe1af45a684f3023e20dc36686cf0d821ae43a78f79168a12645938b57029e1b4c590813b060618d479483a708a91b4e5a88a370c66108c59e46bd96a21aa44b0833d10a22d1467e811d16ae43ac59046a396ae1aa44b086bd168a3de435f86cb26ba) (ReplayFast.packedGroup 6 0x198c27c90990b6a20d41ea8679099e1fec945415388a60ac419284ab0c3a000c93387b90cea0c943bf81830cc604342fc85910b16125c28e8152895b2fe407b868e8957000c3dc82b10cea1dfc331862f23fa18141ea867e8953006400980d488eb13141ea80ef057a47f2235c2790425115605484548347068c22ad0cb0165114e3dc834d0ce10f261a6820504f216d468d4135826a0f2404544258116164409a435b86b63b22211c1bb0d1e1a8c26b869688430dac0ac441f803a230c410418b8006499c20f811d023e2de40c58c04883f000c9338a150242062c511440d89fe30121fcc4ff14d10b460dd82d10d1d0f4e1038590879b0f6c7ff43c788ea25921e2c46305610596209843e820f135c0838164870b06840d5859122820ac20b1d28302c509be3b291a304dd0e0e1c1808a86f71224274437981ea03dc543435b9d8e390c62d8ecc86970d2c1cc43558ba60ccc2938ed2866b16e419a824c86973bdc7c590a48673372c79381431d8d0cd62f493068653272c1948e09045638da194c229045a3dfa189d0351bc60e9c8204311986203d47a442d5874e40da169cfff1b920e9c7fe407180e2022a167c3c70eae022a0eac18100060752163ccab05630f141bd808a84cb1154254845284c70d1c3b842498f421e4c1d183a71b9d089e0e58a3682c7426c087412781ea1a8a07fc0f5263d022e12482c70562049c07f8af517360d5c0c185e3011503fe09382d504920ac41678c370306127404590eb067a03fc1b9871b0d821ec439882d3104629440b185d704c9049e15882d504c60b3c12488510302060c045833d06e61c643658127173e20dc4f841278562060c0458717058e499c0c984af01fe0b4c113812715b1098e15884dd111e098a16ac24905620b540c0818320ee21444f981d717410b565cc82b10306022c2f182cf86ae0b52124c2cf17520b1c1248af285ab0b1c15883590302271a124c2b1175a13e4332827b04fa2a8c52c8c7301fe0b5c12485fd057217fc2f08b890b4e16ec28d8b9100820b543fd86770c122e840c089f30f1220b45cc8b2909b20d141978c9a85ab0ac40c1808b09f2486c33e89f30646439c36686c105a230bc049907f01ea2ca2124c2b105ae31cc07f8183011613e416a921b0cfa19e45c889f3062e0c8c2fa90e7249a09243668b89012630ea16bc5b10bba17ea16ac6330b0615f415881410ff606443018ba1030227cc62893170d9e2ca435c8345034234e466642cf858e0ac4167926705aa03fc16b8aa504f62bd216bcc37095e43ac24e42d58562060416382d3067609ec4e381830116207c575871710a22b644168aec85a70ac493381811372060c045833d103e2a7438b8851150620b454f42cf858e0ac45788bab04f630dc5508181030611fc0c5877f13e2022c07f81bb023a135c2418697172e1c5c59342c78562060c04582c71a8a0b3c5c784f5058e0da41588d4505a62c9c6428ba885a70b1c1b482b109f219f43198d45059e03d437e87ad01fe43ac5cf42c7975a0ac41698b8b09ba098c1678359058e0cec4288b9b0306022c2a8881f09064d1435f80ff022a296c36581c5172613d462e80b904e623441bc881685a72eac1588bad09ba098c27b82c706762ec40fb85bd19fe214468887d108fe022c2ff85fb17362cac95893810ea6234c2c7811508120d7c92d86030fb50b3e167884305610b3e1588181056235144f842c7858e2a945d682b124ce2eaa163c2b11a8a2a8415883690e6e35145d442b98b8217fa158c00317490a16142864f0cb63bba142ceed0caa3bca132cb23245a2e1a131cba304c6022c5d388430f5a16845d680f517361c5c595426383062e9a12dc4b523a908c627b82b0835b0bbc7a74171823e0474526415982b23b5a0b7c1810005056e933800282b33b6c1d28ed482ab0f6c76b415387aa106c33f414d9e9e000a093ca830f8a2c8a045c97b12f225d44bb8d4524ce252c1da827b024e03fc04589730e62256423581811225022e09380ff12ea25e44bb9267076a35144a586470e321c1c365863518a20d6c489808b12b1049e4ba897912ee499c1da8d45129609ec875880d095e25cc411810f093a122475f40ff96c22d740c089e316c62d7c9338d45151a2b744768b5a81a70f341fc40c780c23bda056c7c30d45023e33287bd04a60da419481ad01a627bc85485e70696269404781ad0f7a2f92047c1ad06521ef45e580ad035a13d41b4821704a6199406989ef06520d143de83d3011e098c8548641012630bc35f86cb21d22e02056c2530cca0da406989ef042e09bc0d68329068a1ef41e9808f00c61d6c510408f90021bd2013c003004d017e0478334804f009c50e8523015a05fc4d08c0d067a2df45ff812302b60d5428090ef243628a402f85dd0bc22f843198b15084a29bc07f835b05aa2d4c1418127159e031c0d083450e760532093c33d16fa0d545ff81230cca181c5f9827b0c8e291438e8bc70d72138464c864b199a1e9c30f80f1046103fe19e835502461094537870d0e161d4438e8647159e031c0a98b52818f06843fa8423174902b60138a1d0a46031c6064083a5ae0ae2013c52302de000c606800316fa04741aa80ad049e1ef494e88710ed203fc56784ef17fe18cc5f0827f21d2122498f812724461b4436784ad081a0c4435c870b0e9e)) (q (ReplayFast.packedGroup 6 0xec61d8808a878b121404543ad875a022a1d5c3ab01150ea61d4808a874f0e9c04543a5874a022a1d1c3a301150ece1d9808a875f0ebc04543858aee022a137d0bf04dd09de2ae827686eb01f4871435da52e1d62144c4e305110d362fa85f6865f15942df43138a4a129a16ac7b90c290b4e25d800282070c9408142d18f724d5a154c36116ed09e62f487a684ef014c3af81c284932fa458e8ad711da28920aacee702aa37d2050c01301410906155862c847702cc254810c81af1234045408381ea0d7408e80830946035a041c0830d2e194c4634219a13223c433641a7845614ec12a82810df21bdc3b385f107dd05e60bc80b48347168c267419999460c0a033c57100ce1dda0c5c2b1242e17f20acc55f09ba234c28184990b1217d4336837508564b0a0a5cf6f1b9a07b47e6414780f201d4011412780ae1eda073c9ef04e5033600c810a80cb002c009807e802f126421a808b220e0562007c00f00d6000c0c1926700ca11fc3bf801709261c5c347812701cd005e00180650efe499c331834d0f72003c06e85030ce242642da81470376036c0c18017048600dc34380cd0116127425090c3029601d40d08421256243020a5c08b00fe016c0ac8fff07fa0baa066c687000601f41dd849724161a3c1ad80f70e05005e331834d0f72000c933800f01ba0194281877f0ce242642da81470c22169c969806b030609dc2e590f50f1e005c24b80cc802f0cbc20482170bde09dc0dd847f01161274250845d08b215cc02c88df006a005c0ac4147a5a60efc2c883d300f201d412188df04ee1284218849c81cf1a3c0dd86a309ae3d249ad40658006499c0c1800f00d630dc3bf87b90a0e13dc03280cd97f212b416886c30d72123c0a8406580061ee428384f70efe003c0c0806b0306499c38b868f03761a8c26b80f526b61b0c35c818b0295006e244814e801f000c3dc800f0036019410c40a9834e226c0a281471b2501963dc800f00360a240019267026a19d413c81df048210740c08183069a088c03280cd049247dc0ff83c901164da42c9877b0152104c21789010626115429e810b052a066436e876b0c32124430082d51bd502a600d87b9001e10dc31281350006499c33a8279049247dc0c08183069a02a406f81a3219612a408540a98f72003c00d84370006060c1a680a901ce426400d8625001e04d43dc86750006499c13c824905120f2406693690116132412081810efe060c11d87c903761a8c347835307fa135c3cd936b14090a2630d8c6084f31e6409a42498006003c03280cd00361ee409a86750306499c1a682890492149428e8589104a4abc0549224849304d415484370c3605a413c85630492022a154c411244209e43e942898006499c3dc91ed0c4a068461685b5086e1f4c306846a84830904032800f20723764122c1471e690196066801b0006003c0c0818324ce0d3489382ab0276019431683c30c4a0a1c1c28c8f0849090600d87b9001e000c10cc25b0871006e3dc800f026a19d4001818324ce006c2b1858b0b120334957876523f608641a681a124e60f2430e8c948433033400787b90006499c3bf8183186e0d34338861103760dac5fc82d109a61b0c3a3907b1809033600780c98f722e14001401b869a1ee4338800f026a1ee433a800324ce0f0c2c480a30116109461b8183256249cc15b8d5d0a0e13dc256400f8f72000c1a68663001e037c28190990ce2169c2da85c510de010421884cf21ea03b40a080a3003620cc064401b8006499c00787b9069a426406f8241015219c42d380410a06198c43784310306133c07485c521ea18bc2da814101da028c00d823b019a0afc388840c819b0a2419580c988ba2402051c5710aca0ac200dcc9f078a158c24e88331201003e00782a90432028c06688010192085c3bf87b9069a02a4129887f210e16d43da8670801f003c10c80a3019a20040648003042e075401184a5048a0c0c00d813b092e118c136c2d30115006e3dc834d01b221fc338801b083218ba122c0a3019a032401182a904322004001834d10ea085c3bf92670f72198c6448c8d04da0914250840c878b09e464f436d9baa3cbc0a18ed0848b028c25282190192085c0ea877f0006499c1a685150a3a16d4452824518a611d40d0813b0b160f12007c2a90432028c06688010192085c0ea877f0006060c3dc834d0cc6043c31f8c8d0046003c07484cf07aa166c452847504890aa6281800280370d3419082890035086605180cd0192000c3bf92670f72124c24c8c19056219d42c4851d07aa140c40087b9069a198c10c40a38006028c249849919521ee400180a3069a0aa440081810cc60354046850304310aa63dc82b10cea000c051849924ce162428e877f069a198c00883d501b2140c9698219886219c20a9ca23023e3012051c7b9069a19c40b781530146035403084a9016618443dc80a300061cdc3bf818324ce0d3433180d90a06043496990990b4e16d41ea84cf21ea102420d84970116357423f81bb002f005c07b8bf8802f265c00b898a81471ee41a6815f0146086412187c90ce20aa400d415382de12a400192670f720d343318323064a054c051808d10fe140c33884cf21ea106c317849708ba41fc2c882b082a705bc25480b301aa01843bf83250562114c0a9836c88a71ee433a8003069a) (ReplayFast.packedGroup 6 0xa285c50b0005185666580028c1b355c0014601986e000a2fcd371000517de9b680028bcf3e0400145e5946e000a283c705000513de27b80028927124c00144998932000a24bc4970005136626c800289f313e400144fb89f6000a282c5070005137e282800289b7137c001449189b6000a236c49108d9175e00185db0b3231c2281c5030005172e2af84ea8aab2144001408d87e2155404645c58006136c2af883520d217b22dfc00309b6157c09845b59126000a0c0c1810005168e76785978532256a21bc2b7086e43fa0c1c183000515be00184f70ade15c423e45939e724154225902e8b133b6c79c81452089160e02d8ef68a470e64158450f8f2e000a275c59102ae1622001c0030a4513963d18d6a85eb01643be424b8632143c48282f4838f14849228d7e82ff3da478182e5020104fe2c18c7e8253307465585fe820336bc0f38f54804f092c2fd400382fe000c0e3813f143a009c08084e521d62f845ff87ad01e21c8c56788ed086a2c5413f85e50ed229bc31c812887fb15f4275417f82fe009a15dd25724a217fa108c5fd05760ac201ec20b042200f494d408d87fa0e22042c08d010a1c122c2c64f0caa3d12243c487015e097217cc58f1dea0be22bcc3b10746375a232c59102ae164a1eec4db077e141c06e84bf0e090da61ee859102ae0da42c985790cf10f761ee81570b210d9e23b811282ff071c0bf8100827f000c01383670b0a165c0808bff17e628741ac87ad19ba03c4319813f0e450d9e2cb800317fe2fcc2c28a1d08ca168c1ac802704f609fc58a8a6f06ce337436d8b528b4710d42324597a1d6009a2c2c17f0202009a2bcc55f2451068e02f81a28a03140481e4577863a0c6c18b820f101e08422b9c39b0aa3411c81e83a3206114ee0fe920c880300ac0f68072871b08bc12e41578a76055c7ff424580a60e320abc573041214ec2a1853f03be3dbc1e28157207a249c36b85f10aa1055e0ab84010a76082489b8dd91dae050c79a41578a8614ec10483c51ede15cc0ff853f0b0a077c1d59039207a37647d789270dae17c4022903f242e3a340ab855b2086468412243aba07237641d5902a880310042a1853b1ede077c2b98209078a14fc81e89270dae17c4104853b0aa337642c1853f0a76150c10483c51ede15cc0ff81df1f5e011481f8cd3049e309c481905c880316148b891370a7e160c2c2851308020fa49b490c115f6148c245816a8803160c29f853b080215dc2a844018cc60c7c2008ad28aef14ec69745518b0a145428985508ae714ec7ed4551a6d243049c5845c8a9714fc2a0814c8a77160c29f85410b0a148c7a78be507a606ec9ba8181134a0cf45108c0f06b214ec35f86cb106e338c4848c028a770fa4049880710762fda280d031074e377a27ec5fd018e0ac2279c07d240113be39c830689d31e4436283b5123a23b44a944e3931a247c476895489a34cc43ea437b9b360e946cb430d9ffe37241d99002853f047c279848901fe03d41bd829f061a1adc32792f0897701c40a744b5a2ba371a258c747096a12c2217c5c3085e1884470854a896b1844169434f869e4102259c7c71de9017e02f84ce893f0ec482344738a3e144c236821888174ac489f43cd8a7640f21e2d19f1bb10de65e783d317d10d3e81a83a71bc50cee0dd8299a00a0f347104261867a0cec1da421f932a03d40e5cb4701ee258a0c2c379076905f653b80710792376a099c34f01a904be25984b5224a11ca08dc583188d040608d810082531e2c10f87ab0bf9046e0ea818482030d9437881010a460614280800316a643ac877921b05322f845ff84bb0c661224268811502fa036c06c81cb178e0ac42c0811a8203148c3788101030a04bc0018acf162a09ec1ab8a450bc62f1c0948bf282370f4c1c1849f20b504060018b150de20cf40018101143a000c8758bff03ae1eb413e83c48203000c1ab833d068a04cc3f2810117fe2fcc08d85e3081609f413082ff14dd0f1653780f10bf109961c183c504c913863dd885d109513761dd83b92659134e18b917c89930fc41f98e88897717743a444498aaa0fc422440878a4a021c64d421786c2085c7554355821e0d52256c1e10a4d12ae0f78a72894f31a416944a598e217742ed44a3a38a0ac2248c00f110d123629f936e889311241c443fda21a0ff2224c72b0e260eda0b5c16b23f509765558183155606ec49c83b515622abc6a2816f137623fc12e873f154e1eb440f8aa921d62a3a12ecaab10a21c5c55480ff1509096612e844904b2095478844499c92095c729425d9e0a3c8412e8e4a84a720ac129900d08964092129c4470891090e143834525a6085c129915306c2007c12144859bf6307438240e9a6560b0c0748cc488eb035c03887fe88d7125c5d84455941a08565088215137a282c9338a0e88a70bfc0e28374842b282c0c18d45122e27341ab827b141e29144fc8d110b7a276410a8660886b0cec0eb40fd8c0603f2217c5c30a9219b2212c38514d1108619192690b2d106e5f48d4515fd10661d29040881b0e144d944079fd63ee40f08f7c880b222445983af07433ecc7ef81e11ee501ce1d0807287ff0e842bc43fd87420ffa1f7c3a1080d0ede1d0840487170e841c5438987420e221c3c3a1070d022e1db808a80df01bc04543d387fa022a1e4c4910115))) (q (q (ReplayFast.packedGroup 6 0x34f40a183af092e040403981df030207ec79f8f2d19663c7c2248305060e10040f38f47050e05fc78782ad125646ac26082a901be08dc54d41fb9a7a0aac10d8fd30a56079c0fd8fa88437436c7f081e71f6904061d781430d3a1c4c079821b02023cea10dd01b07de0edc14c83f301b23a1a080c0f3092e060409d82cb05561a6488085f1008e436c8bd82e120b217942ac838902023fcc7cf83f3038639f4127810482030b2c69e83c903be138408083071f1a203c33f90790436009c60743c98d3217c48ac8fb4875f05240a18047005203cc8108f411ff2060486d8fc50aba079c03986990be244048ac838b05964622079c3af0a01026e0c380f30136025c34586df033d03ae36381a1188603ac2f943af875e377c82791f31e760f240a18edc87930ebc82790c526d20f246ef903d07d2127c249816a87930ebc69f8ddf209e158c9b490c5002240f424f83c907aa167c2fd84ea879334f426f845c875f0ebc6ef439987320e5c0099328875f0ecc81e43a99db60e9476a437b86f636621d1d05520860e9481b428181021ac213bd0431bca0e9c81b4269875a0e946cc41bf8d461a3c511829f180906e62fe8c0e833704ec5c6830282fb0c1c3ea830482331344182411797ba2c4450c88ed1595035e3768ef480af0f2402b811701b63a3a02bc11700ae021402d81190792035c0be803700fe077c0cd8e2b0102155c8da90488337037408b417d81ae0f2402b8fdd04aa045c02581b91ee210140be854d037e1b8c863872d260641120bec057022e46ec0424057822e0e6c08b805702fa14bc08c83c901ae1b147b8902d03c20fcc2ae8efd0e5905f608c83c901ae06e405c80570ac6157c1398e6d11822bf208cc3c92071045e02b81350e7e0eaa06bc057022e035c7d783af07463ecc39f8fac81af046406b83af00ae05f40cd856509d5066e04285890ae214ec801417d806a1bdc0cd40d78232035c0be819ba16602120bec1f900b2015c2b282010dee163441c8065006600d42a0818d093610f455f411980ae04d405184ea822f045c8598fb0822f015c04283ab0d8a40e47d890dd0aca080437b8f710b1a20e401988ad07d215440578e2b0e66066a02bc3c9090e0a040be80dd07da3a3c02b811707523ec42b2853b0d91015e1e4817d01ba38ac08c808100ad04660be80dd07da045c1d4802522820824364405782fa03741f683c900ae1574816405782fa03741f686c5022e0f240c08119205a015c1f98e2b0ef23bf416581df00ca04da08cc17d01ba0fb436282550792416c08c80e100ca077c6794119879205f406e83ed20b638e436282550096045c02b83a90302146409b8443059609dc0e183f70dc6418c35385f50ae602bc65c411787921cac81c40bf817e045c08c8268817f062434586850dce1abc0e1811d017d1cae0be80dd07da1b14243828107920ea47478e2b1e6e40b404083f30d623ec402c81f904024b8c37b8f71049e009401a8187000a038c76c46b187e6013412a87790186048c358872b04891bde02c91de82fb121c1d483ab02fa4da2243c3e70da603741d5936907510fb61d483e70502037c0be90f285030ea406d83ab02fa22c2092c2550102012c0928f6f0452240c620903d0bea40fa092c2551532081c01b822322820a0479a81250ded0ec681d8faf1d1a09541f643a9810a04d4189c05b0e1505f618983a90192158c2c783c90a7e150c24380dd02f90ea6875830507360ec2189c3c907521d243a790eb030603242b1900106260c0a1d4c74901922fec1bc83a886271d4427b83130f56177432090b906420c5c998820519d51d468fd90c08e9f03243a48d1323e608c23a4c55526d11cfe2b184ea8df742cc8dd820e8dcb2e7412a81e90dca1bec51c446788ce29fa39cc717181d1cde15580a886d30da460747238246047448c472198062234510470d8aaa0e62383c1350aaa04f465482b088e7003c3dc82b108e6037c0c5870688e7060c007936308e60ac4385d1b50bf911ce3dc9363056211cc8604523860e0c3209ec00f0306037c9b184930a4502262818183001e198c38580df007202dc00c815f011204f2385c2b1001e1ee40c58ca909261c1e23982c88e0b1ee40b146fd88261272022cfaf207e01146ec46f98a420d5220cc419206a0e9482946f59fb63f7c1d28fd88de70e9479c4419a0ca106482f409181ba036c04881468753035c81c408587520212362c6c51fb90f9e24883e7097e14122bcc181024d0eae1d585791bb60eac1d3902c8de31a1437181c2890f091c24343a98de20ebc1d446f1a0760e8c81746ef80023cd21d4c085075240aa080c10103da07846dd46dd80121f3a36dc49102be4212369c4f70bcd0ec67ff8dc90762400223cc47923d11b268008fff07463ff2362cfdb07463f62042d039205a0e948224003810a000a0d6c1ad00050f761ee80028d6f1e14001467fa13a000a113c227000512162428002894b1294001446b88d6000a33ece5d0005106e20d800280cf019c001415982b2000a33acdfb000510ee21d80028ce349ac001466d98e2000a00bc01700051986639800284b7096c00142318462000a329c6c90005194643280028bbf177c001464798ea000a320c651000518fe3d780028c7323d4001463390ea000a245c48b000518b646680028c43486400146199a8a) (ReplayFast.packedGroup 6 0x37406d85790016140c0c6831f05023bd42c7855f0cf20de21b5c3f301021de2140c2a90c8e0dac81786f51f663ce471682811d210dae1d286f51f5a07a453b431f8b76236a154c30503f5063624c808f01ce026c03f805909260744005818d0a7e1bd4249809b0932023c005807f00b20634946830f01ce14fc1178a5d07a6298a117c1ef074106360e880dd01b615e40c185ff1f1a0c3c11780971c5e08ac12e83d31571025e114818d04ba0ed404b8fb51e7640c43588e92845f38547f0818d87b60e320b2d2df00820974115822f1891039e065864d1e0217fa065c5fd113e17ea04dc00b011e124c24c82bb0136032c77a858f0abe19041bc40cb8932002c073802b0926140c04782bb0136032c183830506f24a742f291ab024a45d445680d9171a2402092ca4104fa09fc54040e78932124c04793690575026e38b88e1060e163c2b180ca8017002c38b831e8017023c04d849909260aec9b48181011e026c24c849303060aec005831f024a00447ff830501ce45d417090db00ba179406f8a77016e01c400e8c2911c9039e182812509323f6c28180e7094a179429f8543235603cc7b7801d00d208ac06c8647146504967ff81810016124c26c8305024a45d486d8139224e17940b2841f14ed049624c831f1fb6140c5c680e7253a1294971853f0a8606340798f6f003a0aa2005c50309261264005800705561d747ed831f0e2e04240738d2b253a049418292e3052624042528f6f003a14fc07982a9845628ca092d29d0165039e2498499096629dc603827700e236942258de681371264249808f03a2037406d857900ca0aa40c180e700fe153c8ce8025006e0c3c0c3903b06d617ec640812509360f340ac82f504ba0ed430c815501ea12cc0cf86d7070a026c1c48e9900a239421c4c0970ddd0e167198e011c7a112c603436b8552126481d836b0a7e476a1b5c49901ce01fc249857905520c7c38b903b0677126429f8ef50b1e470c6a588d5064605f2073c08f0926126402c80e7024b037406d85ff0bf6157c2c78543061e3f6c7148e8d1f5e00bc0f0812481cf0aa424c80db011e016418f8fff060a1c5c00380650a0640ec29f85f5094a039c19bc7271639074602d81d085530aa418fc3071ffd0aa62ba808f0bfe169c0208493063e0aa438b8337061e4cfc11c8a770e223ffa19bc4990aea023c2ff831f09260aa42d380410af23cd419b807f1fb601647d780110e2e0a5406e8c170a0629dc3328fff07aa0c143f982cb220644c48388804866f1c5c14a8025006e0c3c7ed88050dae3ffc2f88305059644c47d791b10bca29da18fc08f0aea124c24c82bb894617f2154c4990709023e249849908fe023c2c8818303020aec80c8307060a1c5c6078a210bca45d41548f3c85771094206811f26ba108c36787170d7212ec539408f89260c7c53982bb060e060c0c0868f03760cf46078a2106b24d145698c03011e075c13e8b18857712642c8849905760c3218fc4990b221c5c3838307057707ec156c05b0e190aa608f8c02847b3d847e49009095a3e8210dcdb5074e3eb20fdd003074a3ff20e8d0f3239e17f20d4c0290306043c021802b014a06a44ad8ed5074e36520d4c02901e60f641e9849d035243ac27b80430056029423f84df03a2174c9588541001e426410c84eb066e0c74302863b21ea17ec23e880b022a037c11e81fb076a08ac109cf6d074e36aa0fdc69727022d220e8d0eb029a2fa20d4c02900860c0c065cdc9074e3ff2052c02901e64dd41f490a3014a02ac701929b093a032c3f583031d8a3d840c2c22b0309032e01488ab0922127485183e901564a6c701906910da11f423285610bf607ec06581a90a2e207431b858f014e4a8401341a98ac2119424e87ab0282423420588d3253a233c0d4834e819700a44558491093a21b423e83e901b241a49ba90eb0cd218ec01380cb03a201a20fdc307060618ec3d540438052158c89b84eb0bf6485c06f818309be12742308043214641a405590b3253602b4183830311a243ac01340ad84161394205814d06a9010e014856309d617ec90b80df09be060c8628029093a11849b190e1001e0c7c22e83250c420de2015cdbf074e3f62014c029077e01f406e83e9060e17fc19d4029815a125c24c847f005206040c186a306d61a3c38184d506821a5c61887ff00861b0c36087010e3605fc93d8617054207b4015417f8a662852015c02b124e1b64200402983f605fc24c81831a2a17fc18383b91ffe17fc68a810f1d8a3ff4023802905324954199807383da3d82014c02907de1d04350807304fe256c0f1818483f734541838dc883531394293417f9a2a0c1c7e440ad893202b4080c183021d02b60bf8497030202b40d48100815b060c0564101820205fc24c81831a2a0aec183852b06a906a615581a91a2a0c1a056c4990202174c1b580ad1de104060fd800f0f7205fc24b849908fe060c3829099029a345418d861125620404181821b04260dac760421383060dac109421b840a08f427882b08427060c75886a30e061a3c2e68ac7045209ec6fb8b0d01b2205a080c1fb029a12643828181001e05fc24b81a905564a8c10983b902023b3a0fdc00f0f7205fc24c830703061c1491c8ecf0a560cca0bfc49900fa03740c183e9060e043c2d141019bbe40c4023802901e6)) (q (ReplayFast.packedGroup 6 0xa6c29280e90c4206442fd80fd0fae05b427c84a50b0e0c140c18619247618b406f8f25060a14d4182835505ee4ce43fc9301046e0a9a17bc709063d03a60b684f90bfe16042528587060a17ec2bd829b0306186491d862d0cca0c8418b832506a619dc17b849700520efc07480df0c0a137c26790e107ae02c40d984e5063e3cb47838f131df2069c726431f82e211544d585e312190bde27c85ff0b0212942c383050bf6060c2bd862d0a1608c417b83c305f3037479282990e1d0bde852858323f602a20b6c4f90bfe16042528587060a060c2bd862d0c320be4310921b06420c5c191823b016612a486b816d05ee08c48d1416d8b0e00a40b6919085f3186417c818101650be62ff857b053618dc22685fb0b0214940c880fd09f2060c2c3862d0c320bdc0149339030208ea17bc0db07850b1e51284f517d10abe78b8f1d18b6392a152c2a5021d0ab647385e68553102c68886fe853717fc2fd858111950a3e0ce90c907fd09a61ed8d86849f0c5c310422f894e19fa116c4190536063210fc1431dad04860908b79023a28520e8c1d11e6507ee79a8da1074e3cca0e5c1cb052a03e410f40e9a3f203a20e8c6f31e6906e61e783d102820e5401141af893217e20cbc4f7092e1412098c4910ad204c2012c025032e402c1d9900e832f0eb41d3901881c70dec0718ee1074e3b92071c37b04d20ecc76f403381c606040194127832e22ca019c033228200dc515800900ca00040938d6508c6116c37a84df21d606bc00581d109ee06e453b84cf255219fa0d7c12700ca3594875914126ee00dc0c1818d09ee28ac00481af066606e426792a90bfe19fc53941b98cc629da019c181024e01946b293771b4606340358115006643ac0c186f5000211fc607800f05d6053c1b788e30d6a13d48884033a28200cc01b8da3030201946b281270dea0fa42de90eb037229dc0e8c19725d607ea0dcc181024e01946b290eb228200cc1f485bd006e29dc0d7c8b325d607aa0cbc22f07420e947b6418d87523b5a071cda30561030661283b31a75026e6d08f3907663cd2012cdcd1b960e946e840018182126401280010e2e0c1c047c1fb1ffd000624c80c1004a00d404d80db092615e4000808f0a0e0f3c26283e901c601648ce92e10a8a06342fe82f501fa0b641b0889705ee187c183418d8a0612640608025006a023c00083e90a0e131404d80e300b2467497085450bae303a071c4990182009401a809b092615e4000808f0a0e0f3c1f4818108fe038c113852d0a8a455c073c0f10e41038e249809b0002023c01284990af2036c06080350a06038c07382b9196a0c3c37a822f14ed039e2f7877304bd038e01a85db037100d618282a91ffd009604d80db0932124c2bc8001011e0fa406081810a06164429f85f503c616f42c78ef5196a159433c830f04e600945f48c07070600d2012cbe914ee301c1c18024813700040478507098a0fa406085030926126415885910a7e17d40f185bd0b1e3bd42b2867917d229dc603838300e2026c6e58cc303624b82060c08f0926126465482ad01bd023e2498499011e037428193690a461c5c04b924b238a1e5204bd1c50bf9023e04b808e813f0abc21f4097812e000405880dd0302124c24c84d908fe16442fa855f10da163c89f88e1087e03c401581250c3229dc603827f111a270a015c02b1fb5026e5f48a77180e0e0c0388dad1b6e07846e0409780020364281849901ba02c41638493011e16442fd85bd0b72163c77a85650cf22fa453b8c0707061c9403887830039023e06e82b0806b39d47f383f51fc500964d581e1023e3c2a005c30703f500161ed822d04b900062498499011e002c04d857901b603740e8818d000e009401b8035061e061c04f80e7000237b41f98e21060e1c5c00292e30c322fa2002c499011e026c06e800b013e0004249857903a2063401a8e21060e1c5c06d8ded1c2a009401b830f030e039c707833b03c209544818e2e80031264047800b0136124c2bc80db01ba07440c68025006a00dc1878187013e039c0008f151c9e08a41f980051e1215740f08efc80031264047800b0136124c2bc80db01ba07440c68025006a00dc1878187013e039c5158007000231ac73982291cfe0c1c38b80970aca030490783d304b9025e24c808f0136002c06e849303a206340038025006a00dc187809f0af2036c0c380e7000239fc18387171ce6060c19d8247012d03062b2920f1571000624c818707e602040008ebb04521ac475a80058aca163c47088ad1571000604083f300a2038c00080050d0a1cf412786af0e52100c97180c1112a0f6c08f82451f6a3edc29f8ef481cf0e942fe82a907523ce437a8e2d1d220b2c07183f306d600147d9824f05e9027e249809b031a00dc1878035004a126404781d101ba036c2bc800b013e0ea40c386f5205e3ccc7458e270092038c98180810e99027e249809b031a00dc1878187006a009424c808f03a2037406d8579001606bc0738fd91e663a2c7138ed50092020407186830d0a3ff435286d70d5e0c1c04f829507a6065c13e80c281cf088c194853f01cd0a0614c825c835f1c5c1838ffc831b1264047809b0926074406d8579001606040c68717001e0c1c0d781fb061e238417c858f0abe3ff4264828f1e49063604d849900fe0164047849303a2) (ReplayFast.packedGroup 6 0x29dc6038113077a019c0d782bd09c9044e12991cd0bf1018e26c850500ae161c0438181007a0aac237805d02f63084893806317d229dc41080a907e6399c6c781e71ce102a67d18fcb03ce372a02ec25b0cf9010e12d81830302010c120867c8087096c33e80570b0e0c1c0438183007a0d34050834b0bf221dc1298c06807b157c3dc800f231e00f40b7822f029a42649418319062e0c6c18e805d0086044c095816902b211dc2cf80570ca2096c8c98587097a092c09d81cf0151044e021805d001e463c3dc803d21320c6c18b814d0abe08bc2a582190c06046c06380570b0e453491c826f02260f0a054c0a901de071a063c0290939010e02e800f231e1ee401e92830abe08bc0cb80c90aaa1c140639137236e010c69540c784da03742cb8ec480bb003c8c787b9007a426418e831706324a0c2af822f0a960c1c1818587041208140ff80f300ae056410c8163093a06a431d8f6f05fa44dc01581851dad00f6007918f0abe13ac0b6855f09d61ee40cb800f231e00e401e855f00ba13ac40c92af018e037c0c19362807b157c01e405d841200f686a82d1060d00e600780391532071201cc55f09d600f424b860109ee060c3dc8663211e00e41e185eb0722167c29b88332586103c23492ff015100e602e855f09d600f424b81810c02003c1058039237a037a01cc497030600e40549155026f4d8c89a9167026d01763dc855f09d600f424b81810c0213dc0c1800f231e198c16888eb0692189486a859f041620cc8de80df26c62c947bd8137015100f6007918f0cfe157c275800f231e00a40c0805d06fe150c197922f036e00f439b405d8306003c8c7855f09d600a40e2805d021e05220e2c00f231e044e06e80cc80bb003c8c7855f09d600a40ee805d00fa48fa02ec1810c02003c05482ab0276017408980de80bb1ee4331880b01b201748cd908f0a9e104c10584cf038a18520eec00f231e073e01c80cd8afe0a0201cc039019a02da0e3c0dd01b6188a08dc7b9049e4262089c0b726c6433a082c3bb077e126424b8029248a060c06d830f021e03ec199835a81f707ac185830881d3470c9048644810f021c07484f90c5a060c07d857b0b0e17d4183864121720d7418b81050226170431883dd09ca0d52089c4f90c5a021c0c180fb0b02161c183857b01d217d432090b9062e04142e9835d021e060408984df023618dc28d9289047904961fa8e8082470fc41fb8e8282370c5c27c84a502760a9c05480dd0841044e27c80fb0b0e03a42fa835d010e0c1c2c084a50c5a060c0878181032e141409d83bf07720db469583391b3a1122082c7b906cd03ee27c862d010e060c087818101d2186408d849701f6179409d8303058631340e3835502b60ccc17b8ea481f703ec04380e909f20c0c18382e7094a151c3fa40fb8236125c04380e901f601f42798735047503ee08d861909f218b407480870302060c2fe85e109be041424b8c1701f61d946a382b081f7043c0e383550666056c0898ea501f60bda08dc5fd0bc213e40c1808701d218b430c860104b631f409a90eb04a201f492283030df104161cf8105092e0f02082c61903ba021c1768375073e13e43168183021e060407481050276129429485b70a8a073c11b40878302049430c81230b0e01f408d82c3010e066485082b0810f048c03e811b010d0b0e03e85870c322264158411b89f2129417f811a810f03a409183fd094e049424b8619010e0a165648bdb142e23b45874087824a125c09d80e902460ff425385870bfa305c2d3804100fa13e40c1847f0c5a186433282f913ea21bc26f84cf056205c42048ef70eca16e412691fb0aee09e404390f5050a0d4c16142f9824a048c24b858700fa13f2161c2c1023e16144d742c188aa03dc48f42a789f2129490491c30c9a192c320412381d2048c30c8125092e13e40c18581085216ec0b8806b0b6e11fc3168191031e0c7a11fc5e50c420c149aa419183060a9a0b8c5fd056208ec9b18ef6824703a427c8125094a06442f084a7092e1864182813b1e4a048c7e489ed023e05c211dc4fd01bd064627c84a5060a060c09280e90c5a186432090b90bfa0c8418b857b077e129c84f8ceb058208ec60e80de824b03a4092819121de1f7c2f085f518f9064627c80e9024a16ec25283450b6218043168619047e427c3fd87450276161c2fa8191060a42e4161835301e23c947e4812313da4c7c0b8c17104fa2b8a091c123023a285a11fc4f901d204942dd84a50c8217d409a807d060a08fc32f8657205108fe80f86552049049627c850509b6142c30080e90b4e18b430c818105f2186427c85050302180426d848f063e0cf411f85e30ffe04940359096863f138c1da42f988aa0be44ca42a788aa169c30c82a705f32b045838235846a23b45d742a78c32253c4c488ed07690a6e13d8954846f149c1998eed1c8e3ba462d8ee281d303a427c865102db19fc01440e982da060427c85ff0b0212942c383050bf615ec14d81830c3248ec31680e900f60a4c89a80df09ca02ac01c90e101520d5424b84df0656460415f831d21e903a627c85ff0b0212942c383050af60a6c29281830c5a03a409d8869092e1fec20a85b5077a05268008dc902923b12074c4f90bfe16042528587060a15ec14d852501d21f5c11b83dd05f108de2ff85810af6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c02a81192166124402b803315f6073427b84570db635fc291830502fa0a8c1598181089e04b4192806108ba0a4c06f81b901620cb40948c0e83bb04640ee805703ef368c57d81df000242cc2488521060a05f40c081f103060c94193836508ba0f3c9c881338bfa303c3bf84e903be09f423340618592018409941f186c205f20eec1df039f015c0e6c001093904662b182c923e643141cd90b303be015c06f800123ca44fc57d816b0a7e150c00e84e5023206a20e4c67f181d05760ae80a70a9d071e06e8134832307c44408f5903e6215204cc0991b523d640f98f66813302646e881ef1b7902660f69246804b0b3c24b80248107060c1ac8191038e060c03180991302020c5e08b67095e06ea04cc35901fe20b44b38091095e02620e3c1bb0306021c1ac8191930e03fc5e1416d8ec20ffa0afc3c3075502460dd8bcf010e024402b81830302057c0b6819102ae04dc67d930f02c617ea09bc157010e155487584f90306015c2fa85dd0f561f5c3fd841506420c8c192860f0ba61b1c0e2847d09be04dc87a880b01bd071690b88792369064604390eb060a09b42b184610b1e1904310853f0a8646d44949363019905b65e781bb010e057c2aa90eb03060604048805702da17ec2f085dd0736061418280650b1e43fc8f1895b1d89061687584f902ae082410387ab0fae1fec20a8321062e11f43078869057e174a0b6c5a7069a14fc0208cfb02c7216c22c859b09be1db20afcbcf09f206ec0c08091010e015c30c806309be0004021857d02ae42e42ed86410bf60c5c191835302761c3c32591d70ba21824301843f02be07ec06e850882bf03c43b788b104b2272498f8af6812306ec5e7815f0c3219940438057030617f40c080910c422bec0b6806302c60004330808f05fe0d444178bcf0376021c02b816d00c6000427c815f0bfe06040b184a5057601e42a3830f0bfa305c048862101fa2bec0c1810b045a2cca0b6cbcf0376021c02b80910c422bec27c81830302305c2ff86190cca15543fd85bb0562097426f8191094243fc0c680f709c5024627c815f030217fc2d380410bfa305c043805706460d9433b816301221c2c22b801109be0f543b6409180ae00d423e82b1098a027c04841638ca61c3c0e8415f89f2199404380570bfe305c019815f0302368c09d82b11aca137c250415f89f212942f28547225503f62a280fc82b33f642238f14827f11942e5864081f305b409f80f902b205ec5f4415981f204fc0c08a0902b2263c19e815f02da11fc5ea85a11ef203dc3ff85e317d22f74361806b02b634442de87d1092e1c040798abb1682184495640f9827e03e4688816d010e058c24e90eb030606044c6833d038a2dc207cc16d010e058c24e90eb027e078c0c186190302043c18180f912d22db45488adf01ee061207cc0f912ba2cdc35489d681f303e44c4808308a903e62d280f9129a0ed40c2c27b1d71058e27c813f02da000410684a5030a0c0c2aa81810276058c79241858aaa04fc0c084f902da000410684a502760ff4043863f171a06140d0c001010e13e433280dd028e072406b86da830b07ec0b1c7cb140105660b1813f830605645f48087131a106c5d9833d06ae242c55c82d7030a09f45318661027e0ff45b88141034215540c081c597a6207c50341a182da11fc0c0849d17b6281c90f829f0c6a488c0788b3f050606841a29242830b106c1ab833d0bc60dcc5e987190aaa1b2c0c08bdb2646281a0acc18302b20604043816d030a127431f8717095e00240dbc303011d06160ad82610c3215548758731109e043c1818185175e25f45b2881f13ed06160c2898915661f1457c41859d8a03dc07c895c82b3056c0c18bb5131e2aec528816f0d7e1b0c50486cb0e8e4d745ee855517aa42441ef861105a62d0200cc4d7062100260bd80010aaa010c2be80090b5617ea004c31d02f61c5c33185030932000426c81590afa17ec177866b01ae133c954800900321f820bdccff0b7a0c742fd81590bfd05b602b808702da03245f4416d82da015c0438bdc82db060c0b68057010e096c504898f0f5a1684078867d17a905b602b808709f619445f4416383ee2fa20afc359141105266c88e8d074e3a2a06bc4150822127204fc4170df9018e24e8056808700f41a6855f09b2010c24c80010a06055c2f48063029208240ff816305fe027c9b480d7082210ac3258109869e193c13b40d7830207ec034870f1016036496f84ce813f04245c682ff040a08242af81570bd2060426c875d1902008c0b6815f069e193c13b80d70c9619dc3058411013e017a084c2ff0412060426c855f000e0734084875d02da10fc1a784110c9e192c13b416d82ae187c3d5835f0bba09220b1c0430002055c28181490606129410480630932060401e816303f6301c0b4c11f1449058e021849926d10526021849926d2058c021803d069a05241bf80dd019b091c066416380c6010c000803d069a2e340b18075040e037464080cc82c7010c0008499030605243b792170eba49cc43c4149893209b2031c03d069a010c24c8001226e055c281818102761294031826d01ba0a645e74063830204ec0c182ff048201741bc8ed680bb2d6407a89a88087010c031805d056e17e2089c4d9086e10e2031c25b0cfa018c02180570b0e021c26c8505007a) (ReplayFast.packedGroup 6 0x44438b89ff13c2242c0ca89d5136a17242c38c7c80db021c0648a190cf6120403589e10f4a08ba023c06b0012306404480e2804709840ad89708017267421a89208007000c005802302bd000e005802300060ac2012c703104e1a3a001c1df000601540e680010552002c01180250abe1f442c78515005609b4182830721d617cc61f8183265e2fec13f8475076900960ef800300aa073427b80f900e6002c011801d01460934436826d060a0b9c86d847c803b00ac00e8025074e079c7d64025802636b40f08db680270fc46f0400383be000423f800b0b22125c0098307060a00940c1808d09c2000c03685c50a7e45fc86c80a90faa0d8c607800f02a6011a054c0ed0a06124426786db02f2306a046c1df0b22004c183830500160b9c051930b05be3e4419688ab011a17942df408d8d02303a039c08d03be03442c880a9160202cc2e38073002502ce0ef8c1d0a8603442c8832f01522c040d9800b01be060400180b281a3150c0ef80010016008c02a82a91dea0422054c5a7011b077c1f480b1195501ce11c8711181d01b6455802300160ac401280030b8a077c0098307060a176c0e44025899a294c33a400383be004c18283610016008c0af849708fe0ac42708307050e41d400183e91956075406c82f109a607042a080e709dd000e0ef8013060e0c141b0800b09c20a1c83a802302be125c158850f092214fc85a80d122fe355400182fd06ee0094131811508fe011e381868f067e2b52012c00b0046077c0098305056214fc85a80d901a1004e0b580250016008c1eb80130152011c158832f00e601b404640a98016008c15880d5065e01cc7e4404786c235fc27284c304e2150c2b083308027002c00981ab02d6008c1eb80ef0152011c04640ef815205f40ae4013804a002c011850f03be03bc985832f0a7e4b8c00980070362052c0d4815e811b3f2c0468fcc83630a1c8f19347068e04320d5c00b0046077c6699105056105ae0058dc881ab077c6bf921109c9009600580230a1e05ac0128fd51b7a3f2c06a8fcc804b00946e580a903e607b4807832f1ec505ae00580230a1e077c1e180ef216a441401493750a82150c669935523c6332427291fb04d645aa077c00b00460ac2012c0ef02ba05f40b5802509fe2f620bec821089201b40298db282d7077c1978441029600fc224415d9baa07cc0f681e7204e3dac1978faa81df077c0778dd5203a07cc0f384c9204e329c7d540ef83be0fc40918dcd104207cc6539018811b02347ea40d5808e0f5c046400b8302002c0ef80d5039e03bc02a80db0bfa10a415c82f52456026406240c79a2218342de80c681df077c06a81cf004603bc1e081df03060354035800108fe04b63818101831e1a3a077c1df07ba164206ac0d50da501562bd858100a9035606a81df077e00042c881e3055203e40c1847f09ee01ac01180dd0fa20fa4283932f0a7e131477a847d022a053c35a86cb01de115423a891e81df0d6435e40d58016077c01186d3092e037406a8497006613dc1f48507006a1314875847d181e190c3ce40d583be0ae42fe8cb505ea049c37a40d184e60d842284061854a0b6a01dc491032d00de182813b00c1002e0ef8037004600ec00583c1060a125c0ea813b052e01860908f24806f077c005807702ba087404a807b06c20a3401b801f26dd00de005802300760f0424b803701320c3a02cc12d074100de06e81d306c20874005802300760fa4283824d0f3a131440480370d26188485b4037812a0a341e0849703be00048d890b101de0404664803704d603ec062403786c24bca005c1df004600ec03280570066073427b803703f20164053919d07d2141c262847d0ade46c440481eb058a002a01bc1df004600ec37a8127006e01fc1798217006900ee246803b01b609cc45b856506c209d201dc35f0a6216fa011c06100760344011850707d212fc1e883cf02d6179c1c98571071e15b42b485130922077c1dd84dd060a0c1c36a828704c6077c000847f181e171c06f81810d1e1c0c06a8ad5068625b4315416b80c200ec1f383bb092e13c2096c1e51f29034601d806101a20ee41f340d180c200ec1f4824d071e08ec28384bf0776179a01dc0dd007502661d081e503de3e5201dc061013200ec21482110bfd02660308023016200ec06e81df01a2125c3b28da7182a02641828307050e00040c080d92666119c13984d306c215a477b87c122b60b540b5820a81a300ec0e340558922015201dc0610ac612440ef803b00ab050483485af0b1500ee1dc853f0bed008e0ef8061037204b402a81df0a260e4c01d86e90ad2008c0d886310bfa0b4c18a402383be307428383d1098a169c5808307060a06ac40882e12396008a01dc6e907d219d4436803b07d60f440da81b300460a8c47280ef05c20c1202ac1df00c205f40dc812d00aa05042a383e90cea304c26681c7092e42940ee80d10466200a068c54707d200ec00988ab0d1203442a481df182619bc35b86310566082e24b847f148e10a4347870301ee1c820eec06103be06e4096817d0282151c1f488ab038e125c2a48c130cde19d41e884cd03ba08843188ca5085217b43ca41dd8a8e428a0bec49102f906e624885630a8605040bec3cf20d23074283412d83be04b424284bf0bcd04b603083bb092e0c02030c1df03ba)) (q (ReplayFast.packedGroup 6 0x386c02486591c3d00be02b80db005a0144057805300720ef4017804d8bfa09cc7ca8e730f023f8a017c05700fa03740168051015e014c0c1804d1eb214e41de85830aaa043c8bb8295018a00bc7ca8059218e154c0b640c59c36197470e402f805e01640ce40af8e9603b2029c0dd00a6197c715405381b6014c32f8e8e80a700e4029865f1f61014e04081e90dca195432f865b0aae411c826904b00364122028c65f2001013690582b3035e043a024c47122f100e632f9038805b015c1e0812f00ae0f7406d80dd00fa012401c8109005a389c6f683f30912044201ccffd1cfe01341f9844901f2401c01c81bb069a0a62024c057205a3a3c02683f3089203e482481bb007a0d34057402d80ae01f4084812f07ba036c0c1818100f601dc12d802d23ee03f4062810b01c20c1c15b804905a63a2c727809100a20f6c2248e93069a3a52024c049052a0adc029410b821a044c0854049809a01247994053810200bc0c386830d1a1cbc0298fd902b20fcc1c340538e7a1b5c0178229076e067c1f9853d206900b608480570306060412d867d005a014c09c8ea71daa111c1f981108273051479983f301f20baa029ce45028a393a016c1390276436c17082e901c20b2c310802d1d1639a474b8053088a11240a98e94805b02040a58fd91d763e547f2804d07e600b40c484450c7a09120a5c08102963eb476a90370312012c12a855b005a1bc20a5c3f306d603e41758eb4825f015c06d80dd030201dc03e903920563a347ed8e291ffe0134040810902b63b5c01681451e6a04e409d90db05d203841658faf0296062412a8685025d056e02b8fff01ba38a47ed80db1d1a40e41ee8183030201ec8fb80fd018a3cd4114844702220fdc81f803d069a301c1238087158d054e01e8c06829715742ac8fc0825f1b8c39481c307163eec2228fc0822303e45ec410980ae065c097830481fb30842aa90f081db46c4118876481cf15a485287870d3503561148c408167077c00185170b1d02761fa80f8811b00ec09a85830781022627c82fb236e19e2042c3d301f1006e2cc80fc802f023c1588085039a006c24e80dd0a0e0f440a383cf0306060426c847f03360bfc00b868f0d4603d41a08721085e19b40df4017810a073424e81810562006c06e850707a2051c0cd82ff0306089c0bd80d500ba005a00dc085056203740c1818101b61bd40e681df011e07f4101830f00360744044868f0e4600c47458e27010208a4017809d0d4a1aac2f886df037a4c0c7dc40898dea0ac4042849d01b603740e6808f03fa080c187801b03a2060423f806b01ce023417f8019006217f40238e270112047c1148c07001e2b2a00cc1bb00321a8a044c5ff0112047c059408d86061924090808d0bf9039e00d81d1010a0ac40e686f5011e07f41b8818101b60e8c0738655024200c481740e783060bfc2f2825f01ce047c603800f022d039e02381be8037021404781830302073423f82b100d60454610813b22f6053c0c682ff0bca1ad4365869501ea039c00d86a281cf053c35a86cb26ba2d3a06ac2b1010a127406e818122ae05ec6108c0702d20742018c08b07020ac406a80ed1a5e0e04045806300ae00040ab857d0bd2140c03780311dae10b40738faf02123dbc8fb8ffe8213018c02b802b0002077c08380f30bf6240c054825501b20522083c02b0bea40fc60d86e101b203be1148e28806303b4037808b0702018c02b85030306060406a8d2f005600040ab857d0bd2077c0a1826d03f608140ff813b1ede3ebc16584a505fe456437190c70062249c82080f30862202430d805c81db03540458dd881cf018c02b800103fe09b206ac3a7011603540458063070202a407c80d907e60522071c3a701ab004c07c40d19e1a050c75b408b81f203442fe80db0115034606d838300c6015c1c08181011617fc047800103fa02cc38b82ff180e066c1fe81a1011902ce18180b3180e186433082848167056c25785b7022e0d7c269861b0ce1022e031805701ba060c0008201015203e4004808a815317d41f4804281170e0c139808b0e4e2c3a045c3f107e63a52044c047010e060c0318723122212bc48f401b80d6011c011847f0306246448a801b0d6a1aec07c873b0e2a0e0c1e982650caa022a023c023008e13e404381cd00c60ff40448193041a129409d80a9016606840cd8f248167011c04380630112064c27c8023039a083425280a90276194c0fd40a9955a285a044c047010e0cf40118073011217d48e2808d036e008c023833d0112023404380730bea018c23f84af01220aec26b806b0622277a046c087238a01cc2fa85a7008207341fe84df00c61c5c04682a70c4e106405482ff011d02a664c80a38c9e0e8a046c08709f219941a2851b0516035c99586770345022603985a70082021c0e683fd09be018c27c816108fe17f432085db2172055c8eb864b04f20c5c191879f01ae482430183cb012210fc26b80f102ce1b0c35c808920fe024c083408981e20c0c0508151073a01ac1364073810e018c2fd80430bfd011e5128a19067a008c023849908aa371c24086c309622782023c15b138a0584011847f00c61c5c0bd89e113fe03d448584d713aa011c188402380ae021c5128057010e060c011892080db161c0b840238ca212fc064815b010e008c4e2806d08aa) (ReplayFast.packedGroup 6 0xe6c07c801b2016048c80e401b899204948094015802e00bc00f84f9006614fc2fa801b2172190418b83231dea081c01a8015054d00d600b80330a7e00b401785f50c82169c0208162806700bc0c08183002e007c2fd855f0bba0e6c9b780730aaa43ac0c28065060a163c87f8ec523c6072a00dc017005e036c1cd801f005a14fc2fa85af10b6073404582092026402c04e8e80802f00bc2ff801f006a151402580170aaa31bc00f802d006a012c37a808f0d0e00bc2fe85ff0b4e010401b866b03b6049c2de800f002e155428184df01b603740c181810036151460b80f9094243fc0c6803303a211f406b835f0c5e21ec01c811d00a60bfc0288a5e80a7014c07b8ae1046a2a4a029c3b504f6252201cc21501ee2482019c03308b635940a382e105ba017a01bc01f005a00d402580170aaa140c0c18181011e00bc2ff85fd0036151423f806b0ba618a485d80d7031a11f408a8033029e0bfc35a86cb01f200dc31083530d7a0b0201bc14f0d6a1b2c0c0804d09ea214c0ba4035805e17f400f8035236e007c20c4035803e00b401a91b9006e06048bd80a2806f00b400f91b9011d00d6017801f005a00dc0e780010306012c01a808f0dea43ac18382d3007229dc04880f907a6014c0fc8f6f03de40ea029c6f5207607a47d7404b803e0c4c0174037805e17f400f803700960b4c33881b7002e023c3e681fd035a159c0d2404b806e00bc00f804b011e1bd40c181fd040600e406e80db012203e4028c3d31ede0ec4714404b803e155400b4049809a047c6034039805e0ae499785ff0b72124460b801f005a11fc035849d09ee0b34262847d0ff626a43ff8bfa806f01d401785fd003e46d2017c02f03be060c016800100d6012400f802d0eaa00bc0ef8591039e13dc3dc80dd006e016c3b1845700fe153c0fb86dc806f00bc0ef801f001e1d542c88035011e1bd4183867f05a60d2453c933f0a8a1874093800321f61302017c01f005a11fc0358037027e303c007802f0306012a017c01f006e04fc60781811446003c2e5802f00f21bdc2aa80db0e2e060c13986a30d1e045c1ac80fe806f00bc03a8037003e00b423f806b030601240078039011e0224025cbf904c21ffc4d3404988fe26940c78bf6807300b400f849d001e00e455f8bf921d6022418186f5069209ec3198b048073060c007801f005a11fc03582610ffe269c875808906061bd41a48633044900de00f85550e1a005a017c02d0002060c23f806b14ca24bc539800f04c21ffa00fc0dd005e00b41dd8499092e0efc03d807700fa153c02480870bfe036c01b8507018e0ae41e88a77251a0254001830f052207bc00f80fa806f00b41df80490bfe17f40438037092e01ec03e8091001e4a3401c830f045e15ac0254049805a060c24c849708fe01ac09640378302012401b806b005a11fc24b8499030604b4043836f06e201443ff80470e862fba028c087030601f44d4800f045e109c1da85c908650126016803980fa0c1c082403780fa3f241838295005a0efc01b8c170bfa021c7e4803900ee153c01783bb092e01ec03e80db060a0a1c00f8663001e0b4c1a482d503b64a3415b854d1eb2012429c9103051d007e1828a77180e013408f805105ca0b8400f804880a30abc78c404d83022892024cf59116a22cc0f28c5b1f2d00de0168fc900720f5c03b854f092e0efc03e84b908da0c1c0c080db006e01242e78c0f14e6483c388823900b23d62024c02d00fa0c1c0c1846d0932003c1a482d50b3a20c42744039805e00b41df807d0bfe00a433f80391fb638541ed8fe080730a6401c804907b6196c820868709563dba024c0490d0e196c82b40499eea091c0f78229146100e632d8e310d0e12ac703402f805a0efc06e8fdf005e0fa42ff81bb20761a7c827402f80ee03742a7802f005a0eec24b83bf00f601f406d8307060a0b2c143804d07ae00e4331800f05a60d2494685450c3a18e402491b105ca0b6426385fd08da0762024c30f01b601f41d0903b146a08a471a8def1c220fcc89e4039809a00b4017807d060e0c14143818300ee03742a783bb0932125c1df807b08fe01ac02480870bfa301c53b8039048644541d0801f05c60b842c9403980fa29dc60383d7060a036c03d928d01d20c3c0f0859305ca40ec2038e111cde0fcc01c404d805e01f40168305030601dc06e854f0932125c1df807b08fe01ac02680910a0e131426583d1012a012404385fd0b720ae453b81b300060c3c8a6809906c2099c030404d805e01f40168305060e060c24c8497077e01ec23f806b001e0d249468639061e01340808bf8809b0b4c30e85fd1a220b64025c09914bd01261b889a50ffe2fda017c02d077e400a016c057005a0ef40179003005e015c01683bd1fbe015c06e802d005e0ef4716805700fa01dc06e80db005a02bc01783bd00923a447d9808100960954026803907b60fd4827905101ce15a42c180870192220c183830514ee090c99f83a0809b00bc02b802d077a036c74886b307ea4144046858308d60242024c057005a00bc1de903a80730edc7488fb30e7a020402582550d5a030a017c05700fa01dc03d80dd01b600b402880af00a600e40c083bd005e0124026808d1fba3aec0a28f1508de14143dc809107b63f8425b85690b06039c0438883060a218c3f540498f66))) (q (q (ReplayFast.packedGroup 6 0x740108003002e172c00080390012036c09f802b06d209b4007820504262f9c0098e2704522b52004c01d0042000c00b85cb000200e406d813f00560da4136800f17ce2b5410280ef0011008600a80de803b02c400b800309d615942e5802c8007000c00bc017056100267b780131ed9000e00e80570012124c00185f50002005413681ff0056060c0ab847f004216c442d8031022a2fec1b89381135100c602b8003000215f400a826d03fe00242fa80210a36035c0ab85b110b6007401c81fb08fa18ec5c1811d0099007600480030bea000400a826d03fe003c01040098306015c031800900ae000c2fa801504da00e40c180310606176c00e403180c6060400185f50002005413681ff0afa055c2f482ff033604ec0fd8d9d006e1c3c01880d9120200b2018c0df0062015c03185a7008200e407c889d07a610b476b81431bcd00de01880030bea000400a826d03fe081401581df03c603e401680371f5e3dbc81f80d51c65000e000801504da07fc0ab80570bf6000c0318043030202a426c817b20d2036402282ff033604ec03485d8808b015c0c183030cda00760268c0708fe017444640038bf6015c2498003002a00ac02b867f014a00f2001c057092617ec00a826d005600e40c180010afa055c2f480030c32060487585dd0ff60c0c07c80eb0f564cbc06b847d022a04dc36d80b502920016002847f27020a6c1da400588aa02f45834003800215f40ab85e9002a09b410281ff0bf6000c079802b03be013400280d902920de41eb80f9017a0fcc7b681a7120601bc6db400581e600ac1f482470122001413483a71c4d000e00a8057092603cc0158039030600040ef847f1f5e3dbc1e2822b120609540a48bfb09be03641f4824702ca202c1da84cf081216a2000c057039a005400e80d9008a09b4182830721d6000433f80f307d229dc048807104d23762000c057002a01140e680030b2200042fa853f1dea163c13b85650042003c37f864f069d011600e8057000616442b192170f7e479200ec057002a137c0c180030b220734000801d0ac611848f2913f0a7e150c469804514ee1864875823f21420c1405640458232000a00ec057002a060c0018591039a0004015826d060a0c1c875801d0abe08bc53b8bfb06e211d44d4401d80ae073400a826d060a43ac06f80030b2203e42fd853f183a163c2b2802d003a003c53b400380ae073401c84df002a148c1588457061a0c148758003031617f42ff80df0ad2169c60e822f008229dc0c881f72549000e02b80150a460734186830521d60ac42308001181e11cc14e800314e900e62818056806b2fec25a8c5c806703446dc4021802a09b42fd853f0aaa00b400d80b901f200cc28385bd0b5e216c0268035004229dc2c7851f000500861a7802b03be08143d587cd06060a5401b80451ede0f14010403780263db401b821a80270e9c00940378056038c713903310fa375a01ac4f5098a0f2c136802b00ae140c23f86ff0ba60ad468981df08fa04540b986d10d9e1a4435c814f006a0e9c1fd8e271f5a21f47b640359f5e041c7b7403381f20054136802b0bf6169c020853f00ae140c26f801b113a00cc33185ad099e117c42d80d708b21eac182830703e20b4c15a801d14be0f4c81f91731f5d00ce00a826d005617ec2d380410a7e155402b850309be0244065847b238617441e98205069e17a42ca903f1f5e3dbc29e84cf08be095c22c81fb0a2209da016c0d90035008629e8c828037015c00a85030302037c00d85db0c822bec010802d00c604ec034826d0336029a016c0570c822bec00a850309be34c422c863707c213b41b482b08043015c320801515f64c3c332850309be008422c84cf0562306c2fd813e8043015c320801503062bec28185db00c6475c64c82b1027e0024010401b803603e45f3401b803600b453a8273005a303c00a8181144600dc3aa80570a06137c06f80350b4e21bc2d985c30082133c06b809f0282029c01983950e7e0e6410787170e6900ce1398032806b005406f8273006e02ac33f814d254600d41074037802a00bc01ac73f0067052405e8b1a805f015c09e8472805b006c02b80150a06137c0c0827301be17f42fd85a70a7e21bc020802d0afa17a426780d705de0922016ca770b7a00ca00dc01501be077c00d85fd025203e408c801c8037015c0ef8001002a060c0c08273181e16440998472802b01ac016847f003e00bc00b8575002a1ee4007816f11a62a6400d81cf000201942c7854d0a3e157c2b28d310306037406d821904e643fc2de80f9006600d412e826104fe3d6488188fd06e61c6438f871d0d961bac35c81f5029e0544027803909ea23b40bb80bb017d00d6016801f002a003c017801b002e1ee4469858f0abe15940e78d310306036c28f8001043216f407c803304e60f4c3938261161211d44ab403384e6297c1e987271485006e00b8015001e2a64017820901ba036c01a85f50035005600b803301ba00541048207006b0fa40664015802e00bc01985fb0abe005400f8a7701660244042801f005e005c01985fb0abe00b400a8a770166024406e858f115a150c000818300ca43fc24d8155076a03dc5fd4033805e005c2fa853f002a007c06d803314ee163c28f856501f2000c139809107a60cda019c0db005e005c2fa82090037) (ReplayFast.packedGroup 5 0x142de8087000e26a2006c0070306000401d868e800f003400880050b7a001c000803b030205fc3818f790d7e1b2c9ae8c04802300142de80070b86060c0c0800109f2180423f84970bae000a006c00d092200040cb833d009a301c024935d0c0e1b343608bfb09320ab2006c4910002065c27c80870bce12640044007800a000424c82890f3a007c3d24005800a17dc0008497093200a433f800700130cf40c0817f0e06371c35f86cb26ba300a003c001000a17dc24b81830d1d00160c18001000a12641f4936f0d6e003409a858700aa187c30180e50142122c9574005800222ac0028d1100521942002c0012146021c0c1932f000a301c02489a90c0e2fea002c03b0001000e0908024800300540c180030002015c0c08009000a005c39f80070026118409b8cfa800f000c00b8563072e015c2498003002e44dc004804d000a024400081570fc6158c26f81df218a42cc5f482c90022001c01f91fb07a6037c05b8d2b119200cc111820518823dbc1e280d31206010433980f2802f0014004805709be000c00b8c0f009a062c2fe85ff01be15a42d38fc70082026c08f8c07092619cc00180571f8e026c33380c11856146c592821e802f015c18680050006004c2308cfb21d6177c85081990389004e02b86530005001600480570006001400b86530025005e9b480028027000c04b8c0e800b002402b84df000600e4002830d0026303c0c585fd0bfe037c2b485a707c6010419a401380ae000c230845709be000401c86410bca18842b48303064a1bec96182b5019d001602b80030926002426f81810002055c39f856303c60b2407c90b3265e006c2ea85f520d20f941e580130c3243ac3eb8353265e000c1c08057000a11544e1891f13a609ec2f14005800a2a5c1be8ae6800b13d4874811d0da21b2c348871907f6001493d401380ae000c231846109260004013804d11a22fec5c1881f1351002602b84df0006000400480130fa234442de820d19fe21b40bd862f0bfe17ec8629369092a496c8a640138012198c02b84df000200e4009857d007a17ec2d385ad05de010406b84cf25ca015c0048013000215f406f803d0bf6169c02086630072137c17780d70f51004e0c5802e8013002402b80030e7e00046d190b315f620f410780130e6a0c0c01081a519520b2433884932561004e15a82d28013015c001873f001e002424e847308c20fa408d90b3026200b2004c05700061cfc00784930e0e1dbc1f491c50059000e000803900ae000c00b815709d6172c28f851d0aca002423680130cc61ee40078181038208640a6801b063a4b9421840138006005c09f8c0e8013)) (q (ReplayFast.packedGroup 4 0xac2005c011001a0d640008003010e060c0c089a9132e003c235848f076a2674446800b04fe09ec66e83c71262255c22984e6802300040018087001a0014008800f002e4d742d086cd15864cd45de401780060004008846b001e00540068359010e00140c18bc300272b2c9a2806d14d5004619e80150002000c043800d03022fec7bc85a10906207c35f8c07022a2e0c3658497032e1f6423c80f9058e18ec8738035163a02e41b086130b0204d2001c003030600043478497002218044d240118006060c009868e801300340028bb701061c5c5974003801a0d6419e8005030206ec26b801700061a8c07a88f726d630c460286c30cca13e4380801117da0024241848f0c2e1d4c3dc800f0206048400c82a108122b1c2ed863903da133c13d880b06360fe440b8b0c802f0cf400680010aaa065c3dc801321d62fdc40f8b80802700040cb87b9181d000e19e800d0006301408f86070e722fe2001c183030213e400880090c020d2423f8639000500463168000801b003400881810002008c24b8046801b00340c08a20801b06040068001002605fc24b86011445004e0088181000211ac02340118306060448e8183030200040438920801b000424c800d0c0206040118a22801b0604000849900462882003c1831351001600680010306) (q (ReplayFast.packedGroup 3 0x10ea002c003000e0054000800b08d6003c002841d001a0d6404381830022004c00440118006001c0058717001e00341ac8001010e00149ae80ff0d9a2cd499a8a8a800f002c26c80010006021c00680050022005c0038091032e29443c68c068023004400584d9001a0d640008003010e0014003809116b2065c6338c06802f0004001808715ad0046005855500060004043818313520014000800b0932003419e801726ba1eb40eb80910d9a03c412d84d70d8210ec9a780930021005e0018001010e301a008c00b0c3e136400084990a0a00540018087002229dc13e8b1d0b92146c8a94011800600042c38c9f00ce) (ReplayFast.packedGroup 1 0x30002002c24c800701f2096c235800f010e00340c18005076a267447687ad12ae03c409585c90a1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30334 : (runProg 6 (evenMask 217) (s30334,get4 s30334 0) p30334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h12 h28 h32 h34 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u56 := (R u64 (R u60 (R u32 Z3282 32) 60) 64)
  have u48 := (R u64 (R u60 (R u32 Z3283 32) 60) 64)
  have good : Claims4 f s30334 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u56 56),(R (R (R Z7690 u28 28) u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z1025,(R Z5286 u103 103),Z1025,Z1025⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5856 u48 48) u63 63),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),(R (R Z6922 u34 34) u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4567,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5429 u62 62),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u60 Z2245 60),Z6182,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3263,(R Z7119 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z495,(R (R Z4708 u48 48) u63 63),Z495,Z495⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5565 u63 63) u103 103),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2424 109),(R Z6460 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3566,Z7314,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5159,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1765,(R (R Z5703 u56 56) u62 62),Z1765,Z1765⟩,⟨Z2666,Z6680,Z2666,Z2666⟩,⟨Z3881,Z7536,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4347,(R Z7713 u28 28),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z5308 u56 56) u62 62),Z1091,Z1091⟩,⟨(R Z2158 u34 34),(R Z5986 u28 28),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2989,(R (R (R Z6982 u28 28) u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z275 72),(R Z4603 u48 48),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1333 u28 28),(R Z5469 u56 56),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6251 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3359,Z7154,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z521 12),(R Z5072 u63 63),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1489 93),(R Z5594 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R Z6510 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7339 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z920,(R (R Z5185 u48 48) u62 62),Z920,Z920⟩,⟨Z1818,(R Z5777 u62 62),Z1818,Z1818⟩,⟨(R u113 Z2720 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4163,(R (R (R Z7578 u28 28) u34 34) u98 98),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4399,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u1 Z89 1)⟩,⟨Z1140,(R Z5338 u62 62),Z1140,Z1140⟩,⟨(R Z2188 u98 98),Z6034,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3044,Z7039,Z3044,Z3044⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4648 u63 63) u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1355,(R Z5492 u62 62),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z6356 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R Z7233 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z564,(R Z5097 u48 48),Z564,Z564⟩,⟨(R u29 Z1506 29),(R (R Z5631 u63 63) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3696,Z7378,Z3696,Z3696⟩⟩,⟨⟨Z960,(R Z5218 u56 56),Z960,Z960⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5805 u62 62),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2776,(R Z6820 u88 88),Z2776,Z2776⟩,⟨Z4194,(R Z7610 u104 104),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4462 u62 62),Z7778,(R u65 Z127 65)⟩,⟨Z1170,(R Z5391 u103 103),Z1170,Z1170⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7089,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z406,(R Z4678 u56 56),Z406,Z406⟩,⟨Z1392,Z5525,Z1392,Z1392⟩,⟨(R u109 Z2360 109),(R (R Z6412 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z7259,Z3498,Z3498⟩⟩,⟨⟨Z671,(R Z5123 u56 56),Z671,Z671⟩,⟨(R u93 Z1590 93),(R Z5670 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R Z6606 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,(R (R (R Z7512 u28 28) u34 34) u98 98),Z3794,Z3794⟩⟩,⟨⟨Z990,(R Z5246 u63 63),Z990,Z990⟩,⟨(R Z1949 u34 34),(R (R (R Z5830 u48 48) u62 62) u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2818,(R (R Z6844 u34 34) u98 98),Z2818,Z2818⟩,⟨(R Z4236 u48 48),(R (R (R Z7647 u34 34) u88 88) u98 98),(R Z4236 u48 48),(R Z4236 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4310 u63 63),(R (R (R Z7694 u28 28) u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z1035,(R (R Z5291 u63 63) u103 103),Z1035,Z1035⟩,⟨Z2083,(R (R (R Z5864 u48 48) u56 56) u62 62),Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4576 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z5438 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6190 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3321,(R Z7124 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z505,(R (R Z4731 u62 62) u63 63),Z505,Z505⟩,⟨(R u29 Z1469 29),(R Z5571 u63 63),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),(R Z6470 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R (R Z7322 u34 34) u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,(R Z5759 u62 62),Z1788,Z1788⟩,⟨(R Z2675 u124 124),Z6734,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z4130,Z7548,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4362 u62 62),(R Z7721 u28 28),(R u1 Z37 1)⟩,⟨Z1107,Z5317,Z1107,Z1107⟩,⟨(R Z2162 u34 34),(R Z5998 u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2993 u124 124),(R (R (R Z6993 u34 34) u98 98) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4618 u63 63),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1342,Z5475,Z1342,Z1342⟩,⟨(R u45 Z2302 45),Z6260,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩,⟨⟨Z550,Z5078,Z550,Z550⟩,⟨(R u93 Z1493 93),(R Z5615 u62 62),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z6527 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R (R Z7345 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z924,(R (R Z5192 u62 62) u63 63),Z924,Z924⟩,⟨Z1826,(R (R Z5784 u56 56) u62 62),Z1826,Z1826⟩,⟨(R Z2757 u56 56),(R Z6795 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R Z4171 u48 48),(R Z7583 u28 28),(R Z4171 u48 48),(R Z4171 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4414 u62 62),(R (R Z7750 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R Z5347 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2199,(R Z6054 u88 88),Z2199,Z2199⟩,⟨(R Z3048 u124 124),Z7055,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4655 u48 48),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1359,(R Z5497 u62 62),Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R Z7240 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z580 12),Z5103,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),(R Z5637 u63 63),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3715,(R Z7489 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z969,Z5226,Z969,Z969⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5810 u48 48) u63 63),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2781,(R (R (R Z6829 u28 28) u34 34) u98 98),Z2781,Z2781⟩,⟨Z4202,(R (R (R (R Z7633 u28 28) u34 34) u88 88) u98 98),Z4202,Z4202⟩⟩⟩,⟨⟨⟨Z139,Z4487,Z139,Z139⟩,⟨Z1192,(R Z5404 u56 56),Z1192,Z1192⟩,⟨Z2230,(R (R Z6130 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7097 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4687 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R Z5531 u63 63),Z1396,Z1396⟩,⟨(R u109 Z2364 109),Z6422,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,(R Z7269 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z695 u16 16),(R Z5130 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5675 u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),(R Z6614 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3813,(R Z7517 u28 28),Z3813,Z3813⟩⟩,⟨⟨Z996,(R Z5253 u48 48),Z996,Z996⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z5837 u62 62) u63 63) u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2831,Z6852,Z2831,Z2831⟩,⟨(R Z4246 u62 62),(R Z7653 u88 88),(R Z4246 u62 62),(R Z4246 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4322,(R Z7700 u28 28),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R Z5297 u63 63),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2115 109),Z5927,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨Z244,(R Z4587 u63 63),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z5446 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6198,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3335,(R (R Z7131 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z509 u76 76),Z5061,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5576 u63 63),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R Z6482 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7328,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5173 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R Z5766 u62 62) u103 103),Z1800,Z1800⟩,⟨(R Z2679 u124 124),(R (R Z6738 u34 34) u98 98),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z4138,Z7562,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4382,(R (R Z7736 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1116,(R Z5323 u56 56),Z1116,Z1116⟩,⟨Z2174,Z6006,Z2174,Z2174⟩,⟨(R Z2998 u124 124),(R (R Z6998 u34 34) u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4626 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1346,(R Z5480 u63 63),Z1346,Z1346⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,Z7210,Z3385,Z3385⟩⟩,⟨⟨Z556,(R Z5087 u63 63),Z556,Z556⟩,⟨(R u93 Z1497 93),(R Z5620 u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3656,(R Z7351 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z931,(R Z5203 u48 48),Z931,Z931⟩,⟨Z1836,(R (R Z5792 u56 56) u103 103),Z1836,Z1836⟩,⟨Z2764,(R Z6806 u88 88),Z2764,Z2764⟩,⟨(R Z4176 u56 56),(R (R Z7590 u34 34) u98 98),(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4434,(R (R Z7755 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z1149,Z5373,Z1149,Z1149⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R u60 Z3054 60),(R Z7060 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z340,(R Z4660 u56 56),Z340,Z340⟩,⟨Z1380,(R (R Z5502 u48 48) u63 63),Z1380,Z1380⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨Z3464,(R Z7244 u28 28),Z3464,Z3464⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5110 u48 48),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1552 u96 96),(R (R Z5643 u48 48) u56 56),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3722,Z7494,Z3722,Z3722⟩⟩,⟨⟨Z979,(R Z5231 u56 56),Z979,Z979⟩,⟨(R u109 Z1906 109),(R (R Z5819 u56 56) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R Z6833 u28 28),Z2785,Z2785⟩,⟨Z4218,(R (R Z7637 u28 28) u88 88),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4495 u48 48),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1196 u88 88),(R (R Z5411 u48 48) u63 63),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,(R Z6138 u104 104),Z2235,Z2235⟩,⟨(R Z3207 u128 128),(R (R Z7107 u28 28) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4694 u48 48) u56 56),Z459,Z459⟩,⟨Z1406,(R Z5547 u56 56),Z1406,Z1406⟩,⟨(R u45 Z2393 45),Z6438,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3536,Z7284,Z3536,Z3536⟩⟩,⟨⟨(R Z745 u16 16),Z5150,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5685 u62 62) u103 103),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u113 Z2617 113),(R Z6624 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3847,(R (R Z7524 u34 34) u98 98),Z3847,Z3847⟩⟩,⟨⟨Z1005,(R Z5273 u56 56),Z1005,Z1005⟩,⟨Z1983,(R (R Z5843 u48 48) u56 56),Z1983,Z1983⟩,⟨(R Z2838 u103 103),(R Z6905 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨(R Z4252 u63 63),(R (R Z7661 u88 88) u104 104),(R Z4252 u63 63),(R Z4252 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4338 u103 103),(R (R Z7706 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z5302 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2971 u62 62),(R (R Z6974 u88 88) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z264,Z4595,Z264,Z264⟩,⟨Z1316,Z5464,Z1316,Z1316⟩,⟨Z2279,Z6218,Z2279,Z2279⟩,⟨Z3351,(R Z7137 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z515 12),Z5067,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1485 93),(R (R Z5582 u56 56) u62 62),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z6496 u28 28) u34 34) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R (R Z7335 u88 88) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z905,(R Z5178 u48 48),Z905,Z905⟩,⟨(R Z1813 u103 103),(R Z5772 u62 62),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6756 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4151,(R (R Z7570 u88 88) u104 104),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u103 103),(R (R (R Z7741 u34 34) u98 98) u104 104),(R u65 Z66 65)⟩,⟨Z1128,Z5331,Z1128,Z1128⟩,⟨(R Z2184 u98 98),Z6020,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3038,(R Z7009 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z300,(R (R Z4636 u56 56) u103 103),Z300,Z300⟩,⟨Z1350,(R (R Z5486 u62 62) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6286,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,(R (R Z7227 u28 28) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z560 u76 76),Z5093,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5626 u103 103),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u49 Z2526 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,(R (R Z7356 u34 34) u98 98),Z3680,Z3680⟩⟩,⟨⟨Z936,Z5212,Z936,Z936⟩,⟨Z1852,(R Z5797 u48 48),Z1852,Z1852⟩,⟨Z2772,(R Z6810 u104 104),Z2772,Z2772⟩,⟨(R Z4186 u63 63),Z7599,(R Z4186 u63 63),(R Z4186 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4450 u48 48),(R (R Z7761 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1158,(R Z5380 u62 62),Z1158,Z1158⟩,⟨Z2218,Z6086,Z2218,Z2218⟩,⟨(R u60 Z3060 60),(R Z7084 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4670 u63 63),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1385 u28 28),Z5511,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2356 109),(R Z6404 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R (R Z7250 u34 34) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5117,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5652 u62 62) u63 63),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3756,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3756,Z3756⟩⟩,⟨⟨Z985,Z5240,Z985,Z985⟩,⟨Z1938,(R (R Z5824 u56 56) u103 103),Z1938,Z1938⟩,⟨Z2806,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2806,Z2806⟩,⟨Z4227,(R (R (R Z7643 u34 34) u88 88) u98 98),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4555,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1200,Z5422,Z1200,Z1200⟩,⟨Z2239,Z6150,Z2239,Z2239⟩,⟨(R Z3258 u128 128),(R Z7111 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4703 u48 48) u62 62),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1410,(R Z5559 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2411 109),(R (R Z6451 u28 28) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3546,(R Z7309 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z755 80),(R Z5155 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5694 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u56 56),Z6648,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3861,(R (R Z7529 u34 34) u98 98),Z3861,Z3861⟩⟩,⟨⟨Z1018,Z5278,Z1018,Z1018⟩,⟨Z2001,(R (R Z5849 u56 56) u63 63),Z2001,Z2001⟩,⟨(R (R Z2889 u88 88) u104 104),Z6914,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z4280,(R Z7668 u88 88),Z4280,Z4280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4300 u56 56),(R (R (R Z7691 u28 28) u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z1029,(R (R Z5287 u48 48) u103 103),Z1029,Z1029⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R Z5858 u56 56) u62 62),(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨(R u113 Z2921 113),(R Z6947 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z218,(R Z4571 u48 48),Z218,Z218⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨(R u12 Z2246 12),(R Z6186 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,(R (R Z7120 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z502,(R (R Z4714 u56 56) u62 62),Z502,Z502⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5567 u48 48),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u80 Z2468 80),(R (R Z6462 u88 88) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3569,Z7315,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5160 u48 48),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1770,(R (R Z5707 u62 62) u63 63),Z1770,Z1770⟩,⟨Z2667,Z6694,Z2667,Z2667⟩,⟨Z4122,Z7537,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4350 u48 48),(R Z7714 u28 28),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5309 u56 56) u63 63),Z1095,Z1095⟩,⟨Z2159,(R (R Z5990 u34 34) u98 98),Z2159,Z2159⟩,⟨Z2990,(R Z6985 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z276 72),(R Z4604 u48 48),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1335,(R Z5471 u62 62),Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R (R Z6254 u34 34) u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3366,Z7155,Z3366,Z3366⟩⟩,⟨⟨(R u12 Z522 12),Z5073,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),Z5608,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R Z6511 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7341 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z921,(R (R Z5186 u48 48) u63 63),Z921,Z921⟩,⟨Z1823,(R Z5778 u63 63),Z1823,Z1823⟩,⟨(R u113 Z2726 113),Z6770,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4166,(R Z7579 u28 28),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4402 u48 48),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R Z5339 u63 63),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z3045,(R Z7042 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R Z323 u8 8),Z4650,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1356,(R Z5493 u63 63),Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R Z6358 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R Z7235 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z567 12),(R Z5098 u56 56),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),(R Z5633 u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3707,Z7380,Z3707,Z3707⟩⟩,⟨⟨Z962,(R Z5220 u62 62),Z962,Z962⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5806 u63 63),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2777,(R (R Z6821 u88 88) u104 104),Z2777,Z2777⟩,⟨Z4195,Z7612,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4466 u63 63),(R Z7799 u104 104),(R u65 Z128 65)⟩,⟨Z1172,(R (R Z5395 u62 62) u103 103),Z1172,Z1172⟩,⟨Z2224,(R Z6122 u88 88),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7093,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4679 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5526,Z1393,Z1393⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩,⟨⟨(R Z692 u16 16),(R Z5125 u62 62),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5671 u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),(R Z6608 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3799,(R Z7513 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z992,Z5248,Z992,Z992⟩,⟨Z1960,(R (R (R Z5831 u48 48) u63 63) u103 103),Z1960,Z1960⟩,⟨Z2820,(R (R Z6845 u34 34) u98 98),Z2820,Z2820⟩,⟨(R Z4238 u56 56),(R (R (R Z7648 u34 34) u88 88) u98 98),(R Z4238 u56 56),(R Z4238 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4312 u63 63),(R (R Z7697 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R Z5293 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5865 u48 48) u56 56) u63 63),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6952,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4583 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z5442 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2256 60),(R Z6191 u28 28),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3325,(R (R Z7128 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4732 u62 62) u63 63),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5572 u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2495 49),(R Z6472 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5168 u56 56) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R Z5760 u63 63),Z1789,Z1789⟩,⟨(R Z2676 u124 124),Z6735,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z4131,Z7550,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4366 u63 63),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z1108,Z5318,Z1108,Z1108⟩,⟨Z2165,(R Z6000 u104 104),Z2165,Z2165⟩,⟨(R Z2994 u124 124),(R (R Z6994 u34 34) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4619 u63 63),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1343,(R Z5476 u48 48),Z1343,Z1343⟩,⟨(R u45 Z2304 45),(R Z6262 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3378,Z7202,Z3378,Z3378⟩⟩,⟨⟨Z551,Z5079,Z551,Z551⟩,⟨(R u93 Z1494 93),(R Z5616 u63 63),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R Z7346 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z926,Z5193,Z926,Z926⟩,⟨Z1827,(R (R Z5785 u56 56) u63 63),Z1827,Z1827⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6796 u34 34) u98 98),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,⟨(R Z4172 u48 48),(R Z7584 u28 28),(R Z4172 u48 48),(R Z4172 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4416 u62 62),(R (R Z7751 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z1146,(R Z5350 u62 62),Z1146,Z1146⟩,⟨Z2209,(R Z6058 u28 28),Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7056 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4656 u48 48),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1360,(R Z5498 u63 63),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6374,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R Z7241 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5105,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1534 93),(R Z5638 u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2574 u98 98),(R Z6570 u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3716,(R Z7490 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z970,(R Z5227 u103 103),Z970,Z970⟩,⟨Z1871,(R (R Z5812 u56 56) u62 62),Z1871,Z1871⟩,⟨Z2782,(R Z6830 u28 28),Z2782,Z2782⟩,⟨Z4203,(R (R Z7634 u28 28) u88 88),Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨Z1193,(R Z5407 u63 63),Z1193,Z1193⟩,⟨Z2231,(R (R Z6132 u34 34) u98 98),Z2231,Z2231⟩,⟨Z3202,(R Z7099 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z446 65),(R Z4690 u63 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5544,Z1401,Z1401⟩,⟨(R u109 Z2365 109),Z6426,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z708 80),(R Z5133 u48 48),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1595 93),(R Z5676 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),(R Z6616 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,(R Z7518 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z999,(R Z5254 u56 56),Z999,Z999⟩,⟨(R Z1974 u104 104),(R Z5838 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2834 u103 103),Z6867,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4247 u62 62),(R Z7654 u88 88),(R Z4247 u62 62),(R Z4247 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4330,(R Z7701 u28 28),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R Z5298 u48 48),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2116 109),Z5966,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2950 60),(R (R Z6971 u28 28) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z247,(R Z4588 u63 63),Z247,Z247⟩,⟨Z1304,Z5447,Z1304,Z1304⟩,⟨Z2269,(R Z6202 u104 104),Z2269,Z2269⟩,⟨Z3337,(R (R Z7132 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z511 u76 76),Z5063,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1481 29),(R (R Z5577 u48 48) u56 56),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2506 113),(R Z6484 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,(R (R Z7332 u28 28) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z883,(R Z5174 u56 56),Z883,Z883⟩,⟨Z1801,(R (R Z5767 u63 63) u103 103),Z1801,Z1801⟩,⟨(R Z2680 u124 124),(R Z6753 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z4139,(R (R Z7567 u28 28) u88 88),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R (R Z7737 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1117,(R Z5325 u62 62),Z1117,Z1117⟩,⟨Z2175,Z6008,Z2175,Z2175⟩,⟨Z2999,(R Z7001 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z290,(R Z4627 u103 103),Z290,Z290⟩,⟨Z1347,(R Z5481 u103 103),Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3390,Z7212,Z3390,Z3390⟩⟩,⟨⟨Z557,Z5089,Z557,Z557⟩,⟨(R u93 Z1498 93),(R Z5623 u62 62),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,(R (R Z6542 u34 34) u98 98),Z2522,Z2522⟩,⟨Z3674,(R (R Z7353 u34 34) u98 98),Z3674,Z3674⟩⟩,⟨⟨Z932,(R Z5204 u56 56),Z932,Z932⟩,⟨Z1837,(R (R Z5794 u62 62) u103 103),Z1837,Z1837⟩,⟨Z2768,(R Z6807 u28 28),Z2768,Z2768⟩,⟨(R Z4182 u62 62),(R (R Z7591 u34 34) u98 98),(R Z4182 u62 62),(R Z4182 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4439 u103 103),(R (R Z7756 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1151,(R Z5374 u103 103),Z1151,Z1151⟩,⟨Z2213,(R Z6070 u104 104),Z2213,Z2213⟩,⟨(R u60 Z3055 60),Z7064,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z343,(R Z4666 u62 62),Z343,Z343⟩,⟨(R Z1381 u28 28),(R (R Z5504 u56 56) u62 62),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7245 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5111 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R (R Z5645 u48 48) u62 62),Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3724,Z7495,Z3724,Z3724⟩⟩,⟨⟨Z980,(R Z5233 u62 62),Z980,Z980⟩,⟨(R u109 Z1917 109),(R (R Z5821 u62 62) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,(R Z6834 u28 28),Z2786,Z2786⟩,⟨Z4219,(R (R Z7638 u28 28) u88 88),Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4506 u62 62),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1197 u88 88),(R (R Z5413 u56 56) u62 62),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2236,(R Z6140 u104 104),Z2236,Z2236⟩,⟨(R Z3208 u128 128),(R (R (R Z7108 u34 34) u88 88) u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4695 u48 48) u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1407,(R Z5549 u62 62),Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z6440,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,Z7290,Z3540,Z3540⟩⟩,⟨⟨(R Z746 u16 16),Z5151,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z5688 u48 48),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩,⟨Z2626,Z6636,Z2626,Z2626⟩,⟨Z3854,(R (R Z7525 u34 34) u98 98),Z3854,Z3854⟩⟩,⟨⟨Z1008,(R Z5275 u62 62),Z1008,Z1008⟩,⟨Z1984,(R (R Z5845 u48 48) u62 62),Z1984,Z1984⟩,⟨(R Z2839 u103 103),(R (R Z6907 u34 34) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4254,(R (R Z7662 u88 88) u104 104),Z4254,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R (R Z7707 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z5303 u48 48) u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2133,Z5980,Z2133,Z2133⟩,⟨Z2978,(R Z6975 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z267,Z4598,Z267,Z267⟩,⟨Z1327,(R Z5465 u103 103),Z1327,Z1327⟩,⟨(R (R Z2291 u76 76) u124 124),Z6238,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z516 12),(R Z5068 u48 48),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1486 93),(R (R Z5583 u56 56) u63 63),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z6498 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7336 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z906,(R Z5179 u56 56),Z906,Z906⟩,⟨(R Z1814 u103 103),(R Z5773 u63 63),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4155,(R Z7571 u88 88),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4394,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u65 Z67 65)⟩,⟨Z1131,(R Z5332 u103 103),Z1131,Z1131⟩,⟨Z2185,Z6022,Z2185,Z2185⟩,⟨Z3041,(R Z7011 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z315,(R (R Z4643 u62 62) u103 103),Z315,Z315⟩,⟨Z1351,(R (R Z5487 u63 63) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3436,(R (R (R Z7228 u34 34) u88 88) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R Z561 u76 76),(R Z5094 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5627 u48 48) u103 103),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u49 Z2529 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3684,(R (R Z7357 u34 34) u98 98),Z3684,Z3684⟩⟩,⟨⟨Z941,Z5213,Z941,Z941⟩,⟨Z1853,(R Z5798 u56 56),Z1853,Z1853⟩,⟨Z2773,Z6813,Z2773,Z2773⟩,⟨(R Z4187 u63 63),(R Z7605 u104 104),(R Z4187 u63 63),(R Z4187 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4451 u48 48),(R Z7769 u104 104),(R u65 Z118 65)⟩,⟨Z1160,(R Z5381 u63 63),Z1160,Z1160⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7085 u34 34) u98 98),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4671 u63 63),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1388,(R Z5516 u48 48),Z1388,Z1388⟩,⟨(R u109 Z2357 109),(R Z6406 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R (R Z7251 u34 34) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5118,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5664 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3763,(R Z7503 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z986,(R Z5242 u48 48),Z986,Z986⟩,⟨Z1940,(R (R Z5826 u62 62) u103 103),Z1940,Z1940⟩,⟨(R Z2810 u56 56),(R (R Z6841 u34 34) u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z4231,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4559 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u32 Z1203 32),(R Z5423 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨(R Z3259 u128 128),(R Z7112 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z478,(R (R Z4704 u48 48) u62 62),Z478,Z478⟩,⟨Z1411,(R Z5560 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2412 109),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3547,(R (R Z7310 u34 34) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z756 80),(R Z5156 u63 63),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5698 u48 48) u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,Z6658,Z2660,Z2660⟩,⟨Z3866,Z7532,Z3866,Z3866⟩⟩,⟨⟨Z1019,Z5279,Z1019,Z1019⟩,⟨Z2003,(R (R Z5852 u62 62) u63 63),Z2003,Z2003⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6918,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨Z4290,(R Z7669 u88 88),Z4290,Z4290⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u62 62),(R (R (R Z7692 u28 28) u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z5288 u56 56) u103 103),Z1030,Z1030⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R Z5859 u56 56) u63 63),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u113 Z2927 113),(R Z6948 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4572 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2250 60),(R Z6187 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3319,(R Z7121 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R Z4718 u56 56) u63 63),Z503,Z503⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5568 u56 56),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u80 Z2474 80),(R (R Z6464 u88 88) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3570,(R Z7320 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z5161 u56 56),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1782,(R Z5753 u103 103),Z1782,Z1782⟩,⟨Z2670,Z6704,Z2670,Z2670⟩,⟨Z4123,Z7546,Z4123,Z4123⟩⟩⟩,⟨⟨⟨Z35,(R Z4351 u48 48),(R Z7716 u28 28),Z35⟩,⟨Z1096,(R (R Z5312 u62 62) u63 63),Z1096,Z1096⟩,⟨(R Z2160 u34 34),(R (R Z5992 u34 34) u98 98),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2991,(R Z6987 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z277 72),(R Z4614 u62 62),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1336,(R Z5472 u63 63),Z1336,Z1336⟩,⟨(R u45 Z2298 45),(R (R Z6256 u34 34) u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,(R Z7177 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z524,Z5074,Z524,Z524⟩,⟨(R u93 Z1491 93),Z5610,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z6518 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R (R Z7343 u28 28) u34 34) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z922,(R (R Z5188 u56 56) u62 62),Z922,Z922⟩,⟨Z1824,(R (R Z5781 u48 48) u62 62),Z1824,Z1824⟩,⟨Z2731,(R Z6771 u104 104),Z2731,Z2731⟩,⟨Z4167,(R (R Z7580 u28 28) u104 104),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4403 u48 48),(R (R Z7748 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z5343,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨(R Z3046 u124 124),(R (R Z7043 u34 34) u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4651,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1357,(R Z5494 u48 48),Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R (R (R Z7238 u28 28) u34 34) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z569 12),(R Z5100 u62 62),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1531 93),(R Z5634 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,Z7385,Z3708,Z3708⟩⟩,⟨⟨Z967,(R Z5221 u63 63),Z967,Z967⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5807 u48 48) u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2778,(R Z6822 u88 88),Z2778,Z2778⟩,⟨Z4198,Z7613,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4467 u63 63),(R Z7805 u104 104),(R u65 Z129 65)⟩,⟨Z1174,(R Z5399 u56 56),Z1174,Z1174⟩,⟨Z2225,(R Z6126 u28 28),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7095 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4680 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5527 u48 48),Z1394,Z1394⟩,⟨(R u109 Z2362 109),Z6416,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R Z7266 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z693 u16 16),(R Z5126 u63 63),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5672 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),(R Z6610 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,(R Z7515 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z993,Z5249,Z993,Z993⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R (R Z5833 u56 56) u62 62) u103 103),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2822,(R (R Z6846 u34 34) u98 98),Z2822,Z2822⟩,⟨(R Z4239 u56 56),(R (R (R Z7650 u34 34) u88 88) u98 98),(R Z4239 u56 56),(R Z4239 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4314,(R Z7698 u28 28),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R Z5294 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z2096 45),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2939 113),Z6953,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4584 u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5444,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2257 12),(R (R Z6194 u34 34) u98 98),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3327,(R (R (R Z7129 u34 34) u98 98) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z507 u76 76),Z5057,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5573 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R Z6474 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3578,(R Z7324 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5170 u62 62) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1791,(R Z5762 u103 103),Z1791,Z1791⟩,⟨Z2677,(R Z6736 u88 88),Z2677,Z2677⟩,⟨Z4134,Z7553,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4368 u63 63),(R (R Z7734 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1111,(R Z5319 u103 103),Z1111,Z1111⟩,⟨Z2166,Z6002,Z2166,Z2166⟩,⟨(R Z2995 u124 124),(R (R Z6995 u34 34) u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4620 u63 63),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1344,(R Z5477 u56 56),Z1344,Z1344⟩,⟨(R u45 Z2306 45),Z6267,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R Z7203 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z554,Z5081,Z554,Z554⟩,⟨(R u93 Z1495 93),Z5618,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,(R Z7348 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z927,Z5194,Z927,Z927⟩,⟨Z1828,(R (R Z5788 u62 62) u63 63),Z1828,Z1828⟩,⟨Z2762,Z6797,Z2762,Z2762⟩,⟨(R Z4174 u56 56),(R (R Z7588 u34 34) u98 98),(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4418 u63 63),(R (R Z7752 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z5357,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2210,(R (R Z6062 u34 34) u98 98),Z2210,Z2210⟩,⟨(R Z3050 u124 124),(R Z7057 u28 28),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4658 u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1374,(R (R Z5499 u48 48) u56 56),Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R Z7242 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5107 u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),(R Z5639 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z6572 u104 104),Z2575,Z2575⟩,⟨Z3718,(R (R Z7491 u34 34) u98 98),Z3718,Z3718⟩⟩,⟨⟨Z971,Z5228,Z971,Z971⟩,⟨(R u45 Z1873 45),(R (R Z5813 u56 56) u63 63),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2783,(R (R Z6831 u28 28) u104 104),Z2783,Z2783⟩,⟨Z4206,(R (R (R Z7635 u28 28) u88 88) u104 104),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4491,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1194,(R (R Z5408 u48 48) u56 56),Z1194,Z1194⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨(R Z3205 u128 128),Z7100,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4691 u63 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5545,Z1402,Z1402⟩,⟨Z2381,Z6430,Z2381,Z2381⟩,⟨Z3528,Z7280,Z3528,Z3528⟩⟩,⟨⟨Z722,(R Z5134 u56 56),Z722,Z722⟩,⟨(R Z1604 u96 96),(R Z5680 u103 103),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2615 113),(R Z6620 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3824,(R (R Z7522 u34 34) u98 98),Z3824,Z3824⟩⟩,⟨⟨Z1001,(R Z5256 u62 62),Z1001,Z1001⟩,⟨(R Z1975 u98 98),(R Z5839 u56 56),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2836 u103 103),(R (R Z6891 u34 34) u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R Z4250 u63 63),(R Z7655 u88 88),(R Z4250 u63 63),(R Z4250 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,(R Z7703 u28 28),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R Z5299 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2961 60),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z255,(R Z4592 u103 103),Z255,Z255⟩,⟨Z1307,(R Z5449 u48 48),Z1307,Z1307⟩,⟨Z2270,Z6210,Z2270,Z2270⟩,⟨Z3339,(R (R Z7133 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z5579 u48 48) u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),(R Z6486 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z894,(R Z5176 u62 62),Z894,Z894⟩,⟨Z1811,(R Z5769 u48 48),Z1811,Z1811⟩,⟨Z2681,(R (R Z6754 u34 34) u98 98),Z2681,Z2681⟩,⟨Z4142,(R (R (R Z7568 u34 34) u88 88) u98 98),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4386,(R (R Z7738 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1119,(R Z5326 u63 63),Z1119,Z1119⟩,⟨Z2178,Z6014,Z2178,Z2178⟩,⟨(R u60 Z3009 60),Z7003,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z292,(R (R Z4631 u48 48) u103 103),Z292,Z292⟩,⟨Z1348,(R Z5482 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,(R (R Z7217 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z558,Z5090,Z558,Z558⟩,⟨(R u93 Z1499 93),(R Z5624 u63 63),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),(R (R Z6543 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R (R (R Z7354 u34 34) u98 98) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z933,(R Z5207 u63 63),Z933,Z933⟩,⟨Z1838,(R (R Z5795 u63 63) u103 103),Z1838,Z1838⟩,⟨Z2769,(R (R Z6808 u34 34) u98 98),Z2769,Z2769⟩,⟨(R Z4183 u62 62),(R (R Z7592 u34 34) u98 98),(R Z4183 u62 62),(R Z4183 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4442,(R (R Z7757 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1154,Z5376,Z1154,Z1154⟩,⟨Z2214,Z6078,Z2214,Z2214⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7082,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4667 u62 62),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1383 u28 28),(R (R Z5505 u56 56) u63 63),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2336 45),Z6394,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R (R Z7248 u34 34) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5113 u62 62),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z5646 u48 48) u63 63),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,Z7496,Z3733,Z3733⟩⟩,⟨⟨Z983,(R Z5234 u63 63),Z983,Z983⟩,⟨(R Z1920 u103 103),(R (R Z5822 u63 63) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z6835 u28 28),Z2787,Z2787⟩,⟨(R Z4223 u103 103),(R (R Z7639 u28 28) u88 88),(R Z4223 u103 103),(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4507 u62 62),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1198 u88 88),(R (R Z5414 u56 56) u63 63),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨Z3209,(R Z7109 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4696 u48 48) u56 56),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1408,(R Z5550 u63 63),Z1408,Z1408⟩,⟨(R u45 Z2397 45),(R (R Z6449 u28 28) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3542,Z7307,Z3542,Z3542⟩⟩,⟨⟨(R Z747 u16 16),(R Z5152 u48 48),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5689 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,Z6638,Z2628,Z2628⟩,⟨Z3858,(R (R Z7526 u34 34) u98 98),Z3858,Z3858⟩⟩,⟨⟨(R Z1014 u28 28),(R Z5276 u63 63),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1987,(R (R Z5846 u48 48) u63 63),Z1987,Z1987⟩,⟨Z2867,(R Z6909 u104 104),Z2867,Z2867⟩,⟨Z4258,(R (R Z7663 u88 88) u104 104),Z4258,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4343,(R (R Z7708 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z5305 u48 48) u62 62),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z5982 u88 88),Z2136,Z2136⟩,⟨Z2979,(R Z6979 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z268 u8 8),Z4599,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1328 u28 28),Z5466,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6242,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3353,(R Z7148 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z518 12),(R Z5069 u56 56),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1487 93),(R (R Z5586 u62 62) u63 63),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R Z7337 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z907,(R Z5182 u63 63),Z907,Z907⟩,⟨Z1815,(R Z5774 u48 48),Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z6766,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4159 u103 103),(R Z7572 u88 88),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4395,(R (R (R Z7743 u34 34) u98 98) u104 104),(R u65 Z69 65)⟩,⟨Z1138,(R Z5335 u48 48),Z1138,Z1138⟩,⟨(R Z2186 u98 98),Z6024,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3042,(R Z7014 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z320,(R (R Z4644 u62 62) u103 103),Z320,Z320⟩,⟨Z1353,(R Z5489 u48 48),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6352,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,(R (R Z7230 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z562 u76 76),Z5095,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5628 u56 56) u103 103),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u49 Z2531 49),(R (R Z6550 u34 34) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3689,(R Z7371 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z957,Z5215,Z957,Z957⟩,⟨Z1854,(R Z5801 u63 63),Z1854,Z1854⟩,⟨Z2774,(R (R Z6818 u28 28) u88 88),Z2774,Z2774⟩,⟨(R Z4188 u63 63),(R Z7606 u104 104),(R Z4188 u63 63),(R Z4188 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4452 u48 48),(R Z7771 u104 104),(R u65 Z125 65)⟩,⟨Z1167,(R Z5388 u62 62),Z1167,Z1167⟩,⟨Z2220,Z6106,Z2220,Z2220⟩,⟨(R u60 Z3066 60),Z7086,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4675 u48 48),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R u109 Z2358 109),(R Z6408 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,(R (R Z7252 u34 34) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5119 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5667 u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3774,(R Z7505 u88 88),Z3774,Z3774⟩⟩,⟨⟨Z988,(R Z5243 u56 56),Z988,Z988⟩,⟨(R Z1945 u34 34),(R (R Z5827 u63 63) u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2815,(R (R Z6842 u34 34) u98 98),Z2815,Z2815⟩,⟨(R Z4234 u48 48),(R (R (R Z7645 u34 34) u88 88) u98 98),(R Z4234 u48 48),(R Z4234 u48 48)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4560 u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u32 Z1206 32),(R Z5426 u48 48),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R Z3260 u128 128),(R Z7113 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z491,(R (R Z4706 u48 48) u63 63),Z491,Z491⟩,⟨Z1412,(R (R Z5562 u56 56) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2420 109),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3563,Z7311,Z3563,Z3563⟩⟩,⟨⟨Z776,(R Z5157 u103 103),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5700 u48 48) u62 62),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6666,Z2661,Z2661⟩,⟨Z3868,Z7533,Z3868,Z3868⟩⟩,⟨⟨Z1023,(R Z5281 u56 56),Z1023,Z1023⟩,⟨Z2031,(R (R Z5853 u48 48) u56 56),Z2031,Z2031⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6920 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨(R Z4294 u48 48),(R (R (R Z7688 u28 28) u34 34) u98 98),(R Z4294 u48 48),(R Z4294 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u62 62),(R (R (R Z7693 u28 28) u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z5290 u62 62) u103 103),Z1031,Z1031⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R Z5862 u62 62) u63 63),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R u113 Z2928 113),(R (R Z6949 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4575 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2251 12),(R Z6189 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3320,(R Z7123 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z504,(R (R Z4730 u62 62) u63 63),Z504,Z504⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5570 u62 62),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6466 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3572,(R Z7321 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5164 u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨Z2673,(R (R Z6721 u34 34) u98 98),Z2673,Z2673⟩,⟨Z4126,Z7547,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4352 u48 48),(R Z7719 u28 28),(R u1 Z36 1)⟩,⟨Z1101,Z5313,Z1101,Z1101⟩,⟨(R Z2161 u34 34),Z5994,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2992,(R (R Z6992 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z284 72),(R Z4615 u62 62),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨(R u45 Z2300 45),Z6258,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3373,(R (R Z7178 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z531,Z5075,Z531,Z531⟩,⟨(R u93 Z1492 93),(R Z5613 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z6520 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7344 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z923,(R (R Z5189 u56 56) u63 63),Z923,Z923⟩,⟨Z1825,(R (R Z5782 u48 48) u63 63),Z1825,Z1825⟩,⟨Z2734,(R Z6794 u88 88),Z2734,Z2734⟩,⟨(R Z4170 u48 48),(R Z7582 u28 28),(R Z4170 u48 48),(R Z4170 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4404 u48 48),(R (R Z7749 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z5345,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R Z3047 u124 124),Z7050,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4654 u48 48),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1358,(R Z5495 u56 56),Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R Z7239 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z574 12),(R Z5101 u63 63),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1532 93),(R Z5636 u62 62),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3710,Z7388,Z3710,Z3710⟩⟩,⟨⟨Z968,Z5225,Z968,Z968⟩,⟨(R Z1869 u104 104),(R (R Z5809 u48 48) u62 62),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2780,(R Z6823 u88 88),Z2780,Z2780⟩,⟨Z4199,Z7614,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4486,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z5401 u62 62),Z1187,Z1187⟩,⟨Z2229,(R Z6128 u28 28),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7096 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4686 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R Z5530 u62 62),Z1395,Z1395⟩,⟨(R u109 Z2363 109),(R Z6418 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,(R Z7267 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z694 u16 16),Z5129,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z5674,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),(R Z6612 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3811,(R Z7516 u28 28),Z3811,Z3811⟩⟩,⟨⟨Z995,(R Z5250 u103 103),Z995,Z995⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5834 u56 56) u63 63) u103 103),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2828,(R Z6848 u104 104),Z2828,Z2828⟩,⟨(R Z4240 u56 56),(R (R Z7652 u88 88) u104 104),(R Z4240 u56 56),(R Z4240 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4318,(R Z7699 u28 28),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R Z5296 u62 62),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R Z5871 u56 56) u62 62) u63 63),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R (R Z6961 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z239 65),(R Z4586 u63 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),Z5445,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6196 u34 34) u98 98),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3333,(R (R Z7130 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z508 u76 76),Z5058,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5575 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2498 49),(R Z6478 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3589,Z7327,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5171 u63 63) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R (R Z5764 u56 56) u103 103),Z1799,Z1799⟩,⟨(R Z2678 u124 124),(R Z6737 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z4135,Z7555,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4374,(R (R Z7735 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1114,(R Z5322 u48 48),Z1114,Z1114⟩,⟨Z2172,Z6004,Z2172,Z2172⟩,⟨(R Z2996 u124 124),(R (R Z6996 u34 34) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4623 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1345,(R Z5479 u62 62),Z1345,Z1345⟩,⟨(R u45 Z2307 45),Z6270,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3384,Z7206,Z3384,Z3384⟩⟩,⟨⟨Z555,(R Z5084 u56 56),Z555,Z555⟩,⟨(R u93 Z1496 93),Z5619,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2520 113),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3651,(R Z7349 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z930,Z5198,Z930,Z930⟩,⟨Z1835,(R Z5789 u103 103),Z1835,Z1835⟩,⟨Z2763,Z6801,Z2763,Z2763⟩,⟨(R Z4175 u56 56),(R (R (R Z7589 u34 34) u98 98) u104 104),(R Z4175 u56 56),(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4431,(R (R Z7754 u34 34) u98 98),(R u1 Z102 1)⟩,⟨Z1148,(R Z5358 u48 48),Z1148,Z1148⟩,⟨Z2211,(R (R Z6064 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7058 u34 34) u98 98),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4659 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1375,(R (R Z5501 u48 48) u62 62),Z1375,Z1375⟩,⟨(R u109 Z2328 109),Z6380,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z7243 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5108,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1536 93),(R Z5642 u63 63),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3719,Z7492,Z3719,Z3719⟩⟩,⟨⟨Z972,(R Z5230 u48 48),Z972,Z972⟩,⟨(R u109 Z1905 109),(R (R Z5816 u62 62) u63 63),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,(R Z6832 u28 28),Z2784,Z2784⟩,⟨Z4215,(R (R Z7636 u28 28) u88 88),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4494 u48 48),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1195 u88 88),(R (R Z5410 u48 48) u62 62),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2233,Z6136,Z2233,Z2233⟩,⟨(R Z3206 u128 128),Z7101,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z455,(R (R Z4693 u48 48) u56 56),Z455,Z455⟩,⟨Z1404,(R Z5546 u48 48),Z1404,Z1404⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨Z3531,Z7281,Z3531,Z3531⟩⟩,⟨⟨Z724,(R Z5137 u63 63),Z724,Z724⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5681 u103 103),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u113 Z2616 113),(R Z6622 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3830,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3830,Z3830⟩⟩,⟨⟨Z1002,(R Z5257 u63 63),Z1002,Z1002⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5842 u63 63),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2837 u103 103),Z6895,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨(R Z4251 u63 63),(R (R Z7660 u88 88) u104 104),(R Z4251 u63 63),(R Z4251 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4336,(R (R Z7705 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z5301 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z5976,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R Z6973 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z256,Z4594,Z256,Z256⟩,⟨Z1315,(R Z5452 u62 62),Z1315,Z1315⟩,⟨Z2273,Z6212,Z2273,Z2273⟩,⟨Z3341,(R (R Z7135 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z513 12),Z5066,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1484 93),(R (R Z5580 u48 48) u63 63),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6494 u28 28) u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7334 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z904,(R Z5177 u63 63),Z904,Z904⟩,⟨(R Z1812 u103 103),(R Z5770 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),Z6755,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4143,(R Z7569 u88 88),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u103 103),(R (R Z7739 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1127,Z5330,Z1127,Z1127⟩,⟨(R Z2183 u98 98),Z6016,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3037,Z7004,Z3037,Z3037⟩⟩,⟨⟨Z298,(R (R Z4632 u48 48) u103 103),Z298,Z298⟩,⟨Z1349,(R (R Z5483 u48 48) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6282,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,(R Z7219 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z559 u76 76),Z5092,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R Z5625 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3679,(R (R Z7355 u34 34) u98 98),Z3679,Z3679⟩⟩,⟨⟨Z934,Z5208,Z934,Z934⟩,⟨Z1843,Z5796,Z1843,Z1843⟩,⟨Z2771,Z6809,Z2771,Z2771⟩,⟨(R Z4184 u62 62),(R (R Z7595 u34 34) u98 98),(R Z4184 u62 62),(R Z4184 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4446,(R (R Z7760 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1155,(R Z5377 u48 48),Z1155,Z1155⟩,⟨Z2217,Z6082,Z2217,Z2217⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7083 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4668 u62 62),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1384 u28 28),(R (R Z5508 u62 62) u63 63),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2338 45),(R Z6402 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R (R (R Z7249 u34 34) u98 98) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5114 u63 63),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z5649 u56 56) u63 63),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3741,(R (R Z7501 u28 28) u88 88),Z3741,Z3741⟩⟩,⟨⟨Z984,(R Z5239 u103 103),Z984,Z984⟩,⟨Z1924,(R (R Z5823 u48 48) u103 103),Z1924,Z1924⟩,⟨Z2803,(R (R Z6839 u34 34) u98 98),Z2803,Z2803⟩,⟨Z4226,(R (R Z7641 u28 28) u88 88),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4510 u63 63),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1199 u88 88),(R (R Z5417 u62 62) u63 63),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨Z3255,(R (R Z7110 u88 88) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4702 u48 48) u62 62),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1409,Z5553,Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,(R Z7308 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z748 u16 16),(R Z5153 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5693 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2648 60),Z6644,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3860,(R (R Z7527 u34 34) u98 98),Z3860,Z3860⟩⟩,⟨⟨Z1017,(R Z5277 u103 103),Z1017,Z1017⟩,⟨Z1996,(R (R Z5848 u56 56) u62 62),Z1996,Z1996⟩,⟨(R (R Z2888 u88 88) u128 128),Z6912,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z4278,(R Z7667 u88 88),Z4278,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4346,(R Z7712 u28 28),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5306 u48 48) u63 63),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2157 u34 34),(R Z5984 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2982,(R Z6980 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z270 u8 8),(R Z4602 u48 48),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1330 u28 28),Z5467,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6246 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3357,Z7152,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z519 12),(R Z5071 u62 62),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),(R Z5593 u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R Z7338 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z908,(R (R Z5183 u48 48) u56 56),Z908,Z908⟩,⟨(R Z1817 u103 103),(R Z5775 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),(R Z6768 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4162,(R Z7573 u88 88),Z4162,Z4162⟩⟩⟩,⟨⟨⟨Z88,Z4398,(R (R (R Z7744 u34 34) u98 98) u104 104),Z88⟩,⟨Z1139,(R Z5336 u56 56),Z1139,Z1139⟩,⟨(R Z2187 u98 98),Z6030,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3043,Z7017,Z3043,Z3043⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4647 u63 63) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1354,(R Z5490 u56 56),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6354 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R Z7231 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z563 u76 76),Z5096,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z5630 u62 62) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3691,(R Z7372 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z959,(R Z5217 u48 48),Z959,Z959⟩,⟨Z1864,(R Z5803 u56 56),Z1864,Z1864⟩,⟨Z2775,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2775,Z2775⟩,⟨Z4190,(R Z7608 u104 104),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4454 u56 56),(R Z7773 u104 104),(R u65 Z126 65)⟩,⟨Z1169,(R Z5389 u63 63),Z1169,Z1169⟩,⟨Z2222,Z6114,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7088,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4676 u48 48),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1391,(R Z5524 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2359 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,(R Z7257 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5122 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5668 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R Z6604 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3793,(R Z7506 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z989,(R Z5245 u62 62),Z989,Z989⟩,⟨(R Z1946 u34 34),(R (R (R Z5828 u48 48) u56 56) u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2817,(R (R Z6843 u34 34) u98 98),Z2817,Z2817⟩,⟨(R Z4235 u48 48),(R (R (R Z7646 u34 34) u88 88) u98 98),(R Z4235 u48 48),(R Z4235 u48 48)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4563,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u32 Z1212 32),(R Z5427 u56 56),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R (R (R Z7118 u28 28) u34 34) u98 98),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z492,(R (R Z4707 u48 48) u63 63),Z492,Z492⟩,⟨Z1441,(R (R Z5564 u62 62) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2421 109),(R Z6458 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,Z7313,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5158,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5701 u48 48) u63 63),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6674,Z2664,Z2664⟩,⟨Z3875,Z7534,Z3875,Z3875⟩⟩,⟨⟨Z1024,(R Z5284 u63 63),Z1024,Z1024⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R Z5855 u48 48) u62 62),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6921 u28 28),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨(R Z4296 u48 48),(R (R (R (R Z7689 u28 28) u34 34) u98 98) u104 104),(R Z4296 u48 48),(R Z4296 u48 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30334 ok30334)
