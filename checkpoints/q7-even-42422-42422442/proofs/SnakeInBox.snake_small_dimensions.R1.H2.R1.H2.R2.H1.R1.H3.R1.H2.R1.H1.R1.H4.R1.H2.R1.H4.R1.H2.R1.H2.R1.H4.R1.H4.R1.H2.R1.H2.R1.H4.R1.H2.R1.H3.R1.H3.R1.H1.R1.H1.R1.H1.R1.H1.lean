import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 127004935774343) (lf 117659824472116) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532530700077023300) (lf 1062934733338279944) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8389501035) (lf 1153030365788028942) (lf 8389501035) (lf 8389501035))) (node (node (lf 13356032135) (lf 1335368) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303820) (lf 756690507627036700) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 114360350015526) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 918841537910636588) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 1116979577328959518) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 138004279394360) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 135255500439656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127663780156267462668) (lf 105563585773596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 116561118134336) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 85221546852364) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 15033983072) (lf 5033287691) (lf 5033287691)) (node (lf 855780147877691534) (lf 864776895194464284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 140747891458070) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 13959299128) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295408773) (lf 878307492533633076) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220062870) (lf 810740296735686696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338079) (lf 1071964473856475204) (lf 6510338079) (lf 6510338079)) (lf 141304358772929)) (node (node (lf 1843359) (lf 112160789856286) (lf 1843359) (lf 1843359)) (node (lf 9371810785588483047582) (lf 7822284278442500816950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 747672308692598792) (lf 15906676933) (lf 15906676933)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 136353133035596) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 738675560569667598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909417) (lf 1153052356557783062) (lf 909417) (lf 909417))) (node (node (lf 112710479093899) (lf 85766739353628) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369129474180087848) (lf 6715371534432717832222) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 118211661586583) (lf 1130538757407031332) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 129755526299716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159251) (lf 105561438314560) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 918826691282436136) (lf 499763) (lf 499763)) (node (lf 193520556818524) (lf 1107994370387132486) (lf 193520556818524) (lf 193520556818524)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 123156577386536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505150469) (lf 954868682440998976) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577798375) (lf 135249057988616) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 11543085091) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 139654620758136) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 140754333843470) (lf 14966907023) (lf 14966907023)) (node (lf 68727597867123) (lf 129753378816036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1215997189164187654) (lf 107212987498526) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1130533259983028262) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484920) (lf 1153052359779008582) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1237141) (lf 116561319788628) (lf 1237141) (lf 1237141)) (node (lf 1126004372394033306) (lf 9150404810258172526636) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 8412526037914533249156) (lf 98967723868206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 747682759421771784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3228003) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 139650057355316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996939) (lf 1098963530357309448) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 130851414065166) (lf 8389501005) (lf 8389501005))) (node (node (lf 1188989884648439812) (lf 13690830915) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468903) (lf 7527046286976412385308) (lf 3154468903) (lf 3154468903)) (node (lf 16309215443) (lf 882790749182656534) (lf 16309215443) (lf 16309215443)) (node (lf 1117027414004498644) (lf 134151559610406) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190509573) (lf 1144021519279570988) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855654) (lf 6715389554328785485864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 135250333057080) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 17181802604) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551816850382935736334) (lf 117658213859356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 9150404811357684154414) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 140754334629998) (lf 7047258149) (lf 7047258149)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 12885917760) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 936833944040112140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 90170020102166) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 1015843) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 9371810766343270563868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 882795697320525860) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 16375513144) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 7527091329569755938856) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321431) (lf 140750642962500) (lf 15101321431) (lf 15101321431)) (lf 1157564758855778496)) (node (node (lf 15101075613) (lf 136350046027806) (lf 15101075613) (lf 15101075613)) (node (lf 17181450430) (lf 9371810780636921724982) (lf 17181450430) (lf 17181450430)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845)) (lf 3178809))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 123159530176596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 882790748645785614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 8560036937906308562980) (lf 893009) (lf 893009))) (node (node (lf 112711552835717) (lf 954870333855924252) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 9371702681051725103134) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 137999849816102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968363702) (lf 17181474884) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429708439) (lf 116561319460936) (lf 14429708439) (lf 14429708439)) (node (lf 1007679) (lf 9371909852132142661672) (lf 1007679) (lf 1007679)) (node (lf 141302345490641) (lf 13959913552) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 95669054717996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1144019866925105216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1153052355618258952) (lf 16040911047) (lf 16040911047)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 1071971074081079438) (lf 137998641856532) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727597867061) (lf 17181212708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 107212987924510) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 7084369466302363254814) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 129756331606096) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10067542152) (lf 117656066375747) (lf 10067542152) (lf 10067542152)) (node (lf 8389140541) (lf 7822284272944942678060) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 16846323828) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 30239724199943) (lf 112161863598126) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 882790748243132424) (lf 14430036103) (lf 14430036103)) (node (lf 136355080077480) (lf 1153051256375050252) (lf 136355080077480) (lf 136355080077480)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 140747891343368) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1153052356020912142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1188989886728839172) (lf 14228676692) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7449468943) (lf 6715425576528734748700) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 16845553686) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 1153051258119880742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10537312403) (lf 95668450951214) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 7895981175048344272936) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 936856485035114564) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 17181868148) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86441664369572064459407374) (lf 139648446742556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 918829986596061230) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 81372987424776) (lf 7852564549) (lf 7852564549)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 14362001480) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301381) (lf 1130531059214909452) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452463) (lf 10066788374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957888523) (lf 17046683683) (lf 24740957888523) (lf 24740957888523)) (node (lf 385069) (lf 7822338307344378200092) (lf 385069) (lf 385069)) (node (lf 1098999269653250196) (lf 16845668388) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672183) (lf 140753326932024) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650327059) (lf 954863182198366262) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 864783492264230952) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114587351) (lf 16845946950) (lf 17114587351) (lf 17114587351)) (lf 3162371)) (node (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 614467) (lf 954863184882860086) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 140746615619592) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 117660831105059) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 16040730823) (lf 10403037198) (lf 16040730823) (lf 16040730823)) (node (lf 16577896691) (lf 1044925280483213348) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707914) (lf 774708756708950046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 114362497499206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488019) (lf 139651063988296) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 7084333445201925619756) (lf 1564827) (lf 1564827)) (node (lf 15101305041) (lf 1062963871671484496) (lf 15101305041) (lf 15101305041)) (lf 3227913)) (node (node (lf 99517145063557) (lf 11543314476) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 139646433460296) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 1153003977374351372) (lf 15503777959) (lf 15503777959)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 711654511353249820) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 10403086356) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1153052357497307172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 810740296400142376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134152566751380) (lf 7896071241543333707806) (lf 134152566751380) (lf 134152566751380)) (node (lf 2056403) (lf 107762541953080) (lf 2056403) (lf 2056403)) (node (lf 140754200477928) (lf 17181573200) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1286299) (lf 1144037461594194016) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 954857684640268332) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 1062977065811017832) (lf 1892547) (lf 1892547)) (lf 3277079)) (node (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 936833943771676680) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 6125057700878335901710) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 12214829110) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 107762072190996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 7527091322972686172188) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544200348022960848916) (lf 1130534358420930582) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69827109511223) (lf 13153894456) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537312389) (lf 954870335063883822) (lf 10537312389) (lf 10537312389)) (node (lf 855784546461073558) (lf 6715398561528040243240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832738461) (lf 1044942876092203076) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 1153052362329145452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 98966650126366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 918833285130944564) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 738665109437841416) (lf 16443580645) (lf 16443580645)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 17046683720) (lf 7046766601) (lf 7046766601)) (node (lf 121510062301325) (lf 1098963530625744908) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976937) (lf 114359276273686) (lf 7449976937) (lf 7449976937))) (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444841) (lf 1116978477817331740) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1153030369411907652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836371463) (lf 105557948653632) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511056563710617616424) (lf 1008898681950765096) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17114587295) (lf 1130533262130511942) (lf 17114587295) (lf 17114587295)) (lf 3227907)) (node (node (lf 1368227) (lf 11274879016) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1008911876090298432) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663)) (lf 3350935))) (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 136354475212896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730767) (lf 1062934733740933134) (lf 16040730767) (lf 16040730767)) (node (lf 16577880243) (lf 108862657576996) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 810737553727979550) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412501) (lf 774706005648179230) (lf 64324987412501) (lf 64324987412501)) (node (lf 778323) (lf 16845684774) (lf 778323) (lf 778323)) (node (lf 66528440295481) (lf 134153707094086) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118208171532423) (lf 112163273277516) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 7822230229749414133804) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1098992668690514000) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 698134917183275016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 1153012773467504652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 756690504137375772) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 1071941933398343700) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187076642734132) (lf 107763280150566) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 9150539910550412492830) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956932425629850) (lf 138002668585016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 1153056758496673872) (lf 1007723) (lf 1007723))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 9371900847131911159852) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1099005862830047336) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 96218610196615) (lf 105565196386356) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 9127813128) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 9529917454) (lf 16040943819) (lf 16040943819)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 123157382692916) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023240) (lf 1130533257969762312) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742797) (lf 114358739402766) (lf 7315742797) (lf 7315742797))) (node (node (lf 7305658333200028598407) (lf 589891) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 9371702679952213475356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 747682760361295894) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205941) (lf 1153035864956862502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465171) (lf 954870334929666092) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258007) (lf 1144001175227432990) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 138004547862584) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 17181769832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10537312397) (lf 10469572636) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 819750794525327406) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437)) (lf 3408159))) (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 117660629778496) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 882790748511567884) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 738672806019235862) (lf 8523735147) (lf 8523735147))) (node (node (lf 9597722763) (lf 16643981347) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253)) (node (lf 113039213253971786519593014) (lf 15570108472) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14295670933) (lf 107214463893556) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 7527082322370501181480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 1130534361507938372) (lf 8523604055) (lf 8523604055)) (lf 141303956119745)) (node (node (lf 15101075615) (lf 116558836432926) (lf 15101075615) (lf 15101075615)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 13691224140) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 747682759824424974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 747687701855387684) (lf 909393) (lf 909393))) (node (node (lf 112711552835723) (lf 107212853280796) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 756691603649003550) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 140748495478820) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 130855037943876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642899) (lf 107215269625920) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 954855488301465640) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 1130538759688732742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 88255274414894044227608610) (lf 136350717116456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926090784102505085681668) (lf 9150548936441364922432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 17180983304) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 17046683772) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 698140415546802196) (lf 16040648847) (lf 16040648847)) (node (lf 66528306159669) (lf 130852890460196) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1215997190170861578) (lf 954870333990141982) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 93091568025198314593337380) (lf 7822230222052832739358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 1071947981182058534) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267192) (lf 1153055658313941062) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10134659209) (lf 1144030866671910996) (lf 10134659209) (lf 10134659209)) (node (lf 4362575925) (lf 819749698503360556) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 129751768203276) (lf 128108541542568) (lf 128108541542568)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 8486322024707362447522) (lf 105565330604086) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328511995280900106) (lf 1130537656016338952) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389500973) (lf 135249460641806) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740205152082650513412) (lf 13691805772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468879) (lf 7822194192156302082076) (lf 3154468879) (lf 3154468879)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 1117027414004498612) (lf 135251071254566) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801187861) (lf 810743594935025710) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 774711499716657192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 138005219033144) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 135255903092846) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 123155772080156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 9371765740242601426990) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 140754334695542) (lf 7852630117) (lf 7852630117)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 139650862661696) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114897932) (lf 10403020812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 8560027923010472411158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 1335420) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 918820090991411228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 891802896575283236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 16509747256) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136283269) (lf 107214598111286) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 9150404808059149271080) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 936857584546742342) (lf 1843423) (lf 1843423)) (lf 141304291655872)) (node (node (lf 1843393) (lf 10604216350) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 963870381587365942) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455)) (lf 3211577))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 136353669906516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 891797947900542990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 1153012775078117412) (lf 860241) (lf 860241))) (node (node (lf 112711552966797) (lf 963877533110681628) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 6420241643651337650206) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 882796796832153638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968232630) (lf 1153051260133146692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282159239) (lf 117658683621448) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558540946620442) (lf 1008898683830009896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321425) (lf 16846028880) (lf 15101321425) (lf 15101321425)) (lf 3383707)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1144030862041055304) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1152999579327774732) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 7315234859) (lf 7084261378811794538524) (lf 7315234859) (lf 7315234859)) (node (lf 1071978771065159822) (lf 882790749048438804) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 66528306044981) (lf 8781695104366632828964) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10671480967) (lf 1144003926154002462) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 819742001921966110) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 130855843250256) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 237595) (lf 117660831416406) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 9150449846254446313516) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 16846340214) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 56628540203047) (lf 116559910174766) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1153052355886694412) (lf 7449976939) (lf 7449976939)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 140754333794312) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 1153056754067488782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 810733703155580956) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 1044920335768289302) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027413064843444) (lf 1153052357631524902) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12147925139) (lf 95662344003630) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 9150359772062875484200) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 1130517868833275972) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 17181884534) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546511) (lf 92369580261406) (lf 10671546511) (lf 10671546511)) (node (lf 17114341567) (lf 7527091336166825705524) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 6124994647185017716744) (lf 7852564517) (lf 7852564517)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 15033172040) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 1062934733606715404) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 107762206408726) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888517) (lf 17046986878) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362461225) (lf 918820094212669468) (lf 4362461225) (lf 4362461225)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 140753461166136) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836371475) (lf 954870335600754742) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023605) (lf 918826688061177896) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 352291) (lf 98967321215016) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9371909859828724056118) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 136353804124246) (lf 3154485291) (lf 3154485291)) (node (lf 14027382927) (lf 16845488142) (lf 14027382927) (lf 14027382927)) (node (lf 16443662547) (lf 140748494667812) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 878296495940796446) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 774706002158518302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 936839992360697894) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 127556637229126) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 954875284275494988) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 783720897994670124) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 1130533262801600592) (lf 17248821469) (lf 17248821469)) (lf 3260681)) (node (node (lf 125906229469349) (lf 112161729380396) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 9371900864724097204300) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 9371657643955939688476) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 9933119508) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187077582389300) (lf 11140530214) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 819747494782369827) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 9150449838557864919070) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 108862053597240) (lf 1728667) (lf 1728667)) (node (lf 140754200461544) (lf 8781695128555888640080) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1302683) (lf 139646433460291) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 7822338316140471222316) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515)) (lf 3293463)) (node (node (lf 88859811120682653817520134) (lf 11677958190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 1130517864806744072) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 738675560435449868) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833036972) (lf 114359142055956) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1006739467) (lf 15033172003) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 7822239228152575868956) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 1130537656955863062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440148023) (lf 140750642249784) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990677) (lf 963865983540813870) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161190) (lf 783718698971414568) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008927826794610844) (lf 1130531062973005892) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 9408965512754617893054) (lf 1153055660864077932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302685) (lf 100066161770526) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 1144013269854912564) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 90169080578056) (lf 15638241477) (lf 15638241477)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 116561923440716) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 140747891376140) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 127553416003606) (lf 7449976913) (lf 7449976913))) (node (node (lf 9887797121270128132100) (lf 878297595318222876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 368681) (lf 9372062967922403770396) (lf 368681) (lf 368681)) (node (lf 12618104422856248672326) (lf 1130534359360454692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310421687) (lf 114362363281476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 954870336271843392) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511308765289750364200) (lf 1116985074618269736) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843297) (lf 1071965573368102982) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 1400995) (lf 112161460944936) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 105561438355520) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 15033401440) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 1071941932995690510) (lf 16040681671) (lf 16040681671)) (node (lf 16309182643) (lf 8560181053094384680996) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 878300893987373086) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 9371720695450234617886) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 135253218738246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118209782210711) (lf 963886881576763476) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 810742499248603180) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1130538760359821392) (lf 942181) (lf 942181)) (lf 3195149)) (node (node (lf 6641602578041397330052) (lf 136350985551916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 698136016694919176) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 107761535320076) (lf 136904835915945) (lf 136904835915945)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 7527028272577902870556) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 1098963531162615828) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320661) (lf 1153029267886997542) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 954849990743326750) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 1269816) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 129757942218856) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 95667980976156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 1116987273910353964) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (lf 3440925)) (node (node (lf 127005338443943) (lf 12080185396) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 16845438984) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 140747018272782) (lf 16040943787) (lf 16040943787)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 136351522422836) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077006856) (lf 1071941932593037320) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8389501029) (lf 1153035863346249742) (lf 8389501029) (lf 8389501029))) (node (node (lf 1122313) (lf 1597512) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 6715389547731715719196) (lf 129753983254668) (lf 129753983254668)) (node (lf 16309199059) (lf 1130494776001740822) (lf 16309199059) (lf 16309199059)) (node (lf 136905641074869) (lf 127554489745446) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509587) (lf 1116999921515298860) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 6420241649148895789096) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 138004682096696) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 134156257230956) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 7527091332868290822190) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 140754334613612) (lf 7852597349) (lf 7852597349)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 123158187999296) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 7231862349700968775702) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 9150449837458353291292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 90170355810340) (lf 134704470204565) (lf 134704470204565)) (node (lf 113038991888536552793096246) (lf 15838576696) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99516339626117) (lf 98964368547892) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 810740300225347624) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 1098986071620747332) (lf 6376054815) (lf 6376054815)) (lf 141304291852512)) (node (node (lf 1581213) (lf 117658348077086) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702584) (lf 9150449851752004452406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 7674593206973476683784) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 92919873962120) (lf 139651667968076) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707800064226900869260) (lf 85221681070094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 7305658340891777351716) (lf 7315726417) (lf 7315726417))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 7895963155152276619294) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 140754334023716) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 134153572876356) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546503) (lf 112155286896675) (lf 10671546503) (lf 10671546503)) (node (lf 1007677) (lf 9150548923247225389096) (lf 1007677) (lf 1007677)) (node (lf 193520556818512) (lf 140750777180230) (lf 193520556818512) (lf 193520556818512)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 11275305000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1153049057083326472) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 11543273516) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 6198817663272125448220) (lf 15771984011) (lf 15771984011)) (node (lf 1071978771065159878) (lf 738675560972320788) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727329415221) (lf 134151425392676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1215997190170861574) (lf 963857187447791646) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93091568025196665124454420) (lf 9150395795362336374814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810587) (lf 1130534359494672422) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 1153056757825585222) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1237129) (lf 1008923970718318659) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 9371765739143089799212) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 85221278416904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129425576) (lf 130851279847436) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 12214403126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 1107970729612066824) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 17181032462) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740205152082650513412) (lf 14227767331) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 774704906136551452) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 936833944711200790) (lf 16309182611) (lf 16309182611)) (node (lf 1117027414004367540) (lf 17181229094) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10182836931262867980292) (lf 819750794189783086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 7527046293573482151976) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 891820488761327684) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 17181818990) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399830) (lf 136349911810076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 7527136368864564609070) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1152998479547695112) (lf 7315693637) (lf 7315693637)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 13690830920) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 16845471756) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 9076536757075279380502) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 1015875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 85770229055516) (lf 3154485289) (lf 3154485289)) (node (lf 1098995421161226388) (lf 1130512369127571492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 2097208) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7822230220957683957892) (lf 918834384642531382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 819747499480105000) (lf 66524816023607) (lf 66524816023607)) (node (lf 17114603743) (lf 1130517868967493702) (lf 17114603743) (lf 17114603743)) (lf 1157564758855778496)) (node (node (lf 123158188507292) (lf 139648580960286) (lf 123158188507292) (lf 123158188507292)) (node (lf 565315) (lf 1116992771199664182) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 9127264264) (lf 7986815079) (lf 7986815079)) (lf 3277113))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 14228095060) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027415751) (lf 1130512367651176462) (lf 14027415751) (lf 14027415751)) (node (lf 1657385143260479568) (lf 891802890870915108) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 774704907278172292) (lf 107212853706780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 6641602572536254922782) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 1130511269750145062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 1153052359644790852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 117660831105096) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 9372062974519473537064) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1044949473161969744) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 95119098552453) (lf 100067101294636) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 1117010363385823304) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1153002877862707212) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 7526983236581629083676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065127054) (lf 891797948303196180) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 66528305913909) (lf 1153049058962374692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 99517749035156) (lf 864777994706092062) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826971) (lf 140748629696550) (lf 1826971) (lf 1826971)) (node (lf 140754200477940) (lf 134154378182736) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 253979) (lf 1144031966183538774) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 2097307) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 117659421818926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 891797947497889800) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 1153055654421626892) (lf 7315742795) (lf 7315742795)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 123157516910646) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 698136016963354636) (lf 1663115) (lf 1663115)) (node (lf 130307833233612) (lf 90169885884436) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11342520453) (lf 14362632278) (lf 11342520453) (lf 11342520453)) (node (lf 61026049777679) (lf 9371756723147742019612) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1153055656166457382) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 107214061240366) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 774711503206318120) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 13154607172) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 8781713156148537688168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819095703) (lf 94568603549726) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 819754096549871668) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 16643981384) (lf 3825541129) (lf 3825541129)) (node (lf 114912724033677) (lf 1130533258238197772) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143932933) (lf 17046683715) (lf 42333143932933) (lf 42333143932933)) (node (lf 385065) (lf 9371864809538799108124) (lf 385065) (lf 385065)) (node (lf 65426781003799) (lf 1062939682415673380) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 140753863868472) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832446984211) (lf 100063880175670) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279119913) (lf 954855485617012776) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089183) (lf 1130531063107223622) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 417827) (lf 100066832859176) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1144014369366966326) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1153029265873731592) (lf 7449927751) (lf 7449927751)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 14362312790) (lf 3154468875) (lf 3154468875)) (node (lf 16040845521) (lf 1044920335231418382) (lf 16040845521) (lf 16040845521)) (node (lf 16443662515) (lf 107763145932836) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707908) (lf 783715955963707422) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 1130517866820010022) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 129755660517446) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782145171) (lf 963882483530252364) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 810742495758942252) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 1071971070926241872) (lf 17248821457) (lf 17248821457)) (lf 3293449)) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 1117009264142909524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032777) (lf 90169349013516) (lf 8121032777) (lf 8121032777)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 6346436651858344083484) (lf 7315234829) (lf 7315234829)) (node (lf 5436448841) (lf 16845537300) (lf 5436448841) (lf 5436448841)) (node (lf 112434676557187077582258228) (lf 1044926379994841126) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013707411) (lf 819747495654899752) (lf 12013707411) (lf 12013707411)) (node (lf 134152566636692) (lf 864777998195752990) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056395) (lf 138001997414456) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1153049061915164752) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 86871887822876) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 918828890305691692) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (lf 3326231)) (node (node (lf 88859811120685952352403462) (lf 139649654702126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 9127026696) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 1153011674090078222) (lf 15906726091) (lf 15906726091)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 12885491776) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 127553281785876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 131404458746023) (lf 819740902410338332) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319301) (lf 1107970730551590934) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 13288128568) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14295474325) (lf 95665833664558) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974220161174) (lf 783718702461075496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 1062957274601717828) (lf 6510338135) (lf 6510338135)) (node (lf 141304358969569) (lf 1153055660998295662) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12953313437) (lf 105563719991326) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 918833288352202804) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 117661435084876) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 140754333827084) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 135249997512726) (lf 909421) (lf 909421))) (node (node (lf 9887797121271134789636) (lf 878300893853155356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 532525) (lf 1144000075715805212) (lf 532525) (lf 532525)) (node (lf 12618104422856248672278) (lf 1098968479434702884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805995245751) (lf 8707800059272789360708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238822162438) (lf 963875879145463872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308769138242404392) (lf 92367298822184) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1585320401457348688) (lf 1130534361642156102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443)) (node (node (lf 1466531) (lf 116559507521576) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1144019866924679232) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 139653010145376) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 1130534357884059662) (lf 13624729743) (lf 13624729743)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 819744752982736926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 9371729702649489375262) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583272) (lf 17181491270) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782145159) (lf 1008922877850550356) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 7084369473998944649260) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 15570526312) (lf 827427) (lf 827427)) (lf 3244301)) (node (node (lf 8412526040113757855906) (lf 11543740460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 738675560167014408) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 1153030365653811212) (lf 136904835899561) (lf 136904835899561)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (node (lf 95119165653132) (lf 7822176177757792567324) (lf 95119165653132) (lf 95119165653132)) (node (lf 15034097868) (lf 1130537656821645332) (lf 15034097868) (lf 15034097868)) (node (lf 136905641320629) (lf 108862791794726) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 107213927022636) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 963857189998084126) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 2056248) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 130857453863016) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 98966515908636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 9372062976718496792620) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1071986461069115419) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 100616656707719) (lf 112162266251316) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 107761669537806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 127005338427527) (lf 12080611380) (lf 127005338427527) (lf 127005338427527)) (node (lf 7181279307) (lf 1130534357481406472) (lf 7181279307) (lf 7181279307)) (node (lf 7315693645) (lf 127552879132686) (lf 7315693645) (lf 7315693645))) (node (node (lf 1188972292462395396) (lf 13690830883) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 774704902646890524) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 137998776074262) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 129753513033766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465157) (lf 107213927448620) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 6641602578033813061672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 138005084799032) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 135255768875116) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 136352327729216) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 1130512367516958732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 7305649325995941199894) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 16644595832) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 864776898684125212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 137999715598372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 15972810808) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117108525670533) (lf 107214464319540) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 819747495990444072) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523603999) (lf 1107993270875504708) (lf 8523603999) (lf 8523603999)) (lf 141304291852480)) (node (node (lf 1843357) (lf 123155906297886) (lf 1843357) (lf 1843357)) (node (lf 17248559295) (lf 864791192335286326) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 127554691580068) (lf 117661971955796) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132620) (lf 137998239203342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893033) (lf 91270471270436) (lf 893033) (lf 893033))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 756691607138664478) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 91269867438118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 135253084520516) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282224791) (lf 112163272884296) (lf 12282224791) (lf 12282224791)) (node (lf 516123) (lf 963862687556223016) (lf 516123) (lf 516123)) (node (lf 193520556802128) (lf 140754334302278) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 139649252048936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1116998269026631744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1153051256106614792) (lf 16577847527) (lf 16577847527)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 13087637548) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 6346391615862070296604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 999913480043151502) (lf 1130493676355878932) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727597867093) (lf 135250937036836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671480971) (lf 86869740642334) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 810734802667208734) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1098969578946330662) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 127557308317776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220745) (lf 1008923977362178134) (lf 1220745) (lf 1220745)) (node (lf 4362575901) (lf 864785691287486508) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (lf 3293455)) (node (node (lf 30239724216359) (lf 11677532206) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 137997836550152) (lf 15503909063) (lf 15503909063)) (node (lf 136355080093864) (lf 17181016076) (lf 136355080093864) (lf 136355080093864)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 112162400469046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 1130538755527983112) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1153051256509267982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1188989886728839174) (lf 14227767363) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7449468967) (lf 9371720694350722990108) (lf 7449468967) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 10403102742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150688575524852891828) (lf 1153049059096592422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10182981059645083369476) (lf 95662343831587) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 7822194198753371848744) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305045) (lf 1130512371275055172) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 135256305746036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399822) (lf 10469998620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 864786794288775214) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1152999579059339272) (lf 7315693605) (lf 7315693605)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 14227767368) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 1044920335097200652) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 7305658333195195957270) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1597564) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 1144000075715379228) (lf 4362461229) (lf 4362461229)) (node (lf 9003002017000365523092) (lf 11007123492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672215) (lf 140753058463800) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237015) (lf 918841538581725238) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9371765736944066543656) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 13288824902) (lf 1827031) (lf 1827031)) (lf 141303889002688)) (node (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1144014369366540342) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1044909887320424456) (lf 7047274567) (lf 7047274567)) (lf 3309881))) (node (node (node (lf 13221601413) (lf 107214463729699) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 139652204838996) (lf 127554691563656) (lf 127554691563656)) (node (lf 14966988999) (lf 936833944174329870) (lf 14966988999) (lf 14966988999)) (node (lf 7986913395) (lf 11006312484) (lf 7986913395) (lf 7986913395))) (node (node (lf 918820095354028164) (lf 774706000279396382) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308953267) (lf 6715389548831227346974) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957162926262) (lf 1153055658179723332) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429905047) (lf 13087244360) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 1144006672785571880) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 1130531063778312272) (lf 141302345474257) (lf 141302345474257)) (lf 3211529)) (node (node (lf 125905692598437) (lf 105564659515436) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 1144050653250650184) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 6051207673089068548108) (lf 16577781927) (lf 16577781927)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7822131141761518780444) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770662473870) (lf 936833944576983060) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329300533) (lf 1153051257985663012) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745353871) (lf 878296496611885096) (lf 11745353871) (lf 11745353871)) (node (lf 134152566751396) (lf 7822284265248361283614) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728715) (lf 140754334040102) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 135253889826896) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 221195) (lf 123158389555296) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 918828887084433452) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 2097403) (lf 1990887) (lf 1990887)) (lf 3211543)) (node (node (lf 88859811120685952419553314) (lf 123156980039726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 1130512367248523272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 1153003977508569102) (lf 7449960523) (lf 7449960523)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 136351656640566) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 698139315498287116) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 91269397528596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 92368171745412) (lf 14362001475) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218744414351) (lf 7084369465202851627036) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 1071941933532561430) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69827109511255) (lf 936856480001851448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117108525670547) (lf 918841538044854318) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 9371720700947792756776) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 16845930564) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 1153055660595642472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579351) (lf 95668115193886) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 864790089333997620) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 82472499068936) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 7046897705) (lf 1015880) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1071941932861472780) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983726) (lf 1153030366324899862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42334217805837) (lf 17047249022) (lf 42334217805837) (lf 42334217805837)) (node (lf 532527) (lf 954848891231698972) (lf 532527) (lf 532527)) (node (lf 65427317907527) (lf 1130533259848810532) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775308983) (lf 108864805060676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327047) (lf 107214598537270) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524816023593) (lf 963862685005971496) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 1351843) (lf 105564391079976) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 954868679756546112) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 10940039198) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 139652339056726) (lf 7181033515) (lf 7181033515)) (node (lf 14966988943) (lf 1130531059349127182) (lf 14966988943) (lf 14966988943)) (node (lf 16577880275) (lf 1153029267752779812) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 783713201077731358) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 9150359766565317345310) (lf 64325255864371) (lf 64325255864371)) (node (lf 761931) (lf 11141341222) (lf 761931) (lf 761931)) (node (lf 66528440393785) (lf 130855172161606) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100615985488007) (lf 112158508154947) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 1130534362313244752) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326217)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1144030862041382996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032745) (lf 1153011673955860492) (lf 8121032745) (lf 8121032745)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 6715371533333206204444) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 1044920335634071572) (lf 6510223437) (lf 6510223437)) (node (lf 112434528969722038816768052) (lf 140748628885542) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 107213658587176) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 114359611818040) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1153055658985029712) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 92369446043676) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 954857687324721196) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1130534363923857512) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 10402988040) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1153012773601722382) (lf 15906726059) (lf 15906726059)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 112163071557696) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 747682759690207244) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 17181081620) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 9371765730346996776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975162455) (lf 140750776483896) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925125) (lf 819754092724666420) (lf 12147925125) (lf 12147925125)) (node (lf 1107986125593821334) (lf 6715425583125804515368) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447)) (node (lf 141304358969537) (lf 1153056760509939822) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1581215) (lf 10603790366) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 864791188845625398) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 1153011673687425032) (lf 16443613413) (lf 16443613413)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 123158993305676) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 698140415144149006) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 17181098006) (lf 7449944145) (lf 7449944145))) (node (node (lf 95118293049483) (lf 878307490923020316) (lf 95118293049483) (lf 95118293049483)) (node (lf 532521) (lf 6346436652957855711262) (lf 532521) (lf 532521)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 127556503011396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546515) (lf 1008911876090257472) (lf 10671546515) (lf 10671546515)) (node (lf 11511308769138242388008) (lf 1144006672785145896) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1585320401457348688) (lf 1098987171132375110) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211)) (node (node (lf 1351717) (lf 117659019165736) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 918839885421969472) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 16644014200) (lf 15772000427) (lf 15772000427)) (node (lf 16040845511) (lf 140747891392526) (lf 16040845511) (lf 16040845511)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 1215988393071165446) (lf 819741998096760862) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 1153051260267364422) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7896026205551422750854) (lf 116556554731587) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 7822239236948668891180) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 16846225512) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 139649520484396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47833655336967) (lf 1130493675550572552) (lf 47833655336967) (lf 47833655336967)) (node (lf 136355080093924) (lf 114358605185036) (lf 136355080093924) (lf 136355080093924)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 589859) (lf 13355901063) (lf 13355901063)) (node (lf 129753983303844) (lf 7895963154052764991516) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728595) (lf 1130538756333289492) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 1153030367398641702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 9371909846634584522782) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 127553751547960) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 134155988795496) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 100066027552796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 1144008871808827436) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1071986464089030764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1153029266276384782) (lf 1941613) (lf 1941613)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p32723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc01647cd8f9a1f52843c3b70b2e4216027843f07ad420e25f84f8a10314bc27c507f8b6a0f8283ec5c50bc141ee3c988310e9a023a83cc6a70afd41de29a871a862b0c3c18a8360a0eb15647f850739066201c2b0420f8372083a410c831104141c63a78088a0df1f1c044506180c24184044506d8362017c807c5bb201d02462f98618811f023c0008090a0ab09a430c44c5a0aa18521f5c4c507d541ae3bc8782a0d3098c1b04ff5876e0faa3e3cff50f8d419e0d885bd03e540060d882fd2002023a832c28d03e1418e17b84b30d9941863ab87b90fae403282fc64f0d49410e17e86db05be3f4482147cd8fea1e6a3e2c7cd0f8941762ba8636a0b717641f08fdd101d416614781f0a0af185c82ac5750d113f963ab87b90fae0f82267c3b71fc9133626684e7099d414e0298168a0a3120c265504f8ca216942bf4f33876a3cca826c04b03064062825c3052085374e01980311ba541262dc84b907c51d563fa87548643173403a83ea863f0c7c1a683209fa706bc7e950478d120b2c30d50438362410a822c7970ecb20943b250438b6201a40f95041827a1e643b8c8170ee104ae0e8812b05e93dbe0408f6ea07f052429984ca9ef7047428b84aa8d270e747bd468d8b36177a30fc40d08cd186e34985670d19159630f85650c3540f62d785d8a07716a40f15039893e13e281bc0a3019940d632885a50d1508461cb839b042140ce1ca83188afb15f4016502da05a3b9a818c5630aca18da775ceeb1dce18e477448138f72204a817c5a11ec11f3641887cd07c107160d7803904ee0712816ceed0db63a82815c651203d40a609482f08d9f028c07846cb8d9615bc3675027837240962e78210a0470e3c7c0502190961ede1a587c30f6d0c2e18588470f4f20b43d3501f8b8e1c4c364501d84fe0a1412e80cea0371b2436383170991406605180cea02f05dc0b880cea02b121432e481d90662072809c1bb04ba00b2808c7130c6d3fbe1f08fef011d3fc60308ff0a01f0bfc0f9500d8b7a0f861d783e09e1f3c3c36d8eaaa0171e3c40fc817103d40261638360a00f1b5c751500586b609f2801c1b90b9615fa800c1f31fff1f043a64ffd8a56119a7fdc06f1f9d3fe67fc8a070cce27fa7fcc6690cda29327fbc08b0f171e2c7fac8330e9d1e8e41287a29fe71f044074ff1875e0f840458fef8f9a3fb6418874c9fd7096c1504c7d9a0e0b6c63e4fe9892e3f9e41d87e7905a1f9a7f2c04907b13f862bf86fd0cae13e20e4c1af1ed6072241bc50d1fc21d0641b87411fc71fe42a04fe18a1a1c02415c36707491d0e3a1882a9fbf140438043c5875a0f127eec8310f993f6e27284f708853f6617f8b269faf06bc0e247038dea1c0a380c6f50e01194e37e86529fab0eb42c383f90789194e32984f89fa70b6c2c4803d038d3f4619d879310621ea27e7c25b015203c27e6c1490a66066206ac539073e1c62068c0d1002a03527e5c6fb0a621b0c38b4fc787261bec353871f0e2d183e1b9860f0e0d135e3ff88010f7d10ae2968fc6885310a426b842a9f9313f429e4fc78df61c843f6c3930e3112f625e87ed0f093f1620986ff0a6a18a438c834f0bf91cde02983d48e6b004439b87349f87150c3888fc190821fda7dfc39d0e353ef62cd83d29f77167411f85e29f7316240e244a1893a128427c4fb782f23ed629d81ac852f02a414b80f09f670b3c1b04fb18a2a111a7d7c3b70b860faa7d6c2c706353eae7ce87aa830b05c40c2471b8df61c6a3d6c8170f593ea61da83d89f4f0ed40db805500593e9628a84f88ed720cc3b54fa398ba316c27c4fa19f3a20427cfc5a900aa0f5a3e5c7f50f953e76419878a9f3703d41b040ad82ee02b27ccc511081a11ec2214f9785d2169c32a86909f2707340164f8b88a63e4a3c0cf8b0f013e5631082a68e971e043a587f70a853e4e22882a69f231bec10885cb0b9e1c6a7c7c5cf041d3e360dc82109f17210c3fb4f89824e045c0164f87822a04840164f858aea1a2a7c1c0ef1f03096c1534f7f8a2a12a27becaf70a853dee37d85350c6a1c627bcc1b90ba208427bbc483095d3dd63e4875d904a1d723b6c8170ed93dce32886889ee320cc3e34f6f8ba2083a7b6c7f70fd7210c3f54f698ef21fe257bcf2b0ff11fb63a187ec94e73da457b81a514e53da60cf8f689ed71f2c3fa87909ed3066c5544f6784b63d227b2c2b713cd3d8e334836f0e093d862f986169ebf096c1514f5d8b82177a7adc25b0c26073c13f45e98ac61b222f3c5e70ac617a27acc74710793d5e05788198bfe3d423a2c74510313d061b88f409eab210441a4f4d86da3d327a9c1bb037a0d827a8c25b05013d3e20884f89e6b1bd479a4f4d8dea143433487049e973cdc1d2479f8f7a1de641c87788e671ccc3cf82589e93072c13e4f4787720eec27c4881910a22040164f458902126a7a1c1010cbe12aa7a0c50d0c161c1a79fc2c71e7b096c1b04f3b82d614340be4f39857a274279bcf2b0f793cd628687049e6716941ec4f318f121f0641887928e931d243e048058e6620142b04f2f890612aa796c1d104953cae41c88369e531eec793c8430f013c96424878790021e1a420c84310811df642088430f751d1e3a3877c9e47276c05b8a408a8f05ac281836702f915160b6852106fa0632269c54709a61512790c41308c9) (ReplayFast.packedGroup 6 0x1d963b287388f8b37cc3e290e71cba396c86b88431b9e39546ea8e21884228b26e7c40d08851f1672e81651cb6435c7108dcf00c6396472a8e5f1baa00ec7ea85af0f89373e6e78e2b1c4e38942d7806700761f147ea4e219cba396c86b816500ea0c847a08e2100c6395472f8e671c8e437c7274e219c56388c7128e2d1c42161c032882ca1bf161c41650d79f7201d47d78e5507f2397a72dcdf30092396c2cd83d71f52439c86f50c387ae0f542d284aa9cb7059c87790d702ca39748618e5aa1e7192c72f50c380ce0ebc43f8e291cbe375470a85af013603cc01b90c307c143c62d090c4894b129479950ef80ea43447358e5ca1cf01d47d750d7a1ce01d404990d70b3611a4876c5bf0bc543ae0b384aaa1d3393c10e8e46a1cf435c7d780490b360f5c7d490df876a059c86f50e58a720662871c5bf0b361b9c2ef50e19c8e1ec607987b0a1bf14542349065081a16fc25584470be6177c33d857f0c2e06ec13e50d79cba435c03a9006a1af39748038ff51e8216ac72390d71c92088472850dd882202b2656ccab195a13e286dc421078943662cb85e2a1af37cc7238065051a07c43cb876501c2026c6ea50d580ca0a342d881f0a1a317247fa4e6b8c96190c73550bda01a1f348334fd588423f5285bc6f30ca21bc26f8cdf11be64114723509d80ce4112800d001201942462d083d6a0cb139c2778466a09f0e5418d5049848e3d048035045a01a16f41469000a0833cac3f9501b81c241140f850079cb20fcc72f50018fae1e740f84e49846e08747244ff38b9608327dcce5907da3952421c4dd1085396e3258e5a9f2314ac30f4f638eda00427a0c5d11fe9210e27084669073140c2a040fb9e8e03ea1ecc3b507b120ce2e7901a9063088c800482d8b623fca3d8c06d0f61209e0dc8f90904b0ed4868481b80b642da40bc05f2081205602f9064901b01a4848480b876a413a404c3af20912006036909c8fff1b5480347f5835e3ee2307c6f50c1d05f60b5817c831305b40c4418f82da063a384c6f50e11070e0d781c2838306bc0e041c7835e071a0bfc16b02fd06060b5818082f705ac0bd43c3875a0f0a1e4c3ad079106460b68190831b05b40c6418b82da062a0fac1b103e907b60d881ec87c70ebc1f141f1836207c20f7c1b103dd1c3e37b870e8e1b1bdc38647f38dea3d023f8c6f51ec51c1637a870487cb0ebc1f247078dea1c1a388c6f70e211f0e37290bc8eff1f0c3bf47b590021ed23f1c8010ffd1ee640087e28e7f1ee439f47578f721d5a3d0c7f50f411cf63fa873c8fab1fd43ea47738fea1dca3b3c7f50ecd1d7e3fa875e8fc3206c3f047db90361f6a3ecc82d0fb11e9641687a48f6720e43d9473b90721cea2f8c8430be1136e42184da8fdf205c413440b904a102a12cc83304b11d6e419875a8e6320c439845f1902a17c22b0c80d0ac11f7e40585608fbb20242b044db8fde136a3dac7f309b51ece3f884da88171f7420547a18fbe102a1a5c7b506951cee3d9834a84b31e8412c40118e76004239cc73900211cc639880108e7b1cf4008473f8e7e004282bc59f20ad434e2ba8616a0ff019c83f506780da419a190c3b7064108460dc8210a07706dc81d50158dfa40520e2c58f03894036036900c9f9b05cc7e64fd384623f4a39bc3b50e6d1fb637d87ec9f7b0ed47de4fbb8b8a3eea14bc079052d03fe0ba80fe8cbb1bf432e42678376099a38ac6fb0e291c5e37d87168e331bec38c420d83720832105c1b90415078e0db81e283c306dc0f041dd836e07720efc1b703bd08260dc820887ab0ed41ea45fd8dfe17f2169c1bd05a5123e1dd848e83b706dc0ed419982e6066279ac3751e690f5e1da83d687a70ed41e94f8f80fa3e3a841c53521050fae2e683ea9f970e647e540d58df603527bcc0811ef13e7e1da8f9e9be3019c0368df0a1a310d41eb50cf86aa0d3c18d50cd827e00b2865c073012d432604d80e0a18f17cc30a50858b42421279fc3951e7d1e763dc879ca11f089484750c5881a111a790c5f31e413efe2988fbea08708948214ff3844a1b648078ff30bb13e3e0dc83171f1d430e39a87cea18313bc2685039881a11923f2c8390fc903ee32984f901f6123a07bc0f709f1128e2519038a17f06c414a81f0878f0eb41e341f3836207ca847c1b10b62423a812c07d03720c5c81250bd8b3e3dca85dc5af07c1000e001808aa17303a401650598362416285bc5b120c942d605384f89fdb17d427c47619fda1d82409c8130ead420e31a8fbe8987130c84150b38f3a15843dc880c8f271e4c418874d010d118623084f887d70edc03f83eaa163145425550af829e0c7a856cf7b03590f6602983d907ae128c8554fc38a3e3f0a006c5b30019410616f86d7208142ae20684f8a153166c236c2410bc511a623484e908d9410611182ff1fa2403a403c8310ec11ec618284b92082419a3bac8430f620d2a006c5eb0d4a208c41488330f72201c3ba8561001a04f2853c5dd0afd42962e1868ca0cb06c410f9064a147194436350a1843e023284fc5970121427617e90669edf06e47b744b18d6e0c7a256c4ad09be12c284dc6b7099942661f087d181c21d943e8509789de13a42635095a0660e54849c355054142462ae8559211f0bf40f9508d89de131a842c3b52109422e206846aa01f06c480750898ae2)) (q (ReplayFast.packedGroup 6 0xfc492e48fd876e34dc1da8d1d07de23f292dc4e509ee0ed4224925b09ca13dc1da844904e624043048906a4bb01848bf525b8ad20ed492d82751202109465481df047e191c68c525b9836077c11f8647185d23ee0ba817711f623e4016525984e6306a92bc0b702fd49560fb824ca4a70eec1db84c8a4a316842cf84a6a49f14047a587068bf31bfc2fc84f8a49b054c0ac802ca4970bac919524984c20a9a923c51f233e3f042a0519f870a467a922cf690a81490e2d284a51f5249060638184a47f13bc27484caa47b063c91dc7810a8148e64208f27071648340c7862101ae11ba860c52f218211ba91bc40d0891488637a9220a08f411c176523582360bd2919c5a703c548c60fc8244a45f07f4122522d8c6a0a92915c39d05531abc2988716854b0aa41a782a4a45314bc0a184caa44f1abc841522580f63fd2911c1f7063d48868f08706a41f1b0c907521f823a12a290ed0cf0545486e296871d073a1c6290ccf2b2351485e2e7820aa42b122c07f521389be132a908c6272419483e0a7831ca41b0e2c2938710a417105405651c38202470a82ec56f20b948262848706a40f1bdc34c82c520421c3a902c657091d480e37d911ca403196407a4f9581ae3e528ffc1f7054547f6162832905c547ee1f58468a33f147c8cf460f8a12183a75ac61b1d6947e610190328e7b1cf43ef51cd8a4647328fbc37f0e1d47d62f9859f0c2947ce41f91a8a3e30dbc3388704a3df096c1ce82a6a3db397c18f51eb83960bb28f4c6270e21479e0e58244a3cb0b1c17851e38b423ea28f0c7b51079477e34a812f063d477629391a0a3b712ac3dcc4ef088d109e3dc8426a3b3048c25551d783ca0c228eac5a507ad474e2e5820aa34f1a6438791a70dbd47464208710a39f121c07f47e98efe1fa2417c749105d473634b870ea397046c17851c983960bba8e3c483099147161f3857ea387197c17851c180f200b28dfc3e9029a13328dec38b0e1e46ee792818ea37306fc13e51b7815e46d62ff8280a3670d5413f51b18906129a8d7c34f04fd46b60578180a35714143338704a353199c79a51a78e86211a8d2c38f054d468e350870ea3430e148cfc6990e1d467616287748f731ee441e519b90761d0c371519984fa465e12f8614a32b12ac253919380a642428c8c59f0d1638be2ba86149b4704bc34a831c9b2b07dc15041dd8b3a07726c9ce2f1b2a01b40358d929b2b38bc6d180691b2938be02e805f00c238ba8c7c5952265463602381dea31708a489951898b36178a7d5d14f05ba3eaa8c3c59922f5461602d8086a26344c43c5808e87b3166c1ec51838e9a1f0440051818b7a07c28bfcff7226503d607a82d2a1fb01e487e517d80663fdc8b0517b8b7e1bac2f051798a5a1c5a8bbc59d0bc5406e24a901a8f9b12cc17b87cc9cbf01e472f5175813607b48b9c0dd22e304c439a516f8e9a1f0440d516d809a077a8aec5a922b945ae115859305c2021c3c581c6a2d308fc0f046558caa0b4a8b3c755010d459602885a705d607828b1c04f07a945862c491328bf709c44d742678bf6099a8afc03100b6022a8aec0551f51440e88181c6a2b710641e25159852a112a8abc59b1049129602984a4904b013c4125113806a3fc2230c23f2225117622e8460a0b316dc82c514f85ba453a8aac5990dd6177a8a9c41922a316541e2514f8b26071a8a6c3f107c1436e2ca90daa29716d48a4c0311fe1451e09182f0a28b103c2fe5143858e0c727d5cfab0675440e881810ea283022c7ff81f0a27f1f541f0513d80fa444a89dc5d1041944e639891378eb202ea89ac065225944ce01c82711fad44c601f82db038d44be25983e483e701a417e81f2a25b026c6f8512b87de01ac82d4fa180820fbc0e38fa1207944a616383950639449e26e84caa24b1674891c5c30bc544860a180fea23f16740ef511d8906420288dc06d0b7a416288ccfab067d445e166831ca22b16fc2ef51138b8a1674888c20f041a078479f81dea21f16a40f0510d869e0a0239cc75d0e71442e2d481dea21314bc84551078a5e131a882c075012d440e3b6878ea203012404b444b8b62089c0f84445888a138422550ff8b7a01b41479000a1fb0a7c7f9c5cb1f19397e14f8ff29c53397c71450fb872e0c7287cc7f70a8143de1c683a8a1eb15043d987f88fa3019c83f82910fa143ce16382eca1df098c2bf42118c963972072c21121c1038e072800701c543a627684f708cd416e2d7858720b5438e2b68614a1c314dc0cc4f758b1a026c01d827501763dd41e250578dd6415a86fc40d088107d63cd81f4a11f01a484750d789b61dda854c50f095142562f9880aa093161436d85d89fab00ec7ea501b8b220f1a3e6c1f30f9a0f8a72dc76301c1393629b83970331391614681f08ecb1d940704e27809238562cd83d69be30a3480d47c59be6412472d8e150f8a010c0b28e2d1c4e43a46f84e279c9a389c72282fd051a283484a89e6a09343cc72e4e5f8972399a72dc0751e823ebc3e28043048e025a724c46b081a029e05380ce9c57283409d8a309c2b397486b87c5008639740b38e2b200e166c7d48e1507ad38b612090ca9c2b145472e900702ca38a423490650b7e12ac85490e921c6385473390e11cb138ae3e280431cba01d47d79049012d38967248e510442390a711c5590789) (ReplayFast.packedGroup 6 0x26c03390989a4f116482d806717b53476116916099bf07741ad817502ee3e9c13e8641180a17cc2d086190866330e3258bf0997b11446864c7b88660242638c5f320051f0e6a08d450f8634fa4a5c17502ee252c4a6802c98731684600457d82ea05dc2bd857c980310cc1eb4be18446023258fc17502ee422258ac2ff163d22ee21089d28b0708e493041dd83ba3582160c05d010d077645d835b0502337c0ee8b1509e613940248045095213dc2248047058209d45f0842516e631c40b88a8906ae160a5f0c4f309ca012402284a904ea00bc6b88c6b17c234744e94be18b1e06bc13a84511a1a2f848c58cf097c30ebc3c4878d0eba1164624809b00ce02e44ea81050e612c560ee8bf6922f026c05d458382160bb45ab42c197b201240238045227e191c61782c10b7e455461d42c1982e306c61184e506ae13cc61c82f3095e35fa0eecc2b19be22ec0ee82c10b06245c323845918a9245e030802f0c8e245c68c8055196608ac0e28b13a2ce1e4248bc3f11ee9160e01784511a6608e42c1874f08b2461462545838b0613dc0ba84ed09ca13cc0bb8f711f3a07146568fa71a1a10941fe83c491fb45843c8875508c64614627475187fe118c69942c183ba19243238d4c83bb337c45d802f03ba163c11591330f221d543a8868f0456163c89987910eaa1e343ae8275005e021c003805b0176108c160475183ba337c45d84510456163c89987910eaa00bc697868f80c2021a346cd2f07ea3522160cc4f08c634aa0eec275117600bc1ad828109ee05d427284f302ee0b040ee82130d1a3e9c028859d03a211243a888fd084a33c4665805f010e1d343e0900f1a4e194437384a90d1d23f60b88a8916ae139427988fd18e11d4627284f7089205c427984af0ea22d5c5448b7516e61e8e338810b18f51d462128cf11a4a31ac16f860916b51a36042824483bb0b0413a808519be0d6c14081dd17c216fc27b84e5162a182458691890891077666f88bb06b60a0427b817509ca05dc7d380510b3a0774224868d04ea331c678821f122d1a3613a8357046a1d42160c27519be22ec1ad828109ee05d4272835702ee496411a868d05823e9c028859d03ba11243a8c2f1161a45ec2128d28858316fc1068287041e397c11a827506ae31046008cc301361d448c38cbd0f460bbc58982c106662c1a346d25919be16fc13a88bb005e006c27284f3047e498c620925d0136496c3a7875b017610642128ca900a6166c3468fbd200619ec255526388b2192472e525da4b2337c2df8275117600bc620809b24b61d3c3ad80bb084a32a43468cbd0c5a3e3292dc235005e461265ec6d3046a09d401782f718021d3c3a9875b0f5a02ec2128ca900a6319419d82df19861bac65e52599f7632927bac4251ee935fe24a82e116b135c66b8805500922f726b8cbe9008e32a266fc63d1ac932d62298d549867148491e4c01805e13dc27684e509e6021c030805d195a32040a78f40922f109458648ff8176001c04348fd821612a45b948fb8b8a083245dc35b050205d40bb8c0111f606dc7d38d37005a23f445d827524b122ee27284f708920d6c0b88351186635fc47f82a319be0a3c48b80b7117523fe11f86411ae123f61ad828111f605dc0ba81b710ce00b247dcc0106b60a040ba835102ee496c47d82a3037200b489f886691f744fc0ba817711f6498c47f8d7f196a0a3c66f81b9005a15c447e820d1ae2084c92e48ff91fe10949325269876e11ba932c17502ee49a4016856b07ae4992934c3b524cb18f469052639866496631e8c36a27f44fc92c8c32a4b730041ad828109ee05d41a884e502ee11241da802d03720a8c822911f11f644fc9328c32a27f09c413a8cb4a23f447c148828d19c5447e27b84ed09ca13cc621828f1f4541160bb817301e130061ad828109ee05d41a884e502ee496c600913f0542447c93181b71f4e34dc0168449076e49a460f8c1518463094032904507de0fc4617824317b149a613a926911f5498e1a8835b0502496c89f82a1180213dc0ba84e502ee499413a926311f600b41da844924d323fc212926799960a346245265983e305460d828d04e623ea931c35b0502300413a8862a23f496c88f8275056a23ea69bc17502ee34da88fc213223d44fe600835b050213dc2728459088e44fa88fcc1f042a088460d911f185d44fe22c817502ee44fc13a88ff1a3a0ed4016856b07ad44fe22c8649185135467ff808a9a6f077c0db8569005924061be83a491ff05d40bb88ff120200b268ecd1d0846107c6114d1d985210946884be19a3a08541158be09a3b328c10f8bdc98b33164116822119453166659821519b530061ad828102ea05dc600802d186606dc65a827110c530061ad828124b6337c61984f709ca0ed41db84491a3a34dc01d85bd00da300465a82710b2a08544808fd708421e246a887c11c8a116462c4c0199be0edc69b85bd076a347401d856903be084c89f8d71048630041f88ff0a27f084c66f83b71a6e01b42de83b51a3a0fbc89f806d0b7a05dc0b9879b21aa07c462c828701e1497e2e9824ca4b705d40bb81b9005a0ed41db856924b630cc68e8d370076497c65a81df042608f411f8c011ae20ff4930c5af1fe1497e2b485cb04e223f46b8925d0426178a92ec3b51a3a1654138803b076e34dc47782411802))) (q (q (ReplayFast.packedGroup 6 0x9c40448aab19490226044874d0f821d3c1388269006202440ee85830e7225142cb8235128e15748a58aab17333d8465c4aab84d213dc0ba84ed09ca05dc7d3844314f7427c232455d9ee209c413484f702ea05c4272817719563e9c2218d0d213e0eb41e28d3b0aba164482c8d3f199e416c11f8c6d14f602c47104947846a02442c18739128a13dc0ba84e502ee018402f8ccf19563e9c11f84431665022639c808900c233cc11a808e811300c4044494589ee05d40b884e502ee30bc5fe8d4d1a6600c41fa83af00c242245cc8271196606dc7d384431a322aac4a28947016200b40288c7720e238867b88735020a0f0a5cccc2f17fa3534699908900c20fd401884f702ea05c427281771c4232cc0db8fa7088634645558b6f128e00b402881d518ee2e6408580890f8e0f0a710c06107ea00c4710508980c20fd4018817502ee108468c8fa7196638861158d71a0ea45fa39cc0910b0635c46a687390c8635d239cc0910b0635c45fe8d4d185e13dc2728739088634641fd8e20906f0fec8448d268e7307742f985831ae230bc0bb8175076e20dc0dc802d06b616847d3827d196606bc138861900a631dc5fe8c2f005e05c420c83cd08c631544ea897910ca016c04d8917020a1ce26b8c837012207741ad85971ae217cc932823f24d709f430b52658b2e17cc2e884f709ca46242218614a4bb34541fd8d489ae302446b88d48a4b3155c1d481aca37b149c8de50db829e05a26b8c6431ac920de5fb917b106e30aa5f2c08b1ffe416241bcd71076e20dc2e18be50062024427b84e50886436c92c925b24b9498e3218d10a4bb334c1fd8ccaa4b7017c3c99058a4b335541fd8d20a1b707742cb835b02ea05dc2f986190bc609f40e681b7005935c6048883703ba165c27b84e517ca110c86380311ae2017c045874d0f8241646b250899ed6436a5f2c83702ea05dc7d38be49ae3334c3218ce297cb170c1229188906f02442c1835b02ea05dc6178bfd1a9a336c10f88371a323e9c13e8cb3049217ea41bc6431aea017c10f803108420fec045874f0e9a3dc43e083c50ab2205484440918b0635745f2809109ee13b441b85c308dd20de5f2835b012220dc13e81dd0b2e35c49255161983e338c66787d1188535c60db817502ee0edc6b8802c9e7300c401a8c2297cb05dc1ad883704fa02441a8817301e23eec1514837812207745f28bf70b2e0d6c1a8883705460a9c2e285e30bbe07dc79c845301ae13b41a884f302e60ea4391871f0dd2213c2638a0d133e28cc51c8a310a421a848de4837812207745f28bf722c2165c2ff817502e20d4427284f302ee05cc822916724b2447c8bd886b132e25ec43689b1249600b42e183a9048a11ec8aa81d113de129c4f989e10a4227ac3388836a4b313dc276835106ae17147c685df07521ba418e846f029e3eba925c4f709da11ba8bdc21f046a331a8b3d167056e0ac44e75167a2ce27227c2cf850c2d459e15e89e4a2c315940ee515b8b6a3fc289fc22b226708d46524f3988a6213c79c8a1c97cb10cc2b247a384522f92048c1dd0be61e8c04890998b2e185a6e9c0330062306a693c22b231d02460ee87a318f6160c6178bfd1a3200c44a780911966463c2ca87910eaa349c8bf915f00c24262693c3f11ba502465fe8d270122018402d90999a6642262318c548123168c0488419129e31ec68c808b0e9e3dc41e2855908a23fc4699505b80a2492a3d1c5830f4635726e9c4511a65253e11a8cfe8f4716fc0ee85f306b609f469384ed06a2253c82d87a30e2e374a3d1c4f30b7e05dc0ba835b04fa3e9c0ee85a3036e17cc27283570dd6129c32e87a30afd374e7dd8dd28f47006c37585bf03ba0d6c13e85a30f45416e2df85a30bbd3dd609681689ba70d6c1a886371aff1164150494f8b7e07741ad827d0b46177c2df81dd06b609f42d18d2702ee05d47d381b709ca13cc37384a71afe00b43d1c7a31e92178a3d1c17502e204b44a4894f12461e8c4614d7f8b7e35c60e685e29a4f05dc0ba8fa708a223f65fb884f9a2a0fc4697458383ba0d6c0ba81770b06213c47e8bed1f4e09f463d4bed88a22fb41fe83f719792fb65f683ef17d123f65fb817702ea160c6618fa7109e08e41ff83f71852374c72e88fd1a55330e66183fd07fe3442661cbf107f22fa2606c6411a412f6e3a780868b07160c427c6411ac9206e3208d3a8b072f6c6938cc30b0600c40bb81751f4e07742d181b7047205c42f98c0d197a0eb42c3845908a2312c04d805b22be1d3c3a68f710eb61f0440383c7078a206c07084910832333c14386190b96083413481cd039602e4016812d18da0414085884f0e6930365ed8d27198630342c1c17702ea3e9c6118641186e00d42c14cc39a4e2f6c3208cc3183630dc019858388a2160c6124cdf984631ee2d08c7a99872f6c11c803119be330c6574d298c9630a2693c64b1a91337e93082390ba613dc27684e509e632b48be864100be016c69d8ccf1896093c72f4cc3847245f4320805b1aca118c628461d8aea1872606c0310b05301627b84ed08c92f6e5ed864118091f4604d87d097b72f6c604c23717c92f6e0ee8c1119be2fa45ec8cc3007611445f685af1a5230342d785f30b0e11646938bdb0daa019c60483e10b3e1f3c30a8f7122b534a62f985c70e26116431b8bdb050e) (ReplayFast.packedGroup 6 0x2242c1885f0bf6084c27b835b09da0d4413e823d14f624546868ccb0b5e01b445d885f199611648968c4894f70edc66d8d330b7a01b453d8459225a315253dc3b709ee0d6c2768351117524561db835b06a229ec1519045223e24541f7881a94f70edc22c8a8707de333c62585b1226929d60328df0928f07741ad81b70af220da42fc5a1009230022fdc9470bf606dc0dc8c5910b917ee53d835b0112217c023827d16a6011453a85fb182d29d627984e5008a12a40238a7504e230aa53ac17106ae2c3c53a810b05da2c1a5a9c047195d29ee044885f008e29ec11b822d1949217e53d817502ee00b442f823719f529ee6ae894783ba13dc1ad84ed06a2165c2f185bf0b8a170c45dc2a3208a11ba436cb1b05762d4a2c1c08903ba160c45d894710da35341208a7a90db02242c181b917e2251c688817502ee2e644368047005a0edc69583ef11ee08dc67b486d928e160c45d8b99011206e45f88d1103ba17cc27b84e508860d6c279827d16de3974116886d161a011458583bf0c322c3c2cf84ae973302242c181b917e2077445d85f309ee1394221835b02ea05dc11e827d012a00b42b48618928f02242c181b917e205d40bb89471732084c120823d17b20edc611c09500592f663258d19196634cc210803b04e216547eb83ed1ed60f125ccc64b03ba160c45d8d5d14f7397c27b84ed14f5251e2c188bb03ba13dc27689471cbe192c6178a7ba4ca119a4a3c0890b0609044a348bb94f622ec6178b718c8230da45dc0890b0606e45f88a7b16e208f4611835b04fa13dc2728443047a06e45f88171173231dc45d83f917b12dc653d8b71184735543208d4c96e302242c181b909ee05d4276817716e2011c6114b718112160c53d8b7109ee13940dc8bf108860d6c13e8947117631de9318d20984700b41db846496e309a46118b7116dd308e0238d3697b309c46594b71928e09c47354a7b89ee02242c181dd09da165c12085c5041e29ec2324b6f985209c472e4945928a308a53dc35106ae439c2f28757829e1adc18e458386b60d440bb81730eae160c15180f08b071d5c5b8858311da2dbc3258d3291df13dc27684e509e630941388cac8eaf0d6c477827d0b06077453d8757223e1f5c5ec8be91a3a1e443e5902f1faa499a5f4cc55051a336a5eccca3051a31023abc35b11de09f40ee8bd90ad61d5a5ecc58314f60d441ad82a111de09f404481dd09ee13945f8844317d22f644e4827119520fe46594bd989ee13b45ec4bf182ea05dc1da804900592fa653d835b11de09f427b817109ca110c5cc4bd9a13e11aa53dc35b16e223bc13e85830112077427b817509da13940bb8c25076e11ac5ec802d0092110c53d4bd986a20d6c1508c1f182a0a344354b7187b60d6c477827d0b06022427b84e5185630145b78b7108862f641f983ed1a312f660b88b99945a260c05b89d096e3012454383f31ab92dbe0ee85f306b623bc13e9098950f05d40bb888094f7427c4a3c64b185d25161388ca891df05dc0ba8fa709ee1394221808903ba05dc0ba81b7008e00b42bb87398b4618522c1c7391a56160c476c35b06a205dc0b980f108c60a8a436c17502ee23b4477802c906f09f430c473999a602240ba817702e6160c07882870e7206dc7d380471a2200b441b821d19ed20de2de806d03e2217c3cd82430faa35341f7900c8e7316f40368c2901120d6c0ba817704fa3974138821510c6219c0f8802d0f2a01247ce918f1a21160e6698c2901120d6c0ba835102ee0a84627828d10da21ac016804704fa397413889c881230f6c6024089812202245f887391a56018453d8c290b06251427b84ed08ca119c41b906119a6397c4a382131ae2397241bc0910e7202243468bf0811307742c180910e72251427b835b02ea13b40bb8089083220dc53d846508ce427c13e8fa7109e251c54384211a1a2aae8308cca950f30948308c1e94f705d40bb8dd31f4e3ce241bc0890832160c0488739128a077427b835b02ea13b40bb8bd908422fa47d3827d14f502260ee858301221ce44a2859709ee05d42728177011220dc5ee8fa70886431c6024947847e397a41bc739012213dc276846506b606fc13e81dd0b06024439c89450faf165c7b041c1848a178a044c0910e721a3404885830e7225140448c250382087c1158c1f1f76306a0e0c06102ea05dc0e08c1b1f4e3ce4611855d81161d3c7b89075078907060ee859706b606fc13e86431ec230da044c58301221ce44a281dd09ee0d6c27280310aba06fc115883704fa02242218d0d213e452c6904089811215741ad81bf04fa2dbc1da835b037e09f404881dd0b061ce44a2859702ea05dc0e0802d0eaf15e430b41c186b606fc13e822b00621ce40b88053079a2a1c5b8875718da042c047878b03811d5e115803100c235c22aec0910b061ce44a281dd09ee0d6c27684e509e6157413e8cad2266165c8a58b988abb00c404881dd0b061ce44a284f702ea13940bb8fa7088615746868757042608fc6678cf300be1f0e045874f0e9a3dc43e083c50786403c2c884910f851d5e599821f1f76333a2aec09100621ce4030855d0fae1d5c0458213043e08d427b84ed08ca119c72f8cc68abb02442c18739128a01840bb81751f4e00c42ae8fbb201a0f847118cca8abb01848374089812207742c18739128a)) (q (ReplayFast.packedGroup 6 0x20923fac7f50c96202447780df88a2334c02f8c9d08a2118c06f8c4e91df1fd4225c64b101232744a2911f11de016c045874d0f82112c69b47f581ba20241db8b6f0096192c3fa8c6f0c82114463c47f5993a20241db8b6f01ba01343258d61011e1d3c7b88f9d16e2406c55f85f308a239746ac87f50b3e415255fc3b716de0134042835b06a22514153824f1185251606b88ef8c8213dc27684e509e632d47d1481b995209345ee480981ba202440d802f006a192c4778d609037192c40d8945157d2dc620c87d110292afe6b08c771a55206e6b085f3193a004c5b8881b08322afc7b887d10c9620525b8c04d0026327427b84ed09ca13cc1348abf1f3a1fd44a28cac957f2a1c3a7808a950f05dc0b9806100be016c6678c4b053e03c240dc04d0096013c64e881b0e9e023a40dcc9d1ac23e7440d8c6b195216240e3861905c2167c692481b9ee235844a28c6d203634fc2cf861890130374404881b128b327493048f384d2034a477d017102b10ec21f8d1090133584017803500661904404475189ee05c427684e509e605dc65687511a1920260b881771a4232e43a8c43f07c709ec06940dfa2de022a06ec08901ba01e406f8d37193a022406e807901be358465283e30ea220240188b709013022402c8c9d01161d343e0844b051e35923a8c08900b230bc66d8d7500622f921f1cc7b07c635c469943e387ee202206fc0dd08b2022406e8079194a037c1f18d33185e336c018906087c7329406e80df193a41ec64e8ca501ba037c1f185af1fe200c469443e3993a329406e80df07c63584044807700f2333c645904b1a82171c4778d4487c7022403c8059050e0f8c6998ccf20f6112a1f1c08900b20f8c6178cdb006216f48a043e3811201643258c2919a600c46a8844a81bf1d446a683f71a550376652808900b2008c64e8d6101ba168c1f18d331896309404d80311012457c3a7874d0eb61f0440390d5199e01f464580df01c20a1c1488d3b0be6172c801881503fa016427684f311e6134471548159ac2168c04485f30026077c13480bb08321852404c3ff1a560ff467f8d0c87c7022402c8c9d07c60fdc2d791490b5e0fdc7f28a8718411f462c383c487c7022402c8c9d185e31540188d7101161d343e083e3192601f466d85bd10290f8e6b08c55185e02246b887d11aea17cc02c8c9d0062022c3a688071fba026c06e85a3194a008c042812f1012020c6bd85cb20060f8c14388f38be618dc35d86b91c56037a477c5f320210f8e6b88059193a00c4045874d100e432206ecca50112016464e8d6106b60d440b990051ba631ec045874f0e9a3e747ee88ef075e251414382a104060a9c03e81f901ba32cc6178c55192606bc8bf827101361cd42ac8abf02660f8a06ec3af0112016464e8dd301161d344038fdd200a16bc1f18cdf1882306c640809b01ba04cc09d88f30e61337e0448059193a16bc6b0917d0c96444c66f8c2891df34cc47787f5195525164a28c9d1ba635846528c7b24c202240428249040201f402c8c9d1ba635846528c7b01161d347ee874f1f3a00846598c2f18aa324c8c7917f0fa2202468c85931aea35ec84a8d7898f740146b88d3307fe0ff46958d0d18f6206a6b8c3f71ab92516652894524953556620907f1971251665290e91ac2401463d8c9d1aaa2c14477894507e22c6a6aad005056226ba652c089010202141268ca49a6f336c3208ce29a3b3df43834cff88663e7a652c08900f6020464e8ca517d226e488f83ff08a2331e669828d189d32961a8808900f60d6c04082a1136132766528c9d17ed32963d1894f8472253a3d1cc9d0f462fdc7dd917a84170d6c1a88079054e082a5eec04d19491e8e64e913f0f462f72652c5a304f6077a64ecc9d194633ec716821d19ad327664e8ca38026010c0444c9d993a33fc10990cb043a336a64ec213219608dc1108cc698ef10ec80b48bb82ea05dc45d4c6382ea05dc2bb85790059316627b84ed110301bc4404c238b260b848814c17843e0a3417e91851ffe07b2600c04f086a405a5ecc35b02e205dc06780d1009a09fa5ccc043012d2dbe0ba8177037202040164b538b2a01047fb8fd6963309fc587c4f702e213940bb80d1019a013c2204a878476023a53dc28d13d1252e293818e8ea30fd43a849499aaa416466949478a1a0dd4383492382761a8464e48e19e520e92461c0812275220603a8466906f0e8c0d645fb8632087417e8b188b073d8c08741dd8b7a0f92044c1dd0112160c42f85fb06b6220413e81cd163e073c0db857d106e18442bf83b7048608f40e5817109da0d441ab84f302e605940b38f7f122a0c64264894911862384491892b1296042c09d8c6291030774044858310be17ec0ba8177128e06dc0238243005a0edc42f817502ee2454440494783ba02242c1885f0bf605d40bb8947128a218c4338c22928f30ac01d80890b06077442f85fb042620dc53d8caf0832463c138878d0eba245c4a34a7b93a209c465749478112160c0ee885f0bf631441ad8351208a116422982a30482245241bc58303ba022441b885f012a17ea48acd151aba0fbc697483782ea05dc41b88bb8ad215ac016483783ba02242c1885f0bf60d6c0ba8177128e00b42bb88bb048620da45dc17702ea251c016857703ba1864615817702ea251c01683b703ba) (q (ReplayFast.packedGroup 6 0x13243e2808f122a16fc925408f82ee05c40668269202e106464e808f01b9034e6b08ca3210a0f8c63b820b0422025c06983b716de091a069d0171ac205dc0b880cd04d210641f18c9d122a034c6598d19011f165404742119946358463b8c588417328c80b8d6102ee05c406686110c2631dc2ef820b042207e460242119ac2328c63b901702ee05c406686110c26177c1058e2d02ea13b41a8835709e605cc108802d07861ba4263831b02be0f8438f83c487c305cc0ba84f309da131c1a883570636057c1e18171035a1c741e2c17310b6226443b8923116d0f0e0b884ed06a213940b99258842305c4276835109ca05cc92c8d6102ee05c406690170c26177c0ba84ed06a20d5c27981730dd2131c18d815f10ea323c66b82fd060a3422105cca31c5a13dc1ad84ed06a213cc03a8ff511da0a8423586370d5e07060b284ca81bb3434665909d1891034e0b88177019e1064066826901a6161c047821081a7192c688409180da1fd2047c0410b69023602085951fad022e27b84ed00de11ba042cd61011a0214045884f18721a32045c08d01ba358427b835b09da0d441db8b6f0116022403d82a1101211ac1db808d16de335c64e80dd076e02345b7808b011201fc03d8d6106a20d6c150880907c2023c02c8c8f182e33ea047cc4324b6316a045c3b7011a2dbc045807b11d9022e0428d61210a022c228925c811713dc276846b1ac2023463b4085811a358464e835b02ea0d440bb808507c2023c1db8b6f08a60a84228911f122200b402c807f18ee0d441ad82a1223e243c489835701161d3c3a687c1100e024482c8c1f1886320c40a83191705024627b84ed09ca13cc61b8ce31f4645d464b408f89da024427284f709e6358406e808d010a30e4686808f184a0f8464e808900b2022c3a78f9d1a4e32b43a987ad0e9a1f042cb89451a76416466785c5047e45a410585e105aa0bdc369833b19e5023e63b8d60810b13dc276808508ca02140488d6101ba1574069881b195617140dc808d0b2e32742f9808f1a1a0ed42be857e811f023c02c8a8681a70244042855d011a358464e817102ee333c02f81c1037e09ec3a880d3006a33cc20c87c2838302140488ccf00be15740468d61193a32ac047843f1a19023e019808b0e9e3dc40b8817716a6023c8a84085876e02340bb8175078600b404683b716de03746b081b70b86165c04281c08787157406e8d61210e0edc0468b6f193a0d6c0b8835102ee016403f807b0542202488f88ef04f6034c20c8831006a022c3a7874d1ee21f041e183c511e612442ac905703e233b2418cc891996348467885b7106123ce01a83c50ab216440f88ce6901300842e183b70b2e17cc31b857f1012177a477c8ef0c8634444a480351aa123be0b88177197234840198b53011609a43a780d31ee2454a2aec8f3193a0234048808911de157402c8d6101ba165c612803101161d343e090e900f2333c82c90c71a7525160fc808891e732740468091011223bc2ae80590046358406e859706b60d445b7807f00f60f5c1508f3901161d3c4798c1f1832305460b8c2091e70d5c1a8831902e623cc6658c8318860eb4210809b110e26848b88a0e91e729ec4798c89128a30fa53dccf1188a25162108a7a91e70d441ab82fd182e0c646248421141d23be02c80231a5630a45b7807f00f600c46698c8d189e305c67b455d9fb602240108023011a358406e859706b60d442ae85c316de01ec15089e7223e17cc31b857f101242922aec089012203746b081f90c8634ea048c091006230ac6b0808d012200cc01a855d195210fe21f90168abb358404683e382e205dc13d80cc87c300cc01a817102ee30e479c8ca908760f8a048c08d1ac20f8463b855d0121206e11f8bdc8abb0f841ed8d6101ba165c64e84ed0be6185430b8419087610fc134827b0aba187c40d806116a62aaa40dc17702e60a7c03c80f08abb01842ae8ca88afb07e42be4815813645ca1f0c08907b603746b081f90122358406e83db011207e40308c9d01161d343e0808d18720f8440a806101161d347ee8fbb1aaa1d3c7ce8c2b231e345240ac3db22c2447c8c043e1811201e4830881483f30084011859706b60d442f985bf0afe178c2ef88090c6e0f8422c81f905412026276835106ae13cc353871722aa19721f0c4f709da0f8431b45b5878a3dac7eb43e181da119a047c41911e502366b0808f1012206c0098089009a00bc64e84f702e213b4232843b01a209a46978061011a1d3c3a68f9d1fba0f842ac85b51fae32e240dc0130112013c42748099ac203740098809011120568ad8ce28feb16f4800408f81ba02146b0808f03ca1fd2404c5970be6037e30a80c90c2d023e0098089009a037c0278c9d011e34546578cfb0b2a44c2047c0df00260224026804b18ca013c6358595005e32740b8808f0e9e3dc47ce91511fae106413480d08feb170c0098089009a091486c40df99ae03740098faf0b8602240278d610b2e0d6c1a8835724ba3e2c2ef87571ef103760428d6101ba037c8428d5d07fa330c5f68c0c889706dc026802c81bf357406e80851ac205c40bb8809076e192c06f802f006a00cc5b788151036034c477827b1cb9037e325880901ba1fd422580df076e0f6c5b7804f197a3442225c0dd10121fd41db844b16de013c60648ef8b42) (ReplayFast.packedGroup 6 0x1034237514d89ea11ba8a5c5c10e3545267e786cf050144fe2978464a27b0bb41aa827c9a5714bc6954cb58a2e32d289dc36109ea02b2106c5cf00f2083289ac5c10d9144ce1ba8f3b0efe47ca898c06f012e0054078512d891e13e221ec5350afa10f438c511f8a4a0e2c602813b2001444e1c491cca2170b9c1b051039cee36ac1178e4a9fab0dd47ea50fb808609f2792c25b05423d7c06b86211e4a252a878c2a70542172c877c073041d4396127824700e6409a7f9c0731fe53c96792920c9a670e7469950d58a4631e2866c0c504f9432e35b815b063933ce28b8cf2a19314242118706a173032c28c90c4a14b41942644209a42e3de4104807d099941e61638fbf1e7e1bf483c509f9e763cd408082f2a12b14548ed41998a720e7c0cc508986d21c12843c6c30e3541fe34a91bca0f705845b85079858e3cfc1ca86ff195541de342907582460bd2654cca905d934ce318862b1a6541c634181d305e941be206915d089134ee1318d3a9a5734ac26450618baa1b8a82dc4130c5217f282bc04f019941560e882eca097074417a4d718d2a420a0cccd71033233da81dc1f71029406e283817ea01b3f940d6500599ae212a53dc34d06aa29ea801cc1920033c940c64da39832368c0c64fff89be13bc2244ff782ca0f140d64ff1837a34da7d8c37f1f613e569068f9512953f960a48b709fb737c40d64f579e561de428685b51eae1c1a6a0c6351a813f5679587790a1a30542da870706aa46da7e1c11b19cd3f0637f825f06c13efe0eb868305dd3ec641a883f1f472e0c66b4fa1828a43327c1c06f012d339e0658ce69ef7075c34182f49aeb03ac6ba4f638396091a7b0c65f1e83120c7bd4f39815e3ec2794c50d0e0d337e66f89449e1f03b485c4ea982ea0b2479e4e458a1a0dd4722817c9cd7075408f82f49c9b04949204e459eb23cd2715c07d0419388e34482f09c430d541514df1828e2dc26e9c2f5188612b26cac5f304fd35e61aa82e704f935d6073802c9ae340944138079078935961cc9076833343f4413807d0331358629a87169ab30d541ad8d269aab0d541774d51877249a26a6c2cb0cb9351617782f100a2077a6a0c39d1f0534fe3578fbe9a77104c2fe4d37859200b2699cf3d1ea60b2c2bf4ce78a320612179c65f05e51b063608ce69a5713bc2324d25854634941534b0f89ca13dc58784469a530e7437d86c10d76349e7a990ef06c1349603c820e9a430b2c1b04d198ace158c3664d1199520bca686c07d104d195e32b857e9a1314d438a4cf78a720e7c38d4cf382520612678c6310afd339e35d857e99c7097c8a24cdf8d62420a66dc3791e95335e3a483a499a73cd4080865f0959333e292818e9997032c1404cc78c564512661c39706c132f609d8cb98a4a063265ac12901960612659c609241132be09184ac995b0b1c0a3831c995715fc35a8205063532a61aa8282994b0b9c14146b58d561ad42bf4ca3858e43ea64ec1cb049d325e297846a9927096c13f4c8d870a469a645c03d22d5322637b8fc2982f017c60b4c8386d2493a5f0c05f17c132062ca8fa098f708fc89e4c1f8d0a307a5f2c5a517c931e61c491e8950f1034543420b96de082a63bc061229931be1cc920e98db122c9144c6b812648ba632c483243d316e02f91588df3019472245f18df217c2399c1b30e6509660d9825888170ec420547a187621e82614c371185130662938c18980b0e146024be98a562fa2479c52b11e516d61ba85b48afb14d42be455d8a22157262cc075173131560369180989f14148f84c4b8b86462201fc03f2035312611090d4988b3c3c36a86d91d512dc629b8b7096df0edc5b74c4380aa442a620c0811e8130fe02a903a986f0e2c79388410a4e30640c68695025e132a617c39d0c6207ec7af4c2d894a48da615c4ff08ee150a614c50b24ad30967cf908504f930862aa847c824f049c0c24c1f858e40a260dc291241930661c5870e982b0dd428687791e5605f48e18f34981b07dc8194c058a46468a5f6c52d07321c5a5f4c40d08f611aa5f2c3d30a32490a5c1c5271e4e21040c683010e1d2dc61cd80ef03312d4e2e684bf1fe92afe28f854095571a142554a87a1e2110a53dc2c90fe9252691389458e5e1a4a489c51d107124466168c2b09f1243e0ad8e4c91e7144423d8556897b12f40c648ef8a720e7c38d814723da0f122c1c09b006e160a476c5210dee150c7e187f70c423c9c81180d7031d22de2a0884f9f821c3a418c3951b29206e34291d8902b051c1cb83189013072c13f47f585460a9c05191c08f8746cc1774751839646cc8e4468d86d246aa2dac50d02fd15f631786ad0e291576206847b088d13160bf877f107e1c1a236c6af0dd9112e03c902687c70f8c235443f80a6128c8f1443d8c5215fa217c74b031d0f8e367807b08c90f863569078878b0e7c87243c3885e10f427c4211a1ce14bc2cd84cf1c4e145424190aa8417166c1eb80811f523ebc0fcc515081a447206ec5c508d9034e0ba81770895022e2cf84c4810b02140458bf6811f34bc68a83ed1a91022e64e808f01120d44039835b00de0a84069808b00ea35845f480dd012626e206ec91510be331c1f98d2e81a7024c4d8408b811e022403a8d6103f201d4045408f9946358427684f318ee0f8c84280d3163e01d4039806f00e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd82999c56f0ac61a22998c4e108c94cbe03b806f02d14cb64cb899d0566264a995c68d06d23d2a994c995055e265a993c52106fa10ba184c37906114c96567832d15ad3a9e739828f1d4d48f6290837d24794c8e277846e9c470bc432892291c454c863f184d2a63f0d941b489dca5d3147425d5283803e004c096467b8cf64a0a794c3750ef23cac2da8f29015e4ba298dd31b07260ea298ecc791eaa32ca98dd0f714ba280c50a8a5b033e269c293836f223e29441d4835106a60e3c4f78c79108a3cac6598c4f147e07e452453199eaa1c1a98bc14b04060c7a98ac11d0309319628b8c64a6270a5c18a531180fa3e32987cc3f03c6168c220530d88fa11a2866c1cd219903e618880f8a617009400f80f08caf3d1c32b84f8a6130b4c1b053078bbe091a07cc0f9260b196416953038b3e1a4214dc14105354c063429146824f145c0628126a5ff0f9c26652a7872a4a9a97eca870c2d42ce0d890b303dd4bee1b48706a5f31aa424484c681ff122c07f835909f13f862e68fe0a5ef094c1b5873a8e130dbc384504b8ac6168c82552f588fa325a801c39503ee0e2c2938c0d20060c6a971c1cd25c54a5622c90c49e774a5479d52f384fa17cc39c52f1804e008407852ef873214d497386290e354bb63579050a5d71fbc35152e98bfe0a128cec38123394b9e29a857f0d8218bc38d52e58d864142971c0c904f94b861c9871f07514b7e32d848b05a54b76192928ca54b0e3c95252db8d3219d296cc2cf06354b5e0fb83951e494b560fb92d3872a3d7a931c37f24c54b464258710a59f0b4c32c86ee85a31bf41688360a59b009400b80cea59708f40b44f959e4e21047ca52c986c64ae2963d2911eb2313a870c14721c1212e1ba884aa58b073404a824e909721144258cd7a50e335a961c45921c14b0635b86f0a57f010c06752bd8ac618da95dc8350eee0db479d82d91e694ae61bf92b786660e92903c7bb10824732335c6990cd5475e025804302d1421e0a383c48cd70e1419482c502da149c60c91bd240e211c06b82510f4e475c15046638732421a2b0c6630cd6158295ac5c30afd0a660fb8831054a0d5414c521d872a07dc95a87871092306490686950c42487295ac38b0a4e252c0c692b381ae04bc95988309c43062c0979223181a1c4c71052b386aa3032943c375250d0a6e1668c0c81530a6c05452b18e3e1a4a185c3850d420c2c602473f8206041c39f4f858b3e3e12477c6b111dd4abe10182a0a55b09fc02692ab8b3a0782954c0d723df18d48f752a79e4e21046d183551f294a9612d8f57108a1e0c7ca52a38d6e053c25888c309994a862ce82848c7718ec383529f8bfe111294ec14f0a5e414294dc6810cf633c294cc5990d214a5e29b9050a52b0b8479a52938d021bca948c36d0a0e042c0be528f8f7a4a361bc83a4a5170e3c9454f9587163e52945c25b251532f61c18cbca51745bc31a8f5ea4930e6c92452898ef205f2887c055221d4a1e3bc8f2b1e760b7c79a468b8b321a2a942c38f07514a0e340857ea2bf14341ba915f0b694a06116822b1b5d49fe27484428e7b0eec1da84a68cf3013402582ec8ceb1cf43dd455b8cf2156c33a4cf18c5633c253dd24b14f549f62fa846ea4f70bc402882eea2db060c8b64b83870a2e0c3bb52798a4e0e2c0c6527787162e0a4a5c38b129549d628a844909de12ba939d259008e0bb26d5c2251b5549c629c80ef16e218d4841926f87d64542936c59d0b320bd2852c52f214949a631080d70549499e2ba856d0d9907662cf8616824b04940ec82f4a4cb173c3665263a00a1c4214cc71305314986130920aa4bb06ec0dc82a2a4873c3c921525b8a621c6a094ccf3025245b28ddd20d0716149c8dd525985da48a40ef52578b46185a927c2c70d0619f465550698dfe41a214cc2990635492e31686330afd45d62b6861682af21048ba86f7070605b4793884112960c0c06b877504a20a9a0a8c15702a200b2924c0ef16e2099c03e82a0a0770b1c81d5243854a4924101802c86070e142938c1906060632690c6fd1a41099e15382a10b96083a054c0a904cd393628c8e4c8bd319442f48688a483122c27c5055824a415291ac52f22a14716235846908264712865c397219540a63429028a43f1a1428b921ea2db48a48b682eca45f20d43834da38a4e0e2c79388411b4548a617685a705e1065e0cb80fa99870b1c661521f82523cba907c5090c121c221a5c7870695412e123824f00e63e3239ec841183107ae08f904a83d307ac0f4873ca413013c81b51f98d620c728f9c6cf002640da8f8cf371e6947b628a8440a3d3173436451db87ce11923b4c769021d47661638c6ea2bf1dfc8af51c389e2138c25451c1839648d28a5c5bf229546de3cf83a4a35f1a6c24084bd8a4a12f28d3c06f00e60a828d1c14b23f1463e8d783a8a3130754866518183aa43ea8bfc5cb0c6d45f67e08636a0071a540979002a2f708d411c821f1ce945d6310920ca2e70dd479d4d4d89121aa433e8d4ca2e31bac392500182ca1332604c38b0a4e40049064bfd9b8a08b46cf494f929e30245fe516f8c6a420c2e78d249e4b0e2c792516b88c613327abc3751ead45a61638318a13f0dd484f51619f9e0d82262c3750a1a13128afc83f0e11456e41a8841180945666ba90e0a2a71374270846ea2a3) (ReplayFast.packedGroup 6 0x370c76e8e1f00c2322a9e4c31126d317042f151039b863b741fa8ef09b3f440c11182171b3d42868508edc9cff3b8c73f934f1c6d4d7e01a8e8d182e38fa8a2cdc31d920fec77851199b860fc476450a19d920fb4778500b8a2a42c479784e709e2121432b914506aa0d3c18c87190da1401602f90a098ab0b7413981c2977718f47384b978cee157c0f943118b2e1ba41888b97176f19247844b979e123bc4228863d1e190c4618886e91db90c4636986e90b821b9c2ce859b0bba0c445768ec9172e1e243e0878f0f5a3c447568e6905ba01047d5833f05ee0adc8778c551d192e5e37486e70b3a165c2cd83111d922e5c5cfce611d4a3c14020914e972f39a45b3c27301192bb62cd86e91d921ba46e186e9038e3ab418885dd0b3a1b9c01a83f10da639a47888fab05ee4012550c6e91d591f0e16e8ec4864f125470f41c7838e0c9c5dd83270bba0afc59e43278dd21b9c2ce85970b3617740e387c3064e0afc4dc43278d2a2e5c19386b1177a2d9c5768c19108a1de47958c4f176e12b408e810122e62a825b3c14716e24d7a193cb31172e2e7c1938eac8f87402c784860b0f862d9a805c2bd057e1f0c58550059dba0fac7b78e3f05fa3a327b5d00523ed2d2e1f88e54968314a48e34b2589ce155a591d3af1731213e28f884e963b145425341c983920f22586c479145908be756822f1cd1071e0e383118dd2167475682291cd108be1178dc2838f1ba4373859d0b2e166c2ee8311161a160436984191d923c4458e8ec90ce23ab473483a3008244640e34b1d9cd23c447568041229e3dac1e44b0d961a18241d186d31e363ac47378ecb05ba010488c914e961b3c247348f111d5a182c16e8b0d0f862c8a563c6091e110c4637385970bba166c2ce831103562d0459e86d308fa11d472e8ee91dda3aec750860d05ba0efc046900b0ab50c462ee86e70b2e1ba459e859b0b3a4f745a5847906222d0c28a84ad094e0404277848308922d1c057851d03062a049b4817b0a7f3da429f4311969613f459e847906222d3c1c986b105522cb45a3851d0a7e1fdc7938cbd033e2b1a188c6951b524f247348f111d5a0e2c1c28b1d05ba2b1c5968b2516e20c4417753dd8dd223ca82fce671c52417a9edc50f1e5d34460e58d10a53f143429e8af71e69494648987f90ef23cac2da8947015e4a7a7f6d2510c2a1bfc7f6506ba2e641ac0c6432f8bae0cbc37153d986d22afc6d487f910063cac3a490890dae0e928a3c2c7228d29ee1658a7aa7af0adc4bd53d593024f4e15e8978a7a318bc29a8464a79f0e2c8e652b786c64ada810c6f704a6408463c53cd8a3a15029e5c07911f54f261c48da8a0571b948154cc784c6331a930c0e924c134ee3168d3aa36b0d6c8da808491db0e2c47647f5a4ba1fd2910c369244148e629392389a3b140468e51b786ce46da168c17505a14e8628f93a10a814f1e6d983f91b754f1617784a505d94f0e1b98704a7830dc40bf509b829e426a9dfc51f0a422b229dec1d505d94eee5b6924716b946de8db817ea243044c890538b8b364e2a57fc51f0a42147457f53b98a3e14844d653b79eb2183a415c37d105522de290838b116d4ed69ad85e4a76714bc264532389ce4c8a9d8c07f1fe94ebe00e801301991e063c08542a75b17442bf53ab895612a4343804f07ad4ea613285fca2f745ec1ea5383a70236cc9c18dbaa74f158c7fa53a589de138425553a386e205f2427c84f0a854e868e887f6a73f147c8fb50e1872e43829cec34d05dd4236846846e9b4b08541158da4a70f06dc9c342ad90c60ab4435539b86fe32229cccf9f09594e5e2808503131d2ab6280850315594e561aa82c71a494e4e06781d5236619e29c8c48702bd40561659014a71f0ff475d4cc382e6330a9c6c04f09594e2e0278fa8a7130d9c0bf5381a7023afc1f88ed2a70f06ec13f5385a70236cc9c1c3ef1b6d4e061fb83fd1d6d4d969b28992a6ff17fc0425121891644829bec979055e25ea9bdc2731cb94de60a79168a6934d244dc53779f3e0f4c39b85a505e94dd69ba8235046e36ea9bacdad04723a8a9b9c5990b3a0bba9b8c59b1f513aae28084fd17812f0e34c86a1178538c67188eab060a39ca9a2c69b1c794cc64ef89f5055e28aa558c50309fe13f4558517b80aa4d126d7c4dd266136a628f88b69b4345ec6d48221046e36826d4d17b1b5208746d7512d859244b230ec5670c3944b61ac82cb22594dbe9b78da7042a366a9b7c22b043e391a9b6c51908811d2e3a58994a6b706dc9ad474b92ea30a44d0418b8a421d2c0c5405783a2015a9b5c3d7003215fa9b4c5010a062a028c6c5a3231944861649120a6cf1a1c1774ab38a02140c27f8ab2a6cb265415c899ca02b19fc80a53638a0213fc52142eb988612a417584a6a6c3005400980f0a6bf26e450e82b313cd4d760809132956f140428184fd156d4d6e0dc8244a6b31de461453579da23b9c1fb8db8a6ab16841e946bb87321aec96c535380ea4d4602380968f031e040c6523b8a4248ec0c6534f85fa3eaa9a6c6c10e354d2e0238f82a68f047c9a3534988e626ea9a3c1131ae94d1602780531a214d0e994899ca683075c2cc87c2a67f3fd42b7848ea67b044c08f8f0ea67701dc03c9168a67327a415789d2a66f14048445335997a282a5dfc50109fe2efa69bcf531a6e)) (q (ReplayFast.packedGroup 6 0x2e2e37d900f05fe1e6c3ea859319322e261478b8797122e1c34b8b8a990f0d741a982a306b20c646648c8719ea341418284b9199933560db835906a60c6461c824d0b3a318437f86fd191615fc1db8cc509d613c41db84d106b20d4c18c86fb125625344a88c9f8d42342c67582fd193d33165fd8d3107e2345a630c6ff0dfa13ac37d85c10da2494c2bf4c39847a30e46308165198a33542e68c8b19df33b42288c1099db345c1fc8d4a99ab0d641a983190dfa13ac37d84f109921b442e38c10998b318461c8cd5187a33146984cd5847a0d641a9816506320d7427584f100ea132c86882a319b233f46b58d6705fe0a3c4f14ccd851e2e1a662c3f30c8e217a61ecd3107de345a61cc243047a33141098c390f82340466e8c3d02ca325261ec06910020bf482c8d3503da30f46bb4cc598721f041098165198a16c464881f319f9331611e8cd899431b6467e4c39847a084c4078c3918c1322e37f86fd036e0ed42d4857e98c3090c6af4c3d851a118c62b4c3b851e17ac8594c39808e1bfc37e81b718760edc2ec85a90afe172432386410c96360461c8d568bb31bfc1ae83530df617643208d050c96172431b8f8b19f117661db86ff09ea1bf41af84eb09c606dc61e8fe10afe16ac2e485d918bf190469145d98b0e19042ec86d91b0d311e3208d80987b168c2d38c3d0b62191c6704c3d8c8e41246c14c3b86ba0d4c6088c3b187a0a1c1508c470c96116466a4c47812234c261ecc3d19ea33243258cf908b242746234c3d8dfe1bec61e85c70c6d30f661e8d6b0db20bfc3a98587217a343a61eccd1199a33ac36c878a9877191c325885e982319046b3485f9ac6217c6a54b978b7a085437c8f3101192c4e1398dd491f301cc023823d012d20362d293da8f2711dc3048d1c8f1b18343058a428f17161c1f7903c8ea716c42ec459380d612e41f2455f86fe14049ec455b8c4e322224fc3730c16347222fc6fb1a65113e2908d1c88630e549a641c78bce071c9b443d9865a4a320e4c40d1f4905be2ca81c880171ba49e4816f0016082e1208e8c80171ba4005820b0677446476e420ba7921ba43738aa1001605bc88c91450416084c2298dc3006a38347888e8d230a3eec3a78e691f3a453a105c2131d9e39ec6da8eb91f76114c72b8dff03c700cc8c2878b229d05be36986e90dce2a849e4800b03c607947648f111de205bc88c8dc31dba0fac229935f1c1905be10982431cd201048a787890f82082c1f58edd0b7a01b437c905902dd082e9a78e3e83c7084c23891452142090c12083eb1d1a3b247888e691c7e010417e8069229e1e243e0905903da3c3414684631c19002e9e486e70dd2002c0e281e31e223a341208fbb2206370c73483eb1c7e082c02e80531916387a0f1c6e90016078c88193c90486084c55086e71e223b7473482dd0b260cec3c487c11002059471f433b8386462c1398de7210a3c220f1c6e91ada1ba4373800b038a3c440f183eb1c7e4f241098aa10da63bc4734915d09220cec16f8e1f093e0f6422f86431e190cee17e833b0f5210c43e0880c83c72a8437483eb1c7e0bf49e4821306221b4c16e859303c63ea4248833b08631eac3d4881d0f822e5a0f1c02f1f5507163748d6e80170ed418885c10dd2455c005845303c607141a986fd06ba1bfc63084510afe4dac6c481b7037210cc1418cc519de0aac6c28277052a23e20e2c1e30016114c1f5915715421ba40e28ca118be10b41058ced0862304403a8088886300c460b442d80a60bee0248168838b002c17d820b03890bee005821107d6414a0f1c00b08a60fac8ab86e70dd230f46f68c3b1ba2372c10880631b1a078c6ec8fbb0416375c0298c8b1b99078e8ab86e91542002c1f58dd118761b9c6f68c3d2792084c36981e505fa071401780551f56375a0e2c44f07d60c4437385c10dd23ea41eb8c39086210b42518f2f1f5e0084228900a8017455c9e4821315420c4437386e90da607140f1824310be002c6f68ddd1bae37a46ec82dd0b2609cc0e187890f8220040b28dd080170c440f180491f52455c42f93c904860a1436986e90dce2a840e2800b1d2a392c16e827120ee272a17cc03904e2245c7e8875f0ab21e448c5400b83c64f2412186e9001600e4734400b8622078c0248fa91c4e10649e486d30dd21b9c55081c504260be478884910da60b748a7878f0f5a207c3b6878d0eba1e243e0800b02ca39fa005c06d00150be69e482430dd239a20f1c6d30dd21b9c1888aa1279207148ab821321fa3a3402f8de700621e4c87e86e922ae379c36986e706222a849e48213038a078c0188e8d00be3c448ae8e6905132c4c8a741e3a1fa1ba48ab8de700621b4c373831115424f2410981c51d1a4f7420c805f1e2212441e680870e9e1d4c3ad876b1f3a20743d6914f1cd2416400582d503c609a448b816f9c1a02f622c8f0c8017002c0f885590abe19da005c33b05f60be4144855b067e1bd41b482af017602f40b7800b0a1a1dd4087877702f94f7678883d71f3e00bc734914f0f221d54017805f010d43f63748dc29fa31be448b87978eba1e5a47fcfd120cd07168ab821304823eec7348f1127ba014c1eb8c3908320714019914f0f1a1e443ae87550d1e00cc6ee827111fd07166c68dc7038a09c401c878d1f561d7417b89171b1e43f431e8dc8a7bb) (ReplayFast.packedGroup 6 0x17e6af8645000700fc02f800301ba34d43648bfe81bb02442ce892b17de43b406e8d3c8007017c01f80031a6a00fc67a859d03b6024437f86fd036e087c2bf823511ed087e67a835306b217042e28d430f163342001c92b00be16bc0ed809106ba0d4c10f87390006337210fc92b043e20b466e405f8b5e191c02f40dd808e188404884f509d63e0c237405f807e16ac6878d39012203745f7918d04d22f74613803b00be34d40ed858708321f443e4875d122e4d2c62640dd81222f74613803b00be34d42d181db0dfa08e43208d3d0b0e037420c8cd10fa21f1c80240dd91ee31c202fc09117ba309c2d181db0dfe17ec20c925704d203745f7805f1f76334202fc21f00be40143a7874d0eb61f0448b9059189a116469e40dd83b602441ae83530df603748768cd11a7a0a8c58d821d19e916ae0ed80910dfe1bf40db83b71256176468d8d7317ba168c6188b890afe00ec66e85ab0b9235dc1478951043e017c8a045d988a202441ae83530bb21ce4048822104724d4c5f145d983b606dc4078c470b462e242ec480f901e1f040db86411b02168c5c48ce51892114c62e482d81220d741a987399f16230a2d7c6ff170e1ce401f8d2d125616ba39cc7391aa516be3238d4e8b0f1bfc39c403f83b602442c38b35105a345c67e823719fa1b6c6b585af209220444078f710f823f7401f8bbd18ea2fec5f98cd91f1e44ac6484bf3a11e303a5f5c6fb0e492ef62d78c76966b161c6b58d690b4e2ef43728d6e95572cf459a86711641161e68b882d17d6161c6b3482d9556357a3c5c31b04463f622c3c58703b6024467e8ca1046e1e2c4078fdd105a336472f8bf2905b01b44164c0f82c632425f9c1db2176019c6294beb955619046af4bcf92a618244b04bcd844641b25dec0910dfa45948e1868895572aac048859d21da076c1ae83531f760a8c4f38baf8df6189c51c4b1b967e189c58d4aab812216748768aab03b602447dd8ce5043e26e25d6c28f16352aae0488bad26962aaa5d6c59d03b602441ae835321da3eec6038be305460a3c58d821d17cd2aae27583db01221674876914c8bf71bfc30a41db8bf6076c555915d19892e1e04884f509c6110c5ee844095572aac5c3809100a2048c9554bab975634c2555cb8701222aac2f34bab97f60fd46a54aab8bf6076c0488aab221e3312555c4e309e22aaa5c3cb870bf6076c5d98d34970f17ec0ed8bfb07ee34c22fdcb8706a601c4039809106b217ec67e831919b2089464882fd136917ee5c3806f09d601c403981db012213d45d585fb0b7e11ba2fdc35306ba0a8462b8cdd051a325466e835306b217ec6804bab970e008c37f86fd036e15fc2ce8d5e970f02449a8485f9a62357c1f9885e8f9b345c69883ed1a95076e0ed8b870d9302449a941db83b624ac3648d1b125602443e68c428d93076c1ff86c91756322a364c6c91a252e1e0ed8beb19161724603892b17fe18fc5f980910b53310c2d4835d19fe209414041db83b62e1c0db86fd0dfe0edc2bf8bab8b9230420edcb8707fa0ef467681db00ea2fea0edc1db008e2fea0edc5631fea114c2d18bfb076e02441ae84f5036e31640568281005a44840ed4b879256357a4a8d35317fd24ae0db859d190d024661c8091047e24ac4a885d11916345c6af83fd17f525464a88d30925725444958091047e34d437e86470c8234e469e85a3110a31c2495c091047e2e1c0db8b890b4624ac6a786471aa524ae6af864712552e2e3258d3497131bfc37e83b727592e1e324864b12a2024411f86fd1a6a35cc32183b70b4631c46bb495198722fec4a88091047e357a4a8c3f70b5e01841098fee8d8f1bf437d85cf0d8d253637e86fb23d100fe1f7803e9257114462346c988a2317a001c05f0d9234d422884531aee315c2db90590f3629d43aa80028d9343fc84e86c91aed1f3664585c91aee1f34618827b0c7a35ca3e6cc8b0b9235dc1ae80af050233fc3218d4e812330e4048824c8d93116462b40918f9a33f4275835306b213c40db859d190e02442ed85c10b7e0c6c36484c706a61bec3ea83a9125625345d78bab0d2e362a4a6c6fb065a2ef45e18d8a92571bec5d68bcf179a1a846c547d58df61c940d587268d930d641a9831b036e167464384eb09e21b246a184c717111b261fa8d6f0df61c940e2c5551a9502460db859d190e1f3467e8b8b18721bfc37e8c8b0afe02446878035198a084c37e86fb038a1b243748d46838b33446a1906d0f361d545f0409189d60d4c37d835909e2345c1f881c5063602444a8892b0d42131c4a64091842633ac04890ff1b0d07160e286fd0df61b26363814f0d911f366308cfd187206dc5ff859d190e2fbc3ea8c8b0f9a2faa3eacbe30b7a01b4109835d06a61bec1ac85db0b8216fc18d8c0f0546301c80782ff051e1e6c5c387d5225d1f361de8c8717de2f8c64c8c0f198a16f403682130dfa1bec60986c70f9a1b22609c6e9182532665f78be304260bfc85e83bd1989321e37f86fd076e4ad2642c5c30499024637f86fb0c6e0a1c0484c619872497a5d9cd5f07ee2fea5c5c35906a60c6461c821309d613c40db824d0b3a318466a85ab0bb616fc2e184d11ad6364c1a983590632321c5c58b8986ba0d4c15186fb19a234f417f8b8897170d741a982a30df62e2c6428ce5060212e45c386271765))) (q (q (ReplayFast.packedGroup 6 0x152429e8927124200a42a288bd0336236a2a4c961127600a42a288c90336238a29ecc4f2522250c4668545033623a225bc007076e0ed429e8edb1db239f43278bcd05fe16ec25b453d87e23b1c7628e790b72193c5e682ff096f4bac3cc433d876a0edc00393810ae206048aa854f0f8e1f340c087c70e560ed41db8007270215a42b885df03021ba48aa84930da6084c1d184b705ee0cf43d587a91f3a1f0429e803507e23b6c76c8bcd229e39f411f8e588a7b084c1db83b51d6e3b148338e79047e3954019914e896f15a41da83b7000e4e042b885df03020e8c37484930da6084c01580230036067c0d2888b02be12dc0b4812d05aa0cfc3d487af1fba1d5429e8eb71d8e16e42c9453d800e017401a8086896f001c1db83b51c6a0fc47194493800e0edc1da8e9d07e23a621f2c7c7114106061da83b7067505be020816e800f15c41db83b5000e4e144488dba800f001c2b88569076e008c1da93851b76177c1f2849305ee060439e800b1b5a370435082ff12c6369c8418f8c83030f942b48571076a0edc9c28dbb0bc6153c23880070f921f1c2bb85690c2a36f45e785770ad218541dd83b5094e145c27d84ad020236f425b895912de233430684250a3a241c3a8892706da060225bcdbd0c1200a4463449387ca15dc2b4849312661cf44978615126e18246de44938ad215c41da83b7270a36ec2ef800b0ad215c41da83b7270a36ec2ef85e31b5a0f9410986d30f9236fc2c880071b6e0f7c1ee8dc10c9e124c38586a3104620a440e879d0cee403c16e8da7047e366a249c5690ae20ed41db93851b76177c2f186ed1b6e001c6e084b707ca153c23887c709261cf44ae896312c21cac280838d0a7a1fdc3fc88411e5643542ec8919120607dc96a825b1afd124e2a787c708f90f961da83b7067636fc3e484951b2215a42b883b5076e4e146dd85df000e1ba41db8db71b8212e40b08d96800f1f241da83b7198a15246df882d114e256c1df8955000e14d47a3851912d600a446540078f92124c1df87c712ce13f442885690ae20ed41db93851b76177c2c8854f08e236dc5fa8bf9075625b428f800b1f9237043fb87fd0b72193c26d8745000e17bc2f6864c800f41cc3ef87cf0f42001c1f248a7876a0edc9c28dbb0ad215c42ef83b7077614bc453482d8ad215c41da83b7270a36ec2ef857707761cf425384dd0c2a36f441688a78016131a448d1550675222e1db83bb220d20b64aa860912d51f3639e847c8f930ed46d947c7876a0edc66285490a9e152e1dc83bb0a95153e1db83b50a9e36cc6db83ed1b71153e1db83b511220edc1da8ebb07e23b422a4c3b7076a23f2047c5d9117100a6442808f005107161dc83bb0a92153c27c408f876e0ed40e287c71256023a0e2c3b7076a1f3423881c48f8f0edc1dc83b507761f24850854b8aa2152c27c478b876a20b23adcf31229d00a645388850eb60fb43c583fb00520edc1da83bb1b6e228444581652766494444c475b914e00a445083b509a61fe43bc8f2b0eb623dc2da8947015e17fc22287c6914f0ed40148ebb076e0ed475b88a7005222141f983f5042615c42b483b7076a42846d98ebf0486090474c8fb91cf2177c469c3b50da61bac0058ec51d8e0b7417f88fe914f00a444285710ad20edc1da88a71d763adc1f985e31d7d229e2b88569076e229c1f683f90bc63b4a453c5710ad20edc76883ef0bc63b9a448c3fb07ea3ada3aec75d22e521de16391ea805300a4450485ba76e30a2014c02908e20ed423e84d30ff21de479591730b6a3cd44a38101015e197c2ff92751121205e0d981b50e7500a623888a109a61fe479589470bfe1de42da80af06ea46ac3fb8f27258e0ed423e923709ba205c0148f570bb20edc1dc8905033e234c91c92e1121100a643885770ae20edc01183b90052067c0788c1508de0d341638637114e21dc42d871f197a0aa444c4817910a11c445084d30ff23cac4a38f350ef216d48b98951258e05e4438847d035a205c1db83b516e249c40b2872b0675205e2ff83b508fa02bc91b84dd0cbe0404178857100460ed41a682c71f1a3b240d683b50e5e1cac73c8e99163611643898ff71d8e205c6d94b1b876a354438d8193001638cc8218ebe92a71434213894692a311c43ad87f909a62282495c5551ad907160e28d6e91ef1de479585b5084a251a3e3c7c712a51cf628a873c905b345c68a8f46901f199c94f47d186fe0e923e4c54d0aa63d1a3e3c7791e56334c8b9478b8842107c262475d9eb2251a3adc7791e5645cc24a8f348e9b197c0808e448e7317fc36dc0af09890c5e3289025062e1b3436886e50d2517de2f985f7054d18662b1856d0c311b262cb85c10016177a2ecc3730c161404383453f8952475425541818a7e06022d7c4330b3e18542b285f7184916a62f992bd0c290f1e02083c6812309cc1148fd680bf1734405400380be352c04885a9000516ae35984c68b0f1b6c6b4421f994235aa0edc3751e96251a02fc64b00bd037611082371991017e0018091221e4574091835905e21a142f38d5e807f13243654003807e017c495800308e22e1c32485871a71017e02f8003007e2e2a02fc05f0c96000a02fc05f076e000c2388b8703b6024437f835d0dfa0d4c0db8d731a362f742d18c31171215fc2108cdd0b9235dc151828f1721) (ReplayFast.packedGroup 6 0x31fa3e3c6e90f8d201e00185890b0a32fa402cbfb07fe352a400c2731ac51f8627184f1218516562ca8d5284e3000c13887e1196d09c6139827118691fa6001835d04fa42142ac47e184ea30723e8cc070c7a300a3e5c7cd0bda09cc3e58bad19c11f3658585ed0f9708541158be28f93000c65d82731b011f1e37e86fb22691f0e003828104fe028c7c947af884209fa3d4c007072a096c1638f3f1d5205dc8da8679005a4cec957479f8726496a3c5c35505d91d7e2f385c115da178a211c5650b42110a210c00701a6022220fc4210846377c20f8dda8847108c2128eba88433ba46f184211d811d6e08d91ea8e7b0d9c1ec46c98d2e47da26bc503157e135c33946778a5a1c52339c3670fa118361c691428ab7147c63c43898712156a2fdc501278508b67128229045a085473a45ef871240822f6c003196116e63a087068b2b000c9bd45939b4a39722c8c37f23a1163e1ae800304f9163628f870c8af711c4310939a8aef4c64906457187164e822b4c37104ea05fa2acc00306ba09fa2a7c3691965152e23b8b0c8a931f843fe453d89ae0e9225bd3590ff112561cf82a888af3c9c65e44558006444221bc39719590f9694887e909350f7e08e8ce687933cdc48043b986fe0ee21ddc2c7073247e21dcc363240e4ae21dbc79f02f90ed6163838d06310eae0e582f4867b0e249d042f986fe36a2105c7f91e56313a0f8c1cb012d078639586ec838b1a1465741af8486078205ec1a101e1001e003888481233d54346402b8d221bca014c5290991008e1c78fea80370e3c7af4007896e0ed400d80290ae215a42ef83b5000e0cf425b801b005209040158e790046090c1f2821311a63b22015c3b5096e006c19e80070052008c12183e50482084c2b883b707da0104740806d00563ba485086c922aa3bbc0d78eec805712dc00d8007067a0ed4014824107da3a04011824307ca084c5b387890f8220040b28e3880473a641f68ea0803700ac19e80070046090c73484b7012201b4015833d0036084c1da8ec91e122d9c03387891c1a1f0482c80bc812300ac003833d0416008a015c0230ad215c42ef86e922aa0cf400382410486006c25b8213076a00ac2de809100da07140f887951f3a0be472a8e991d8a163c62a42f9867a084c0038023048215a42b885df0dd212dc00d824322aa00ac2de809100da07c43ca8f9d076a07141d5858d16ce37cc7278e651cce193c17f84591876398a0f8d05903e20be48078ea708b237e217ccf0b08b2382a0e2cec11cc23c1c7528f05008206be3ad900e812312dc19e801b000e008c12182410ae245542b485df0dd200ac2de8213076a1be43ca8f9d01222e7c7604091896e0cf400d80070046090c120857122aa15a42ef86e9005616f410986f90f2a3e741da80910b1e09cc0e180670f863a62048c4b7067a006c0038023048609042b891550ad2177c374802b0b7a084c37c87990fde1b4c7278e651cce0bfc0b2905e80cf09cc5cb402b8da60eac1da8e791ce6391c7438e891d1606bc2ca804101220b7432785b90f121e3c402881f0c0219ca011c023096e006c1da83ef0c8e3b02011c01b1df6008c70380671bc209d40154067876a006c77d8549076e245431e8efd1e0611540e28f47087211f2015c4b700ce3bec1da8ebf000e378401d84250136245c4338759050a201c47c80e1051a3a12011c0230056116477e402b8046006c31e8efa804712dc1f783b500461164761402380360ed425b83ef0c723b0200dc5ff010a006c21d853c803716442a5843708320cf42ff80850426001c00d83b9076a0eec2a784f90046115477e8de5048638b4731802b08ae3822015c03904e2245c3af87911fae02342ac8fd11cf1008e1dc854b086e0eec2ff8085000e16442a784f9083212dc1d582f90a5e115c29b80231bc2381c01d8067013600ac71d81671c3a03cc148884d0ec900ae0b2800680470cf4003801b1c5a090c0118419096e084c2bb8569005615ec1da83bb0c2e09a4364827d06aa433c0af81671efe0bb434888991c520f7c0208595011a1e243c887c10f9641641e48e17092a3a222a7c5770ad20d74001926a85f30cf4109800700360ed475f8ddb0f16090c7168e551cf23a6417c854e8b23152c21b84b707de1e2c1da864108aa3b0a2a7c4571bf9152e2ff80850a7915261db83b5187a357a29ec5690bf6152a25bc007067a0edc29e8e7d04823b4c1da84b71d6d14f629e833d076e3a7472c81e50426091c2a48edc8a97152c23e45498ad215c42ef86d3076e0ed475b804122aa1ba476c8edb05fe3eaa14cc399053114f600383b7076a3adc19e82431da612de1fc8ed11a6234bc2a5847d0c82191c76b8ed508aa10dc7a34493843a3a021f2c3b7076a3ee472e433d8036008c04b8006830309c46f1402980523aec1f78ee680530fcc1f68ebe800f15c42b483b7076a001c9c085e3076a0edc00393810ae215a42ef86d3092606048aa86e9067a1c2c25b823f00520f9416e8ed907e23b121f2c007076e0ed45a58e58805322bc1f2854f08e200a4047d321107900a61f28501076a0edc00393810ad215c42ef86d3092606048aa86e9067a1c2c25b854f08e21c7c11f853d005215241b487070bfe21c408d8751011d1526490811b117d14f61da84ad02d20bd409784d30fee1fe479387791e56)) (q (ReplayFast.packedGroup 6 0x8a494048a7967e2cf49528a7891430e3c01c85ff010a3cf47a9804b000d226600e8013019d2246470818c911707147cf9076910b16647b948718c6a408a436c51d100d219e35f86b9043d217e0578f4890a3147c27e8741189d0ede1b383b70ce521363bc8f2b22e63d0c38243e58a0e042c1f248338c5e18a410f427984f20d82410d14f0c9e1e2441086a4904b14d47e3481f89ba49fa21dc56d058e15bc2b1843a903b0bd4621927490271ac45f648118b7e4362043c5f30b92087a02dc05b0062021a403c4fd0a81201642288490ef21e1c0c78583a2e6160c2da47e18a4e1f82400c777106a1fd23f4c50d236e1fa40ed47f58b6a251c3f4c0af0bfe15723f0c38b1e4e21044a5871101ae18845f4478186b2000c17686908d9b14843c046518ca21b9436647d58a6a104c314846a800f001c53d4431800e10c23e8c0071fe11f3600393468f97001c99e47c9800e34da33dc0070cf5054600381508f8f001c7d047b1800e4b9a3a9c00725dd1c0e00392428da3001c92746c1800e492a35ac00719e11a2e003929a8c7f001c8e2443d800e10f22f6c00722b116e60038f0e8b5f001c6ba445f800e117a2cac0071a4d16260038d588b0f001c83c457f800e1b0227ac0071a5113ae00387f487c3001c1f040d3800e034a230c00718e110ee0038caa886b001c35a4433800e49321e3c0071f0d0e160038f8884e3001c809421f800e15fa016c0070059085629886af0e2906be02884608347011c0d740dd8a02147c2dc403f80920f5201cc21f01ba00fc10a800309ea13ac27184f1196233f42c4823104e234c40d1903d10223e747e98c75094a35a4345914f038600e44889085100109c61388214843f037401f82151a2e087c138c6411ace11443258d4a843f000c6588cfd0462162437e8d310346320481e82d50d1620447b88f9d078e023424886910b3e20020d1c6fd09d61bec27886d31066087a06ec2150f62085401f81b901ba2e242d086471ac503762e98d311766191c42f403f842a174c00180dd007e092c0d1880519b233f41388bfb00060d7427a84eb09c60d6427883fd196235a468b85a5094a16bc41282ed18ea358c141891105b609dc58342718006174c1258bfb00060d6432f82ef01ba0fdc6588d3100661a2c8a7843b0f120fac3e0908f1921068e10a85d3000600fc12580dd09c60d6427881a304e20bbc59082e1070a2aac25387e9161610cc16e8cb08867000c65382730c96340c67c843323250e1640380dd0006341c6058cbf19d200cc3a9881317c109c610a85d3000600fc12586fb01ba2cfc1ac83531ade068c59d86e506362c9c1c2865f04e21cac59884350fd20af45854435967a0da437d8b3f1ade13d42aa84351f62068456144359e6a483c3818a79166617fc9b642718df62cfc59e82151ade1c8c59c850104e217647ef8b0b0bfe1562138c51f106a20f442087e30e2218fc2a141a3842a174c001803f04961bec06e8b3f167a35bc3698ca104e2197c39387250352068c53c8ac31e6a3d5460c42718b0e33f201fc2150ba635bc00180dd048e1f1c4dc804906a60d640b283190006174c12380dd09d613c4138803f086a4414264443586b201241a983190dfa138c37d84f10da2158c2f642718ba613ac37d84f1043e132c13886ef0e4a2cac5a68b450c961a842aa8d5a84e313c427584cb00921fa42e980030dfe0d6425281d905da1f848828cfd0f9209c421a85951002401a3e4c6fb16122c5c5888b070d4220723e3c35306b235bc10a81650632000c2e9824701ba1f1c01f87b10f9100fe27586fb09e21b944a6803e8f931bec59f835306b20c6459384eb09e2132c64f8b368f8f0d4c1ac821502ca0c6400185d3048e037427184f105de129c3e38b271556341c67482fd19351f1e10a87b199de30f2345c7cb19f917b68758fa888770d641a9831b19fa33646b58217162908566af82150dfa35bc2f6868b00061bfc1ae87b10f8e10ec2cb827f00061f2467e8cb110022c1c3e5c2dd1ad11f2600187cb17ce08a45ef443b8dfa1bfc3e3843b0ae6178a21dc0070dfa1bfc3e390ed190e15fc2e2843b0fd242643f4835d06a6171415186fd0dfe1f1c37d87d10f922eac8ab82710f962c5c58286271acd1f2e001822b046a329a3e4c5c506ba0d4c15186fd0dfe1f1c4368baf1acd10ee1ae90ed00061bfc27a84eb198a1f2430a861704fa10ec23247c986ba0d4c151800304fe1f343e587c88f8f001c9ad881e8f631f546b745ed800e000c37f86fd06b20bbc9b986eb0bda15fc2e282450bcd17b62b993b4842b357c6b784eb06a60d64278816502ce17b40218e2d06321f1c26590e704291a2e375868a842b000c63a8cb11a62324466c8d6b042a1ec22f6c00306b20bb46b786ff06ba13d427186fb09e209f484c8271109a214471384a90bda16641708b5516b20efc68b42e180060b822f6c6ff213217b2170c2e1194e32fc16f8c668bdb1bf4001835905da13c427184a90d22219c2f682e116aa2d6c1df86091a3d0b8663e82dd05c231a2433cb770c12358a428c4e309e213d40c2835d000609f41ac82ed1ade1bec138884d1c4e2dd45ab8a8909524b1c5b9484d8892111c2cd80491f5215548b884aa905b2f445578b9b258e2f2a411c5c5048243ba10ac229042a332240fc5db214d20760018cc105b6) (q (ReplayFast.packedGroup 6 0x641f04435803210d246ec01917e110ce00c8432878f00641e3480b8032202a10fc019043d00b600c802c90431b5c410403d807a237210ccd9f1cee394c10c8db09223085c747421b9d5e39dc10d8e52921314047be8c4e91773c9c420927923be30621c2c67b07091c56621805109590f4625183d1117516ae241852f07ce16aa1c2c517070a3cba22ad1d3242e1c52189c073008e169c22a430d86260c341b0490781e6018c398476580c6026c3b24905859a4852481c5c303f24ec2475c1f9188123760798c228d571aac167831c919712140e448c786224a4a45fc6ed00161bca45cc37f0a3e4b42455c6490e0d228619981b6912b14c444a47038f063c9c79587f725f619242a1457389fe26ec27e89bd272e0f7c2b94547872a1c0a274c4e90a8d1e0637e878084f3000c13c489d8706232a364c51f0d9106be00181ae862f173c18b4895829e4b9243dc00318f521d628788c690df143c8d84579869e15e2409c71d1025068e2ce81a290d7184467141e9836207a242ec36d1e751c0e92e87028da30e54368463f8a5e18fa42bc39d22dd214e9aa917a8f930d5c89647b187321ec23dfc597209516262cb93408af30d742c44573857a26ba2b5c53110ce1c5a29ed2a70f750a3e28089c4838b0e4c38f82a8837341dc62181c4836f14f42a04019803206dc0dc41bb851e38441468e92836f069445581bb036e09f405793870bfe131442941b9837221ec15b886a837306e443d801900721efa0dcc1b9003106f61ce836083730afc2bc88ab0f92214c2b9856b037206dc46e886f10ae217444e8875037a4c1a42bc367117115e60dd81b704fa032c9c385790ad6185240acc1b12951f1628591b68f7f0e3c45f454789de116c26344f78a0e042c19983b686371fe4615429386ce142c0be41bd83721e340dc81bd05261ac41cc831a85272054429886f0f920d9c450884b052623ac27b83a5250e1e0c42b44f791d62bfc450850306ce06dc3dd87bd0f7e3c9c3bc8f2b0fc613dc0c785471e76150c09780d7020211c43e2429390de214c40a88a110962bfc37a836702d606e40dd81b7273e1c4434a89030f761ef479387791e564a1c2a385b51e764cdc4a382d9015e1dd4137831f112a390c097827d05261514565490390961c442818367074a4a1c3fc86430a8523fe1cf86af02923f3447ed16b19ed20560dc81bd102923de0578f9890c7197c43148e9a426155a471c507076d238638e82a88f93214c45587c911bb06f40db88db85de1d3417648d986d2336c38248d58f7a0f621e4c36906660f243f848d38a024cdc468caf7279923368f883a4919704ec8d748c9929649a490648c78a52155a459c5010a81218e08093da905f147c38845ef807207e2156c6fb03f103361d2882f0dc1006600c887b057a218a010c3730f2500660de81b700420bb40668019071e0ab442e40cd82ce4d6a013c3730c1611e468e4021915600641c988b300320e3c4358021019a00641c783910372009c90692f1051f0a441478df6804f008443786f500320e3443a884502da00641bb82c525ee218a010c02100320e3c1c683930722236447588dd0a3e235447588d10af215cc2b586170c6e009c313860b1af903361d38018804f0b141b985ee80431f2444e4019807206ec0de8361003200840138171019a022245fc1bb037a4e1c9bf8360917b0f5c2544895837206f4827485786fa06e40de886f064a21d43c688950a4a06340978319063e0e6434a8c1911651f260d588ab10f6215c437836f037206f40db81a710a60af415f82b710c621744358f2926b61ef40b2890120661f2245cc3251e524a3a42bc1a110ad229e3bc8f2b0fe91f163e2816891430df41bf88ea8fa3114426647c9864a21d23c6c14f0961178629892ec89ef23ac2a2897089db1ba42f044418d86420a173c095039a09120c1c1f71f59037e52c8a5d0d322852069c78d13a618244ee404b81be46d401c838f1d52096c1ab867909d60ea402582f105da072c8c380d3234e13dc0db87a9205611044a7856d0c6a40ac310817109da0d5c279817303060b9c5648b2f169232f43c18c15169d15b627684f3098d0b9e81584ed09e605cc1738ac10d42131c5624441810a191c6bd42e78c4213b42798c09254a04bc2688b4712462cb20c1ca8314ca29dc604911f025e134453f40df80720e3c12d8f531e7a060c06f82e684f70dd4290879281bf0e3c1d4804b030609ec17a825b1a42167c01c8f3d0882037c75484eb0192460430a856d272a455464e40df814609ec17a859f04b617cc06f932f0f911106153846105410b9e13f81d7009a001a0c1c0391e7e0e3c79e825b1e9209f40ea81830fa203a4133418384b609f41c780391ea2168c6908f530d82408c03c801a8097096c01c838f009635e48da8360809700e41c78ea904b6012c27588a104fe075c0e590ed071e096c450827f00720b9c1b080d309ee469c0e5817300963aa427581830882300448a8635129e229a27bc07b01020a82220c25b114209fc1c7803905ce0d8427288b909ee11040eb804b02463ea245cc38f04b6228413f803905ce0d840bb81832725229e4538ac2914300e42ff80851e7e0e3c0c1825b1142158c309904d054222e444c820e917322842cb8167193922be45788b9046e08d46ce48b9915e394411c8d98915f) (ReplayFast.packedGroup 6 0xcb41bc8c830c8a0332004c42711e2136c47a8859073e1dbc34a80051592140c0b583b3075e0ec487a85410dea0d241a287f7128206dc3f5800911ad1ed647886fb10b205cc49681f912610eb61d6893889b7239445a885911fe1ed44448ac909b61a544478ac112bd223e4b487b59592223c47e800489b721640028ac90a0605ac1d983b119ee1ed437a83751216136c3fb88351156150a485c8f51592147449e8635121523f637a8ac90a0605ac1d983b121e91ed647a89410c6a1ed2444c8891159223e28e889691130014564850302d60ecc1d886f506ea23f44478889112e147426d87770fee20d42da90c90a85223e42c88f51592223c28e893d24e2242e15b891a911f00141ba86f51592140c0b583b30762136c44787770fee20d408085b50a863cd438380af08e2197c2ff909491fb178442c48f5833e216647a8858875b2b241d683af0baa11e4584840091eb0014564850316161bd445648f191ca22d212cc2591cb5239e2d283d291cb0014564850302d60ecc1d886f70a3e43d246fc65f228d15ae314856a91af4ba44b448c58d0a4792412c3930a6a209421e88c70e2d227e35986a9043d223e002816b07660ec4557487d8cbe4792432c3670276149444845e18292178242ac3cb079a20cc56285ed24de33da3d9c51511e91dbe29a88648ed7025414d809300590d1e357834391fa0f12156d23f192d0a0e0cf872a833b046401640c78182031c016410d87d24eca007c7831979001642a80051592003c28086f716162bb2007cac9000a21543d9819b001e225c37b8171111e239c58584ff0bde255a007c51f0dee13f41a38858800b2b2414188a5113e215400282830f66067427e84ff02e225cc4ab82ad12bd00261968333126a4764492400590aa069443e889f10aa231445a8005068614845764005865a0b5442a819b0236237c3d9800f001200141d983b102da14841be923b21ea04f43b7876b021a31ca462c89f0f6623141a1852110b2066c42a48c5865a0cdc199891f11e224a4361814f24460adc485489f8f66225a0cec897116a2b2456586fb159205c40ce887d12e207e4224888890cb1cbc38b428390aa1ecc21388b50506219444f8965038a24fa44fc6f50a02227c49e8b0b11c9227e0e2887c90cb25a40e2894085070a0c4b486af21061ed615b891c8507109c44f8283089311dc46242839596225c357828321060adc46b428391121abc67b839f0a62140437d8171057a219467381010f6a4bec2ff80cb19ce14640b8894f081a42e483784f908924b0c141848b00a6056413847b5875a0ecc41d87e709321ed2585c3b3076205b429090f49613134c3ec87fa959714845654b0786d20f62582c39f1f991ece42a87b315db066c42c47b3959222b40b6851d0f652b2e0b687b387620ecc37a85010f661fe44594ac9884e227a1a3c3b3076205b487a434387660ec42a083470fee0d141a184da91a3140446887f0958b2b140e4434787660ec40db8347069243d2562c4870b5d2b0e02491e2833b067442c4ac187660ebc9748f6d10d923960ce88e4884f06ac213887c955f45cc28690d69183452c2ef48639e561de48b988631e69109e21388c092d714a4828490d858e400a47ac40d223a120c0bb8175110605341f491c691070f1c01683cd09511f863f08800884f25ac456842711e6220a213c37d0a1a0af437a842702da1b4c1d183b307621c9c44187e910020cb4199833709b6149415b890b10ca18d48418be9124e21ac2e6807b1fea11044338f5b11e9242e486891b23b2242a555c04f1e652a2601c84f88f6b07e44474427834222940d3842710b225ac1be816d0a2211ec29688b5115a149c28687b494ff0f5c4374971914a223c4b688ac92a70f541e98013274d23161d683b114fd23060d08858884f22b44b88369075a0ec444188c1118a32cc3048475084d220e44186091111220e4418889075a0ec423a895294ff0da42848a7e87cb19b41f24a7f8c12109c65948dfa3b2237a53dc32d265529e63338fe894ef0da44804a658d8613324b8c50d0a1223124b7c609128d25b61d683b30cce14147f4868c8f6b1bd41d983b10f6a4884424863d0e2114b6296871d0aad12f634d8383027612f24b5c1a710a9259e29991c6886b0b1c91484352285258e32f93c292c3170c234495d9d5e37141118e8e92b70e540fb82a306aa400a4acc7070a1214145e949559e4e210440a49518396439200cc5ab0a2e05c400c494f8b5614bc28b81710906131c00cc3e90072447420984150031253623d8f9092870dd468e493b80f63eba49bcb7316ae2a249638b749267085c80743059d1a0c1471f492fa73618f468e46778e3a19da495c63d2735249e295847b2071248e10b8e68924317cc93e49198086069c80c428d851a01940f649178b821ba42ef43858b3e17d410f401980320e122b5c0190ad5021e00c80869067006441948678032219a21dc01908751ea600c87a88f8700643e1405f8032017a003c019000d10c600c8430922b006464346578032195a3e6c0190f991f2e00c87ca8cf7006433d4151803205423e3c0190f8d1ec600c87b08ea700643a946d180321b42360c0190d811ad600c86b48d170064345463f803218fa21ec019087917b600c85ec8b7300642dc45af803216ba2c3c0190b0d15fe00c857e87c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2006c84118323c9c2a2933725f629dc327858b24ee003248dd247174d242e12d827c920f0c9433888d89037120c28a881a91fb19c43338ae491eb11cc7e448f1828600b2477c27d050a165c8cb48e5a412437a2a4c01f1fe910a62a4842891b7031401648d78b720a9a1f1c83307c51a9e35386b48ceb19d439e48b5978a2f0c5d148ad918e0f8232cc3150cb24992455c36d02fd22962b390d2912f169482341c78dda22fc0e386f2912717fc7ff488f879a12b23b5c76b24a922260a388ef0d62488a42cc4ad10ab1bec29c81c9090e232c1cf8854907305842f648058c261a223fac6fb081a420c29a920509f110d60b982c7028e0e5c8708fc10f9a10d211dc23b1b551f7e4198cf68fbb0dcc14147b58dfa3eca002c005120d1d9600287648e7f00144024583800a160a39ac0052165158600285608e63001439f41e9800a07a2008c00500211c8e0028730801b00140064721800a1f7238bc0050fbd1c2600290728cd7001439a46458aba478c7cc45698a0a19c4384449f8aba3e649b091e2887b3ba49aa8eba8857155476443b18e3a1a4a1d6c36f0f250d167ab87f885730b1c60a425983ee096214cc2cf04f1096614c80d71c41079e29a82b883533ea400b848e813f027c4d281e704b206a451142b98e2e1a9c21e41a9857a06a20f3c1e7013e269452b851f05710b960e582c711b50ae60d08a5083cf079c528809f034226920f3c1e7013e066c4d24283a3562bdc40341a993ae35040d441e785060d144eb809f134a35044f682b9075a0a0c172871f14a60d144eb809f134a35044f6898914aa4e5c4a185430bfe1fe43bc8f2b22e616d479a8f4d020202bc32f8a0123ca34445188a13033226fc2f385d503ce3a12141c2e50a76027c14189a485cb29541728a570762096415c42e593120dd4172879314790b964c482e5272e027c4d2842b13da0964511837f0a6e03bc2248471211618843888f5710891126495894288572624213c55b075f210421542e5884e096604f819f134906a615b89ec813f09642908a51013e069c4c4409f84b214845288a550352027c1d78a2305ca0adc3de89ed057e1a4c31a89bf0e3a4b54529873d14250ebe12c8521075d0b961ba82e484b3295412c8a51034e06a404f89890356288c1be82b713da127c7ab878285cb1de47958cb30fea28f212cca550352027c37d825913da0e7412d8449131205c41b082c3034a288c1b48793147a032c6738fc3020204745008a47189e19c441d87a523720b92224c44914a9127e954818e889309644f6850103523d5c22442598572127c12c44db80c60364181449f870e14040d48269112610ac793818f031a036c06c830308931fe41d6854286071de4795830288571fdc41c41a98352109a1d8c69313d906a61d881a914a214844eb8345868a2952213c44914450ec64eb83b1057a288a1d8c98913ae295404f83b113ae295442d8a3d013e14845288511085611ec314860b098a02bc97e855c87630ac44f6834514a21c843494345875a127a181c00506ea14348b9817f196603cc01b9138822f0e2c37b816d1e4e2104181877480130b1c60a8008813f027c4f68345013e27b408b82b9856e288a08bca550572280404f89ed14ae255441a838b0dee05b4627836f148e0ad49088627196626fc4228849181228f43c3812f1296035c145873b05860b1495d8a1313120e3409380cb19ce0c6408b81fd005a09c490542b9813e27b415c83458562275a15cc09f13da295c52a82b524220adc4df88451446072c7948259834a262204fca5714aa027c4eb837304b2280415e82bb144626fc1c7921d142619ac0ab8a53106a4a142ec872314a1096612c8527034a288c15c89bf068a294c25b890d14250d160d28a2306e624345098fb10c1e069c08d8a3d14a241c428c8e4d266e061432f80072395027e52a8a5704b20d14500836f0762288c213809f064a284a1d8c25b071e3e5441a8cb3147a0ec40d4850114a1109e12d838b072a4b5c7ca89bf0f760cc41d243458a4e012c511834514a612dc50992d7084d12de1b491a10efa0f621a2c04b14460da412c825b231205c42c38a131f62069c08d8a511ef6140499b87070cbe17fc8e580071ea109661a28a230892096450083451446027c15f8325137e4b5c5094259868a288c12c8449857a275a12cc3451446262412c8427857e26fa1a2c989068a29521d9c50d0eee20d42b48946868b0ebc95289d7050e224c1a243b1871e096c6658f950bfe48ba1d7c1ab14a10eb623c8a30869312dc6154345800a140c1b885d90c1620d441e84c51e4e1d1c0599279129605f4079876484b3096c0e58f49192602bc2ff84c514a90336285838b0f8a2e0c9c4409f850e0df415f82bd137e275c96b8a13013e28040e580cd192626242ff81db14a9033615e89d7057e26fc14392d71426027c50081cb1926096c8c48f4902360bd4176834d05920b2c2cf8f2508c213aa04fc5270dee0df40b68363058a498c48088910c461eec09b8f270eea252c04f825880131e0c4228c1924f21a54097860c800b136c45288f5075a2b24004851d112e0014564842711e2136c47a8859073e1dbc456896d0d86033426988030e921cf422487b4819b2b2406684491159033621388f109b623d442c839f0ede1b0c0028ac90d2a22b44b683670f6a) (ReplayFast.packedGroup 6 0x292a4a0c47909a5039600680e51282257e30d8f111ff225664c68a4b140a253e9638a5e88e714ec239494181ca24ae29d872e923f260494889f8892b264450492c714c5049e1b48367131d0396006853b035a003447e8479001a052449e8fe5068e12549cb853b105a3bc423e812707d211442298f0d01ca3834746829512f6278496389f2868f14ec0068347035923f64c18a2f13f64b1c51b4347829214ec1a3482d949e0e244f5479793ce0e2451c46cd81920f9c22386cd0f2d049e29784c9091613cc27884df099a1abc97c893d001a2adc7f283cf024e17b48a890a506ee1884818847119121a4445f882c879f137c22380c90f2e3ffc94a83ce91eb457414248d98b5e10423cbd10d1f991b3622380c908a6118c22283cf90d60f3c10f465782ea49021a3c3470e5511962068465150e20ca274c9751332268c96389aa88231044061802c801b24ac006443f856e265a0dece8105fa3a820cec25f0501046637d825b037903161be92b6805f00b446d8119030900360068fc3005e1842006c02f0a76003423884d30ff21cbc30d8f2b033a3c42006c00d0a621bec062802f0a76152c26987f91e561cbc30d8ef7033b3fe44a0402f801a1abc0cd85310a76489c125843f033a00bc6a6811b1f863dec2a588330e3618fc1a6837701ae1d6c217932c833b1abc63685310cc60e6484d814f0eae118c27483e912ca0d5446d80ad033a061221fcc6d08fa032c673811902c213341f48453082100be00685310df600bc062c43f19cd00be00686af0336152c01783d5120e3a842698eef1d761fdc3fc8f271e56126c25285450602283c50883bf141902e630492fa805f00342a586af244e066c0bc8269005e04640629361030a259442181651ef23a847778e811bbe380c6dc8bcd01361e5c05c46118a761cbc239c47d0a963bc2217c521085d10fe0b885190196103421f443383ae09fa11ac8fd15f1086632f88d883c3397c10c4083856627d200cc3e90999003604181e1001a291451c84730cae28245318a4f03364ee4484400d83c2003404180190336195c28f9363046a293452189ab140e28dc1b188f50fee08dc4aa8a19254e27ca11ac2350d6e053c84d878d12ca020463688db030a0464138802d2416035c1bf8abf18661fe479584a4846b08d4308423786fe1fdc7d18802846b0da41bf851f157e06dc3668a1110a227da00cc51f03c2020c9b1853b145228744fc8a1f06de11cc2a187f91e56126c38284830cbe42b40f0851f01064d8c50f8a1d08e6150c3fc8f2b0936006400641e1801a020c9b1921f03c228ac5318a45149e28e41b483bf08e6134c3fc87fd10063cac3ed874912b242242ff865f0ea2271c0cd89ad120208d411b41e1801a078416381710b0e247a0f0c083001a487c219819b0a3e07845268a43135628dc50c83bf11ea3a64366d2770fed0786006808326c60784366491f8eb64a8a483ca4d148628dc1df890683c314ec55f82f90ff21a5479581e121111b360cd808326c6267450e8a1f071611cc3668da9025e1a5408d84cd12ca05a403a891e920f11cc75d46119346266c4838998894b268c627899883c3197c0f0449b944228a462789f8801b020c32b86110a761ca404193630966066c9dc84a50a821fdc3fc88031e4e210479587490936257c60c920d24f21a54310812f00c600344a789691ff225b630d8f10801b21049068a27001a297a4b4d129058e0c7c3ad88c3218125064a08a5e923f046c890891e92cb137c893495f9456298c530868d149d253e9238a0b0abe28624a0ca05189e292a494ca5f0ce22812429c5fd043d184606b808326c6184432bc92918c918460cd84a5a77215043fb87f91e4e3cac24d923d129628aa24dc9a3133a26a434689aa88870e2c17c899c86470d546524219858e0c8a041c21919ce032c08c811108220fa4065821919ce14ec0cd8119022210440b08167099a020c2e7844321361aa42238f510e56173c35484471f86339c90080cb0a3205c41d08fc1043e0c4461686f2888f184c308821e8887339c29d819b02c2133434a83df04963f0c9dc87290c36150478887f71ff221045308c19135110464a0802c8497140427e8a4c8433339c065851902e214ec10c807b04960464088872b005a104401c84c30dda1294229844284973f0c06b819b07be126a10cc53b19ce05847e180d70072066c1ef8167099a1a5424d872b0432457419d8a39237a267a10cd09b19ce0584266844708963f0c6738161099a426c90086b302ce035c28c8171088e08641d0824b0a5e10347e085dd0cad126e29d87290c363c447fc8a2714be26a4280923c888f096c065827c84330864266899320fe271a11dc23b12b910fe221843f088d1176333849a88672f9442941958006442a0a9c0ad247e105c44f41278b5e122c22e93b28033049c4a781530031056624484ca82a705c40a98159032a064c21980f904e202fc89d49578caa1bba4a1c5f910d5250613890dc927f096c866457ba7664c8c2bd9064927b1acc97f465d8912197249cd323276524d6793884124f230640978695126a133211bc237080924d67b788c8923b096c7a4892d23122472498c14f225124b60e58093246124ae63283df1253049c8ea8f40924b0d8c96e4019890600649d948f1829a23c248fc18511b702fc46d491d817e)) (q (ReplayFast.packedGroup 6 0x17e400585e980e605942f445ed9f3e309413f400b8a7611f4518800d074e152c29d847d0bf2288c1f381a502ca4e5c42193b90f2e150c3fb8725074e06940b28843012a14bc2f682430016407452882ac8bdb025412385ed1ec6073c2748495047630da421c0950a5e07143ea87130486177c3df901c8e27091c7b181cf0476219c26545f9801a14ec23e852f074e24a47bc90e91086419423485f922fe34343894929874e00e423e852f048a09340e781cd03963e7c48b8a470dd6176c518823b07d2132c0b084ad18da069447882711252482a523ca4716592be657c8278845708e41158e6c965f05940b38093242a1042596c47d14ae11a2595cfcf0d9e09f2593c25f1b2915ae1c9856a96430e343da4b1b803621ac12d852f05a21c94331885685a3096c7ad92e303f60b442dc4b1790e21c92389c5310e26134257cce2f05a508161028af8913f096c44f4b158bfe2f62336c66d15f50c3e29784cd099224e418785cf09e645f2532c8c30412053c5324b119c461832586c5972541124e2498ea0961714c4331446f8a5e1f44104822d26a611bc38984cc961331649a9913c960b067c89844a9839a43ea154c2a909512be6362831e8d9b111c51e42cf8d9e0b3c39240f1a6162abc3678fcf0ade3d2498440ab8a5e03c47e780ab0d990b3e297866318de18a41aa82cf068e1ec257bc1cb0f163d22254c52f099604349829160808b012402284a880e301c403a91c695db14bc3d94ae58192030c4788a57238e14c43924acb80260734557824f0b8a09124b9d14b12e529560a7809514a92b062198ac0958b31bc562835525c51f4629786630d861f42564c35504be0c7435e821e95830c7c560831c958b14c43318c6f148e2b0616681fd0821039e29883a7049e093464e81cf104e243c100856d01cd295e7bc8a56957f0c7c18e823f236529560498a54920b05544824aaf9f1a25ca52bcc8512e529560b38905082128c6297846908ce425c2098a3094a7069495f4a518f7e431a4b9c24d12e60912523c24d048a167488a4a3d84e21f0a518c5c720211976142827d0c260d54487865d10661e7a4a8c48b04e20aa2494c51b019e405c85a489f9ea224a413f40e781ce134221cd2ad050106761d4835306a207e4297834f21ee4b8c4a885dd0bb610e444f819d25f2072c223827e887314bc22c845310d64be410f419d87520d4c1a881f9081a14bc0e2889f22a24be40ce8447018610e48c788f10cae068c7ba489f87d21144208886b113e31b24a8c6f112a21bc4379802b0b4e43922acc6fd088e15624aec89f0cf61bb2359c6b30622178a488c3e70b7e44fa11dc4f301cd086e10d8911044a08c4725422792ba08ec6d882271ced248e74689231d5924464888e6c85a30b4410f4a23833e00324c4c56321c5164e89184cc899f11a415685c302ca178c2ce8592810f14bc3d991090c3e40c482e8075099e021c4c4809692cb40c48764143847a050c0b4402384b620c4011838f009600e44f68a230bba3eec4b28c9294474b1480b80cf06c2009432a92ce93db0e3c12d8f51068e25962fb861492af18f43238ef292870a1413e844706aa19722d1c19f26c24c2c64e824f049a04b403c829702d210841d385a306c124ae0ba8f9a91b3466414248bd839635547a446cd855213e2308c57505a60e9c7e045ed82ce05942f686b70dca4e6487245ed89061bbc4b28681117917a67bc90270999168e0a7902512ad00ae85b802a8afb097c016841704290f3e37686f10b320f3a00cc6cf00ee00621e7c52f0de2131c1f385e2868f0a042d1827c861b194c94c419da0ba18dc223819c82bb080c0ae84b0855313c496f8360842b00b446d80ac81cf122496f8fc1043d03960aa82710619017e7bc86e90b8a4c44266400d801a17b4308400d842a017c072800d1302288451382a914520dd4141851f0a4228ac073899c8553017c0068981143e11dc4f38a28842b15f402f800d13da26044f282151456147c213421581ca35341a382a9079e08522d7c477071115f6006853b201915ee36e83010dc50d1e1a3892a886705740aa8410879f0d3c2be8833088e10ca02fc00d0a7606b47f2805e872f1a0c18886f280bf18444a18a230d2a14ec00680e500be06b49cb8397079e1cb42f482f91e22293c530866714c50f3e4a1853b001a03940d68611144605248908533272e353435986cd09920f3c2d7857a8d9b0fa436688d8944714ec00681ad02920394890903f099a12241f483e7079e2362509c9c312ee26f44f389c4928714ec00681ad01ca184402f894301cd18464f686108af715ec500c2b713e927b629d800d128611cc4b3c53b0e55250e47f81ac921f1c4c4f647cd8906131c03f905080bf1454241805f035917b6006853b035a039428a848300bf05cc29989430906048c0a4903f1efe42c402f896689b313644034397921e1f34163839702b648549de85ec81cf039c58248058b861332073c0e701d644843e6802d03aa032473582ed19520b2c40249ed90d6219a4f3c08f2351275e361831e937f14042818aa6934b03242084989819211124b9c59d0bbd24a602690188bc33fe44944495892a293a072c0e50bc224ac297803912e31ecc2394969809242422f0c0e50bc2003429d81ad007205cc0fc84728bc314ec072800d1f6a178439549299252) (ReplayFast.packedGroup 6 0x152c23e86e912ca43643e69149099d01e6038800d034a4e5c0058078815714ec2f3854b08fa3bd41108e8280e300340e280190a62002c53286fb0bce017e00681a5033e1ecc02f822d1b42011c038809680bf264c4bb89bb04f6271200cc00b0032017c0fc800d04120e34043c14f0412230c187820d0999017e005800d034a0064043819f2772017c756821d1d19021e0068019072614c438c856b038a06940cf800b12be075c49180aa8033002c006819f034a4e5c00c8209010e039c0a783a70412230c0ce8b05061d021e0058a650033002c006819f034a4e5c00c808701ce4ee42f38da1045a1504582816526a61fdc49c84cd1082188406586950b19039e4d889c71326189c2b840ab938627144de899312ee0dd42908282810f003400c81a50016179c043840d015636841168b0502ca4d4c23790a4815726e423c8a12810f14ec2a5847d0926284a02fc9b100be271a00cc00d033e07149dc852f034a4e5c005819903fa07fc04384710a8600643fb8841040202ac582816716124542055c0ab01ce035c097818a8403188490680ca810f103401c81c50a5e021c6d0858912ca476c2f14087838a2c1404341ffa72e125447e8479105a0e244f9885113c107f629d854b08fa124a0fcc5311f9611520e7cdc31d1a088c75641a389fe16ba0cec20926ea4f2c47d807d061d0666147807881e3189c19e40e79b424dbc49e917681970ad44fa40ab8a5e36844b286e926de16742f183e7211901e64dc89b1138e11e41c4405f884e25da005c00d001606940cf83a907260ddc9cb805f01ae01e4619807f88f2267a03cc42f0031017e006800b21ee017c03c803907520d341a792e3165e295c006800b07520e4c1bb8351034a14bc073915103960ab48f340798016017c00683a9069a0d3c9718b2f001a002c0d283a9069e4b8c1c88351038a00e487b852f081a07e40ce846707d23de420891e703fa31b202fc00b08e500664cb83891359002e03f800b001a14ec02f80ab033e006403782ce8033067c055801900f20b3a055c38d01561e3403c81ff22921b3c5958447236a0a62055c6b70326432c18f86ab06aa0b3403c81ff25c61b3202fc07f00be01bc01c800d074e05940cf930b1f9e1b3c8da8f490551017e01c807f001a14ec1d3805f14ae2b2c00c807908962abc58f85c501e23274299819312a2134200cc3a700321c9202fc00d074e00e403f80cb00f23de4225805f0ada093c64e81cd12a2131c26e85330155032e00681c5007201fc06b800b048a072c0d29397033e14bc3d988fd092a13a423c838b085d01fe005800d0a7601fc0658a55071a07fc0cc81a30d6e1c920d1cac1019207341279155128506660e28ac4819701fc0058f7901963fcc91a40e7a72e14bc30f923503f211c43108c890929032e03f853b0196039c02f872481cf01fc005824f193a073c00683a71ef214bc8a885cb1f1a08ec03e84c8819700341d3807f1ef2002c29d81c50a620664686882701ce08047dd85df0b122c340578ae50196092c27488fd0a4215043fc821508f2068a10ac7791e5222ac50341a392fa263c484898680ff002c03f8a55048a09340e781cd122e10cc18f40e59356484453140198a62006203fc52f001600341d3807f01ca0f9c8a885c72001039629d800d00160e9c03f80e50396073c29780390476068c0cf81a50f66059426581fd8d2a4e5c47e849509d20e2c23c884e83470e9c03f80e50396068c0e7852f121e1e7c31481650e250396297824703fa455410a87250dd2250c064809301c908568aa81c50cba177c064861323662cba03fc52f049a01fc0fec3e70b7e454203fc24d048a073c48b81cb039a14bc11d84cb098e01fc072cc6d0821006612681c512e5002e51180e5001a002c1c6853b0072006403c829722921b3c5958421068e1ed418a8461047a08fc3cf8725253a06942d14019801614ec00c8165215e12c4361872481cb0394006800b0a7609e40ff823d048207f410a82ad25ea105452988d8855b2c9c8bf42158ace40c497a841514a60a141c287250d6e1bba0fec0e504f208f400581ff0a5e14ec23e800d071a071433186c30faa28c40a781fd1592185413f41fd848208f40fe854b0a7611f4006838d08b6053c18e860d06aa0b34254827f04fa08542ff85a1232202bc94e8907205a13144c642798a7611f4006800b071a09e40e7856f0c7e0ab42e48a308adf1af496c42ad8016003429d8279039e0ab40e580e50346152c23e86370be63ba43238ee6855b14bc33186bb106509e6297824704f242bc2b7891684f30e348a5827881cb14ec23e800b003207fc006838d01ca09e42b78917029e2afc2d482ac8adf17743924279871a071436185df0b2e053c55f40e58072152c29d847d001600640fe81ff001a0e34511824f193a073c0e6842101ca2b245908361062a087c31f8753059a18849dc857d272e150c94e87f70ff220b4420877900ee48345049291132101de4cc929112e900660058245049a073c48b90ae8017288c006800b2616006403c829722921b3c5958f8d08423d242b782d3074e09e200cc0190016288c7fd806f0d9e3d248a487bf001a2cac21091492616184430a4019848a09340e581cf1446002c2979361001a245c00c91b50bf2133426383a700ee25422fcd30b00f645241d38af88017))) (q (q (ReplayFast.packedGroup 6 0x17645384021943e008451443738c160dcc2c140638a060e1c290923b1866150403180d90ff23cac38c46c58a4248ec61985410d8a1fe238cc7f306051c4e15b86ba8db302d4084817a86bf17bc1af8aec8d9b0adc1588ad08d8b1de424946bb8172278235cc2c726011ace23b89e88d5b190c32485768d330e0c29085010a8248ec61987f9026e1de4181809b0b6902e64f980b90d3206941028501279a1fe47ea897a8d3305444f989970a422724280833d8a820cf43fc40b993e6054405c465b8a0201e42a0449380c6124c0be40b98a7606b44cb85210a0215043fc8f2b023602e48f2865f266e3f7c32d86091f862e3205cc5210a0215043fc8f2b0bb21fdc79389c91f86081465e8b8101722e12339c14f0ba31b1418f85d1099919be31e80dc8cb72e3c28087410bb22d420ebc723226d05460a881d7033e27920a8c15103ae067c4fc44278cb60b4a0a8c19f0cde075c21386730a761a6409181510d5a14e41cf817314521dbc39792671a3203544198209143e185456346ad824605cc342885911151a66755819b0ce6027c28e85410ff226047ea8a288ceb1fe44364673801619be0cf91668ccb074c9b346638b6a251c057889282bb057445a465da1761b822adc20522cd109e0cf81d71456147c213855a837b06f471c455b833e066c4c04417931e25e420b855a8c77263c2ec89788c6f05cc2f746039e561de41ba85b522e61c1c05781010bfe20722f9c3cb23d905460a890f28abf3c4c75686d91e05075e15b89e1056e180c4f889f30abe27d42f9800b013e066c4bd89130ff2200c0eb87490e7a278a316c5010a062a4a314c2bd13bd189634b8da88c231b943ef46038c06183e15b89e08c0717cc102819b0bf20adc4bd82bf1faa26c43fc81cb10da41dc4f545f9856e27ca2f9c3a322cd0ab61b482ac8be3145444145c9914a123a2e3c141222d16fe2ff8f388b5f005c009815e8b574f1c6dc42cd908a1e0c40a4115859a04548e745a98d2a24c212ecc6b04ba0c1a2d1c2610f8d14f629e83a4876f05b41db458d9f764e721dbc36706fe1bdc33987bd102e149c1b3850b06fe19cc8db8199076e1eec05a80f31e4e1d940c7425f84be416a14cc3991f5a450c14c871a80c31004030866b17b50c1e089811f00590b7e1ba867125223d6490741e986ea1bd416281030cca0b7c337873b060e095c0f442c18cd61d3c1604407880e189430182570be106d6196827a836706cc0da877488bb120422e4589890247848d5441ba192106c8f0409186fe02448e645838c4e15da2bec6ad1a4915d649d846a8957143c25545718e7220222b7c375109915b60e58f49117a1d343c5456b866e4caa2acd2db259113a6192827a89c7142c9c444d1889a130a267c6990ce912c631985d10953114c15244a5997a027a249c0f30b0511be33483330339118638e922a88ab080449f85b888971abc33b443ba4f2039c4a54433825e25aa0ebc2c702a2075a20bcf550bb10f3e7958962874f147c3bb87790efe21043fc883f241a18ec2a1439184c200b20f0c39304b24a120ebcf2b0ef2427a0a8c1cb0df6330c12e8399058e05cc7e081d703aa15fc0a88cf703c20f121c2c261059d0dde32f9336868f0d54178426b88fe43d20cac9cf185226020aecbc30d2e2e9208bc3b306d23ec408b826b128d05562c3835f0f51049635b839502e207f41638d4d22520574834821f02aa1b449148125005a0bbc1308194867b3cac2ec431586ca0d8c4e5431386d21e4a187cd3b043d0b3e1ca9008855b0d945bf42a9950a183c54e408f811e176214cc5cb1c550a5e2ea82910c9903fe0ba80fe84f70e0c43242798d66179a11ec64912ad08ee0b98854844704844474215871a4022106c23d0625082637e88ca840b002c04f420184b620c20ffc6e71109060e1ca818283fb0e5421d41f9848644920cec367119906661be889083170dec1bf837d15b9050e1bd837f13e903e600589d281eb140c1b381b681cf03cc3b240cb8baa0efc20240ab948a189c4f440239a9a1a0c10f400d882e4ea2005c00d00160e3c01183a880bf1a644bf402380be00340058023029e08142ac852f0f6611040d293970096067c065405f815614ec297805f0e4901de03b89a280bf02ac006800b004606940a7804b033e1adc828805e8157002c22080238a5e003401181a5272e02ac005804b033e00e43d980cb892a13a447e847911d9008e055853b0e4a14bc00681a50156002c025819f071e096c02f84830b56008c44f85ff019602141b084e31fd9032e07680e9078e227c02580cb259a406432a938c8197012c1c7825b068e09f430a85750c5a0b4c00d81431a49008e1c7825b13da2264011826680bf4ee41c7825b092a13a402f8c2b130a4a9452140ab801a0714005853b01562c5c0e2838f0c6a2c6a055c00d00160694025825b23de18d4841928b113e006c35c85ff010a046416980f501f24b34965827c810f021458a91b480bf1fdc3fc8f951e56017a03ccfd50ff101c62e184c680bf12944d54019988a3bfa005c019001614bc02f88c30412053c8e3405f80be0064005807100f214bc01c87b3015501c602f852f0032120c00585ab079e231c4ae86ff12e1017e038800b001a0e9c02f80870411017e29d80710e4a00642d5800d00f214ec0cf852f00e2002c01c87b300be) (ReplayFast.packedGroup 6 0x200c3bc882d01f622a44ee8a4d111e02cc082810124e60b1c0afca19070648ec3b28c3281f7148438c93970ef220b40578f2b02da1bd41ba8c1522e6251c16182c7020217fc0af82210f6a09bc3cb87b7088a0e0c23880fa844327548d489da83d7015c03e89ab132625d44d489a306ea1ecc8d486670df620ec0f58743065e266a10ec05b0a422672107caed013d073e0e793c2840f2d745b591dd16d907ae163811324e5077e5778ad10fba2bca0eccf352786299a0cac19503b2046c1d1807d0a76077c27d8573030a45b40f58dd3058e0ba4397821c83d713f428083a30a762f5440e83370e523ab20efd23d01ae49cc1a68355058e43c20ecc3a300ae3ed20e7c65f1ba506561d18194832f15043fb8f272669065602b936482bb2e845d484fd02ba22da0c3c383027612f426a923a815304ec0cc407d8a7602a403e838f030d057e621889705e901f60af853b00ae02a40d68729023605a403e814d032a073c7b7820f0ac6172c2e2822b03be0134726818508fa36ba0cac05702be02a49df89b5136e270c4e384b7138901f62d79259069a0b2403e415f82be0e5429d80a9030d057e163853b00ae02a40d687290236472c094922924b21a24726861d01a63c22089c2c72346035418340a9832a0e7440e80a90226047c0b086930c6a420c3e591a507220a941aa82071ede24e468c86511a8902a640e819500ae0e740b4863521063e3c42a82a306aa0d6c9149259015216ba03ec5af02be4964997807d2125065616391a30df60354183922921e6420c21084f4830f1c941d440fb942e203c50840e3a6e6179206ac1770709016e513874d1451015e02d805701de0354444839b078a05140b082f5068e099c83882a7054218ac11f83e10ddd035633e80d480b7067c40e8057833637c407180d101f62dc483d926102ca1f1c0f5805700b61a149bb405b81f62dc407180d124c21f1c0f5907b02ca07443c58fe501de084c1cd853b00b60aac620930c81f741ec07d8347249103ee0cf8b7102ca259c0a2907b1fca03bc29d80e301f606e428d8ab30d0619f43c086c1032e104c10f81871f5e4c320c3c09f0a3a1bc418b85cd044e11a4238822081f7038c068819f16e23f9483d926102ca1f1c07d82f50e2a065207dc19f1fca027c28e907b01de14ec394839b032a221407d878b05563dbc2348471045e08a207dc19f1fca0654442809f0a3a2dc40a280ef0a761ca407d8f6f1f5e089c9a4822881f74c8c8a982ea81c7067c1cd81730a76061c0778b7120f6059439580fb20e2038c360867d216e0bd41a381eb10f60a8207dcb71028a04fc206907b1fca14dc077839b02e606e4924839106aa0d7413082630f160d1c33c92291f4e076433280fb088a18cc2589152851f22444c14231976230145eb421d9d5a39a411882171e06208c7464187843a084c5b88fe520f6059404f86cb0a3a038c02d81eb05ea1f1c0e992610d8202bc80a828e80b73f94077819f030e0a1c442805a81c72dc40a28fe50a6e03bc1cd915118823ebc79685a30555016e04f851d0a761ca41478e0d1b86038c02d44d38a02140c55c428f956e15043fc8779106108761cd855b033e14ec394839b01de2dc483d813f028a17dc1c88267002a0d543c5867918863ffc22285f108e208742694229851e08862f58542843b4ccc7568221043a08a47818e8d1cd2167483e455b81de2dc409f81451125065604f851d156215043fc87790fee210428e81950d92156c52246c9980a1b2450b45eb8fee21044214195832a287a269c4d30fee21044e189c7233e26d22d9c2bd057626da154c2a91531102e0b685410fee3c9c3fc838b274236a44a59279102e17ac2d9869d096a1c8487a80a1081509361268a82847311e451b4221844208e474690ef1b851e7e7b790ef0b9e133235fc6310d7e1e7a054c39d0df62134834836110ce02a43cf46e5a5121fe206ac6830dca1ad406a482787ea3b4a332c67d0cc91ee633e85948ec3137c3dc46d1a0d21b42071c76101c508ae1158bfc8dcb1a0c33e86e5104d224e133839106aa49ea332cf970b290e461c882668af30d54332857891234a7c51b488f86e2140c0be48858d0e19fc360419782e6065a441cf2b0ef24e5c416863a90cb0d548d24855a1063e3c916484d86aa0b2c35a82a2908726d460289c690631c64416c5b527822772413c6b519ed17de2fb81d8903b14ec4a2481b82764d1240ac6fb0a6a42aa07cc0f9013d1f7e5bd924716c51ed638c885b18521d4c526455b89fe277c4c89245185103e607c87b50a42156c005831b8636106406987791e5618ec614894713b91ed635d815100160ac44ca455b834a156a38cc98f0fbe261a07cc6bb0e320ac407c4417882e264238cc55b0e321aec0d287b5272e002c07882b113bd1ed600586bb0df607145768ab7101220543da83750016148414189db004e28d240ac00b05622772404c98f130e14843efc9790fba26323dac387111a1b1238cc55b0d7605443da89a1034a206c38c81c50f9b03c44d647b58f6a26840d2835f0e3203c23dac9a1135a1bec0d289ab15da25d44d489a3133e11e44f347b393464ee41414797948629041418a3a8edf002c4c08a2910b6273a362c3750d891d4e7b488068e9b273c3ee8a208e83028c016471b8a02140c53847198a0613f4537458394ce)) (q (ReplayFast.packedGroup 6 0x2e41c38023058e01f4489923b0ff204bc3bc93a3055e0404588805a80fb05e40ca87f913aa276c90c89dc80470e1c2818023142e07ac50c405785aa001c0a889948047140c0114021870e0a9a003c057004201f40dc810520ee074c0e880d5000e25d2082c0570a7605e441b8057004201f40dc80d5030a267203ec1e10746008409180570a7601f4082815d035904160f081fd013e035402b81050a0226aa082c51d0746150440e810483fb015c01080d503c207f403e821d057a2b645339325159e140410c8f4083fb07841d180571f6d078606a805703c226740d2897483c3078406a8057013e07f4103c503279a26ac82087f883fb035415041e1804201f406a80570a76267494281e10e4907ee41a883d1e4e1d1c0fd412b8ef204aa0fdc18d02573c9c37a816d031e06cc24940d5804203543429077037204ac0e981fb000f33cc003902883f714ec02b802101aa06e40d68185a0ee074c0918685068e04ac1c7930105960b240c24197a23e2a7206ac07d0042048c06a815d03f607f415e802100fa0354091815d03f607f42908197106a081c04f93cd0a022dec0c38b62840f3d04151865f266e30ac5ba41fd834a273c18b809f144e4f342808187174d07ee3fb8197057a1fdc0cb807d01aa069418b809f103a09ba0cbcf270042048c03e80d502ba081c67985170246120c15193aa82bb057400190f281ab065c03e8021024614ec0fd8beb0e4a1cbc0f0809f03fa43cc06a82c70536468c11741fda79a140428184d3030e2a720fdc0570a7607ea0f0c1fd05d215920cbc0570a7620dc3fc8f2b0fee3c9c03e852100ae14ec0cb82a9121a0aac0f081ac855714ec392928505550aa60cb87f71e4e1fe403e802100ae14ec15686fb061e32f404f81ad15da0aa2187cf2b061e176454e42a98ff23cac3fb8f27004215940fe809f197a0aa4187c7f314310ab602b853b0e4a07ee94281ac832f1fdc793807d0a42065c48681fb03c220720fdc53b0e4a4a145b64197855a1fdc420807d0042065c40e839d0ff23cac3fb8f2705d2027c65e8b63150a3cd460a89470cbe0b2c2ff9075198e074c10f81fb10990ba637d8123090614c40fe8f7f0bfe02141e142ad8fee3c9c03e85210a76273c94282ad03c21c92156c9cf0aca1fdc4208f2700fa00840cb81fd040f027c65e89cc83fb048c35f81fd040e41d417893a503a60b2c35a8852840f1a1c33f830e83fb15e433f8346832f14ec3929285040d061636088d6824b2bac5818c0515f904163fb8841135a30144cd402180ae008408282bd1329041602b8021024a04120aec2c7053603548d19055005904960d2899c804704ec91d402180420af4082815d0042031c011809f05d20ab2060c0c113bd031e08d8171058e0e5436891e48183447c4e6402380420af401083a30a7604140ae811b00461cac09291210a420ba406389df126a1fdc2a180c10a95031e1518472804304140ae80c7023600840d28023013e065c1ce86fb023605c416381fd23ca48a43dc4021820a031c010809f030a069415287f70ff23c9c7958cbd05564a9c50542a590da2882137c7f70ff23c9c7958cbd055624345054185820a027c0d28b6d071636a488f923b0d2a09bc5ae40c7834a3aaa010c32f054a4484082811b067a0084060ce4d0a3249640c2834d06aa030406388f1234e05a2010c52100410cf60d28104865f0a9408283178a42069401082a3a242046c7268519030a030406388f105450bae0c38a4a855b0df4153d23b027627320cbc521032d05760ae8105034a2072152c105034a273a151c09302d1057615282a3020a069403e82bd013e28ac486911f02b90a9615182a700fa027c1be89df121a447c5af84fd05490a8e29d82a30e4a4a1415e85211d5615043fb87f91e4e3cac155838b1b5249e434a812f2252176448d8bc6855717645e442a38a4214ec392928505460aac17482f90b520ab2174c50109fa2dda156c52105560df49d087df06d219ba155cb7916fe2df4156828285472db4755838b054616a46d442a7820a01f40d28b6d16d2243427e82a2854b2d943128b6085474eec5b5426f825e44a210ec39504390416082826f0543015c4ca426f820a25e413783750a42041455b85410ff21de4795817d0e0a040432f88610d3247944e6426f93ba0416082805704de176441e87e31282267a137c10500ae26aa0afc4a51431041655b85210a821fe4795863b04de2adc29085410ff21de43fb8f27050e4f049d180b3149a22a408282bd1452073c53192b100fa07840af40239a9a1abc69f86310c561ad4011926d0ddd09be55b82638a420cf211fc2bd15e908be0e8802c8457124c93c4229804e28ba113c949013d088635b8930843b07dc9bc41eb8a4215043fc816d0dea0dd414188170d89073e93c876512950656489886d151503ee2808503151901f60ca805700fa046c0d28a29133a273c10e85010a4215043fc83cf1ba501f603e805705aa4e5c07d8491024607ac29085410ff21de493982c7039e22a44ee898f143220b44478383016202cc91d8c33026200143b441cf85aa048c93982c7272e14842a087f91e5612440e7939712f2273443083830d8907ae0919397135625d44ca885b134249cc1ac81eb0ff2244c10741eb9e56180c32f81d881f74e5c03e828703d6148438c85410ff2) (q (ReplayFast.packedGroup 6 0x277c02d899506fa001c4e583150fee200c79387490a8a249495b83a5025e27344ed83310d620c7c4d781f722cd078615e89dd057a016c4ca81e10a42001c18a85010a86081e28086ac83fb016c4ca89d50a42201c00389cb0ff23cac62789dc83c30df42908007062a1fdc11b8f27108227340c7882f05224a9c4e441df829228620dbc20b10d905061bf81b6822b050408a41d9953a313c54d41d1a41a18844ad4197832e253a0e7c2c5069632f20e3c2970baa109420084b907ba158436e41b98a42140c2a080f1032b1fdc79392790ff21de42818371111e4f0405980f31e4e05b437b838b0366073a0b9c14b02d105360a6810c82930c94054414581e2073a07bc12d02ea03da060d317072a171c016405b833e016c0609167210618d434980ef16e230848fd40c1833e030209fc1730a7208241cf813f0d0218440f3413f82e6145440a8487073e216411188388183016c938916680b7067c0a2805b0182027c0cd8533029241445598695027e0be43b78a1e827f001c4ef8a09033e066c4c88145027e29120a2c05b018218dc04f413f945630a4157877913ea1ef46f88105924a286a07dc3b91481032e514807d143103060cd80c10a3a067c9ea80cb0a3a001c0828c2b0692068c4e589c901f637c44e6410593fa287c03e82b7141e37c44f440cb948a0d244ef40c18336067c003810501961474060813f028a273c5148193804e28720a2c503056e051422481858c8622e20a2ca191be227ca09fc62914550416065897f082e37c44bd40cb8196067c082850301f64f32082c19f000e030606089f881f71fdc40188410e9230144928a2a8197032c17b84b30d96001c29d819f12fa1cb407d869b1e2503ee55d807d1549032e17b805b000e14ec0cf897d22ce05cc29b8209033e0e6c0778b7120f604fc169872b01f61a0406586c1079a454493791c312061bc207dc4ad05c21bcc0e383cb0bb61652065d233073605cc0c98145027e05943e3865504c241a4133867b0bb6093a02dc19b00b603ec02d82bd13a9016e02d80cb033e06540c28105032e23fc5134185832a032c02d818502a223fc94887790f7a065c0dc89f0832f4a443bc87f9032d06e61bd82af256e276a0cbc4d907c906560cf898126fa06167f280cb800e027c43687f90ef2032c0cf891e8197027c43687f90ef2001c9e9929101830af44e5405b8196067c060805b13d5032e7f280cb018203ee0cf8a208197027c06580c113d60abc4ea40cb8182001c52789ff00fa37c450840c18182032c06a851f01f61d4c94841059fca054207dc19f000e27e206ac19f1455032e1d19167018237c4065800710da1fdc3fc88410ef24a4406a8c0513ed03569488a08818303040cf898081834df406080cb9fca027a060c19f000e21b43fb880310821d246f880cb01822aa46028a9681972a546028a90818324944bf407d980a1df44924023940e1fcc4e5402182ea121c40a400785aa001c0a880210046140456c871b034a08fa011c2d5000e008c010815100f9008e01192e105aa001c01081510f9a02e203ec6cd0171008616a8007017201f40108501034a0352010c02101820b5403e811b000e02e41c380f90a3a48ec2a0813b0ff23cac1578a29141621f42fd402181960b5400380b9070e008c07c923b025e0eec01040cb85aa001c05c80f90a3a15043fb895513bd03060d2807d85aa001c05c802301f201f42808503156e03ec0918685155a22fc06082af137d030638f88c5032e2af203ec2d5000e01f416a800701720e1c01180c101960eec097923a8197030406582d5000e02e407c851d0a821fdc42082b718f22db2065c2c705aa008c00380f9260206541c682c70fee1fe46d18b7f05722a3a060c0c105aa001c05c80f901960e1c91d813b056e2d72065d2e10045030616a8007018203e202dc18513a9008e16a800702a2016c06582d5000e03e40a8805b0e364f343fc8f2b0b060b54003815100b603e410382d5000e054402d871b01f22b645338ad7279a1fe4795894703b2162c32f866100b60b54003815115b203e456b93cd0ff23cac4a385ff06ea1de40bf80af01721fdc420911315b61ff43ed816b0dea233c01181230a3a47941788acf05860d5c1c0873b04aa095c4b78ad50a2a49d456983bd08f2175420083dd0e2e20543d0826a819706949a1405b80b60b5400380b90196140406ac9dd055e28a2065c05b05aa001c05c8387004603e428e854124761fe409d8f2b01960abc5148a0b11be4f0a065c9cd139e27741bb914680b706949cb82d5000e03e428e85410ff61d0c3fc8f2b01720e1c91d812f1866035c01181a502461244259805b058e451c30683b52452197c33f86950b9e428c10f80cb2786297c36e87d508e2175414740cb93ba25e443086c480b70e1c91d813b1432035443986c480470b5400380f90a3a054401181b92652032a011c2d5000e02e407c81b9020a0b1c011851d0e32016c8e582af0cbe234c4ee41b985aa001c01180f90a3a069438c4185855e2882082c10509fa0bac5084105870e48ec010813b055e282a06ac387247604ec4bf40cb83be2bd203ec2b10171015e3f5851d090212ec28184770db219ac3a787ab0f9e0ad48c2833901961972011c2d5000e03e428e81510046015c1b889a913460a0c4d540238a060b5400380f90a3a) (ReplayFast.packedGroup 6 0x6c29d8b9d18561fdc7938cdf197a2e520ebc03b003627e20bdc17b00761c4a0bdc01b007605444ce817b0076008c35d801b13f228a47e181d682f7008c03c851d00362efc50f8a290f2630ac1ba87f713023c9c102803b0d76006c1c38cbd186606344fc8a0b01ae04bc08d839922d2097c8a1403b82f6077c0f580231a82081428e803b075a085409f82b713d108560118205036e0adc4f541eb804635042fc41df82f6006c01182050076077c09f81e883bf006c01182050a3a07aa0ebc98110f2018a0bdc17b0336008c005809f0a3a077c1ef821503ae0eb44d041d78016027c28e81d706c605240eb83ad003614ec5078cdf13d2152c11442158016085404f41df8232008c04f81df043214640b888150076075c673811102c2123c12b81b7134606dc28e8363029228420efc023013e086428c8171102a00ec28e81d706c60b54673811102c2123c0ef825787321aaa10cc51d042a06dc1d68a3a842b14740eb836305aa006c29d85f919be077e0ef89aa83af066c08c801b04ae075c00d802307be07ae51483ad143d07a651481b71441075e00d81d702320a9404f41d780360b543fc8f2b093507563bc8674838f0f7c011417b80363ed20a5c37d09fe086208cc00b0045016e48f8a20807700ec00d881c8077016c01d80230016027c46880db856e27c202dc03b0036008c005809f11a2289a01dca5f0076006c199853b0e5e3ab201dca290037008c01d8d410076008c00592b1210618d406d801b010e016c08c40db84b60e4c37d853510e2420c31a80ed003621ac168885708624c4c30987ae811f285c4688a1880f30814011403b833e00ea02bc38103d100ee0d280230076015c005809f0d7606dc46889f1011e27aa02bc03b004601e44ba838725c2002c04f80db12fa14041c9898d279a061c3fc897f186648ec3f282c701ae04bc18e80571c46261c080820e81b723440db898d011e261a03cc0230016027c06d814b1332140403c93cc829706dc14b808f1345036e011800b013e0e1c0bd80db25c2052a0bdd2e111a2052e451806281b714040f5403b807627ca02bc12307261bec879811500ae0754138802d02ee085202bc2c702960c7412f83188077263c4d5939700764b8452f403b8046071c50383871152002c04f826907260e8c9e681870fee1fe43fe87fb143230cc91d87790fca1f6c3a182c701ae036406d812f02660c7418c869504be0404091817b149a120424c80570076075a12fc2c70a6a0bb491481cb0afe230c490825e838f4b841b683871152002c04f826914be4f343fb87f90ffa1fec619923b04d61de43ed87450e86036406d8133020e22ac39887230eb202ec23b8407038e28da14bc9ab11a226a2148c5c5063d0a3e28b9314851718ac34588ad0dd9073e0b681ce85071abc37842678cfa20ca131c7f9100609643bc8749252224945d8425986da1fe466b8802825704ac3de42378a3e140c13342298a021bd41be852102da0d8c993854305161fe4401873b1e561d2484482d71201081e1b485010a42081c497420f8a0a117202dc6c700b5057608d815c80431454010402784d2009a07cc2d501f103f607e842681730b5405c41c980923ccc24e807511ba16940e483d683fb0e7412c41938a061122030c53508c9016e1aa86588047016c0138193034a2654290831b004e274c011802713a1008e0308039041e008a030c1fd1226009c03087f91e56140c4ed89dd0fe208da030c007004e008c02d81fd0a06064c01c8aed013e244c3fc8061011e2bfc20c847913ba1bd41ba844f0c0a102c4ef40619e561de428a8acd15b208a42b7885d00c2393a114cacd250e2b620fec027032606944bc419590b62912047c71f1049018661f8662804f08a40478027146e140c1314027804e023c290822906e2140c0c98023034a001c0fe88a9140e065452f8349047217541c98a430a8609ac28a87f70ff21ff4080810702063c9c44187db0e8a02bc0588283042601841de92370bfe3e1432684af1eee0ac4310847f09ce027c4f984bd0fda096450c428385762712030c061080907f6011819303fa065604782290a06148411c85430fee210402d8a6301ca0652114c193034a260c0138193034a263a0fec3930e3e22fc34081e6804f023c2908026811f016c4cf805b08f2023c4d54023804607f20a2c5210a0615043fb8f270289008e011805b134614841148a4c832f25d496389988047064c0d2802300b6001c1488371032e14841478a050506281a0cbc19713310a4602d880912e90a3e27e810b04d509d650293cf1411008e0c981a5004506e6539885114e1008e0c984fd00b6008c1b581b9038a09d49dc85410ff23cac31d427589fa042c963826b135506e6011809f036e21b43fc87792522263a011c19300b6001c01181c512fa26640dc8a088303060413a8b1283030604730426f9cf23afc8478e328047001c04f886d0ff23cac011897c84d71484372854084cf3e5487c42578a3a1484578424f88ee10a4615423f871630ca11bc007139508be95388348283147c0a041d1941e07444dd421d86fa148445042198a3a22820efc1df140d07864d181b7135503ee07d89fc832707840c989ce841714744598a288327016c0f0899d145214840c941e183c20af402d89950a422774280854308f227420f0c2bd03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3742a085ff0fee3d4413f8841254e013427586210e1a1e4c34a8a6d0186030206ac02f131d02e60138023250a01e428e825b022a0e54017801b157a14041b788d10a822aec3fc8f2b03461c1c38285ff0cbe3d4411180c3018200b43748203234e4dd412640b5803604140bd4077805e035202dc02f004e006c55b805b016a147c2a087f70ff221043bc807706da01e44559291015e08c4011881901b901de0178ab7016a147c2a087f91e561fdc420805b03b2301403c405b805e2adc05a851f0a821fe43bc807725220db401380230172016c1bf814127420964198862125aa2d0a05cc0270046096c0178ab70a3e15043fc8395046e3d5c0cf8afa80b700bc55b80b50a3e15043fc877900ee01e4948836d1e561bdc01382f700b610645e080dd1e6a162c2058df1017101de05a802f156e009c011807901e20d8c1bf814127420cc431092d500ed03c60178ab70a3e15043fb802701e22a8c953819f14dd03c601780270036214455392a7033e06e2072c02f1f69035600d899080b700bc01381191562027c28e85410fee1fe44208f2b016a3014011805b06c60dfc0a093a10662188406a92d504c6076206ac077026609645a14077805e29f40db8a8080b7009c0178ab10232027c28e85410ff21de405a802304b61fdc4208c051e56006c02d838f00ee07647ca8f57017f067c092405b805e016a03bc779016a00bc03b40b5805e051203bc027033e4a9c03b40ab805e009c29d8fda80ff103484040639e56153a01dc171023643cc00182ce805f018c0b88027004601e40cd851d034a00bc03f80bf007626644d58fc306d21e4c4d0403b80fe009c0b8802300f2066c0d2802f017e447c01d8207015500ee03c807f223e009c0b880230336069401780bf049602d479580d51f86161c01d40d5840e281a05fc9f9133a161c047d11f141501fe01181a5005e01e428e801b1412298c5158fc306d21e4c522402f811e066c03c807f00fa0354017899b033601e403f808f01aa071c9b1802f00fa02d4795803a805f008c14780bf023a145c013825b005d035603c81e100f201f41bf83630046009c06a81b714224b5c29e83311379035603c8023004e032c96b824b06c62714198814080ff023c011819b00f207a403f899c811f01e428e80270046066c12d801b14c626b41b781b7149e145c0d2811d051e28ac05f8149143600be1ca8115005e469c0b9406380c6069403c851d033605c404780d5038e4d8c0728a2714820c4c52f40e58d2e110c31240d58a76006c39480790a3a008c12585410fee35bc06a408f804e008c0cd825b00f205c400d8a0914c628ac07c811b11a60d6400182f280c706940138023033601e414b80e50716447c047839500c6145c1478115017e00bc1018f2480c70b5400d8063049606dc0ea40e581e2039206ac02700363c9c42080d51e7e09d44cc40f9804e006c5048a61135a0b3c0c38a1a81e3046404f82d500362984515819b038e0d8c07d814b1359039600d8a61149e28ac0cd84fd06c608744d640d58d920442013c0f901ca03c428f80d5004e05444bd89e513e606140c940f1803627d406ac0e501aa4e5c07841d58c4a297a0d1c01b0232027c28e83ad156905ee00d8a2a828b006c24a40d5856e0352099c1d5252103e60cf802681ab006c06a802681cb066c01340b9817229ac15c8ae881732b7c0db8aee816b14847f140ab9432307c503407fa23e0a3c08e8a0b022a236c0b98073041622ec3fb406393fe292c52783b91441009e00d8027132e26b44d5850100fe0e22013c02701720e1c16a80f9000e1484055849100c6447c63c8627109230243f18139026602d465a93970712189423c80e510fe1cfc51b40e592fe1ae44c640b5a6c64f32055c00704d203e405c852100c631e43138845109230243c387e30272252c43680d9111a29341038303144206944c340638172006c4588a6300c60adc4c881a51455009e01380ab00f202d427e9397038e27aa05ac01b13ea21a435d802313e60dbc0db83a713d60f7c4bd85b522e6041c0818144815701e40558027016a140407840b58036039442487e310da293401183df272e08e41c440ab804e006c5048a6300f2006c45881b7149e008c1ef80631321009e29080b5004e1aec1d689e8804f148405a81df0a02046404f801b004e05ec0d180ab110e31e46048845047e04e40d280d9060626120d1c0b50a42068c0efc01b148a0eb4504417b856e05ea05ac119013e14840b6801b03be27d443489e90d661bdc1c58c2b09fe10bc4278c890fee1fe434e869f0c463c9c3f29279027204cc25a90f5081203843b1866b0e12181c1e0824f015e02d401b897b09320a3c4f541df8036298c0d18a4281f703ec522417b803628ac50f81a313c9044699a899c807728642a78a0e803700ec0bd80071a82006c29d81110359075e0e58c2f088e324a088c03b000e05ec37d839d1d5205c448e8f3f000e096c1ce801b103a420c31a857c8077008c0bd8111007635044cc4111840a147401d81110c5a075c0bd801b0a76281c3818cbd19be27da088c02303ae05ec088839d04b61bec01d82050a3a077c673892b0a32002c0b883df0fe9077e0cd8ae106262b9a088c17b040a002c0b881df0a32339c1ef81110fe9077e0eb851d0076077c1b4879313f9077e28e817b0076) (ReplayFast.packedGroup 6 0x30248dd84db1089039e29386f701cd08fe165867d05dd08f61f98dba84730ffc41341e78e3a079a11bc527263908d619b822a84631a5c115c37f1ed508a66a6844b0d5e1bc437685991065089e9aa88f481cf05ac30480e6843b06844ca421580b61fcc10a4219822643ca10ac1a5030d083e23d851111ca1572105d3af21a22532103c56322e9031e28890de80ef031c03b4089811210841ad80850bfe2c62102c35900060bb20aed19b0e0102d602d8609034502a60bd801b01520cb40db40a9816a006c163817b066e0614102875b02ba02a2102c01b02f60cdc0c282c7030e06b481d8023055e06440e591c921e6197c0808e4500b5080e02d817b033644cc0c341eb908a21248de87791e561e1c8d4822a81cf0dd44b7875d098a20d401b8f2703660634073818e83d33eec47741e1931243620efc23d1dd6190c3258f1483b33c5c3258ef683ab45cc3bf883f12dd000617f864f10421a9400088290f3a24ca06fc3990d6a47fa003c00701bd071e003931a8373001c44d41b7800e28520d1c007147d066e0038a488333001c4d34193800e2ee20c8c00713b1061e003898a830b001c4e0417b800e29620b9c00714b905c60038a3282a30e2c2938863108a1e0c60c818d0d2a10ca0a5c98d140a292c52082df14bd05260a48201053616e20a4d2d5029207dc0e68285218e165c04a82488293013496a820103ee096c0518899259a406495f87c3039a431c2cb8248828b096c9798f508283007420a83d08267165c863412b8dfa1bfc10f41298e3a04a41ce917882531a9c90d412583963d2412e90f2823b001c5128a15064a280a08dc0751fe90136026875b0592247208ccf9f11d6457204ec50d06d21bd441591b7033a076c3dd87bd0c0218243bc9173020e0b643ba809d01761d6415b8732820b3b249aa8f0881f7165c88a40f986fa14341b3882b033204ac3dd40d5866e1ef44154079800e01340d38078818f031c571866715cd031e334866c8033006432f87ff188a3c0205fc5ab017e3b9c1fd8ebe817f0ffc9c740a9800e02a205ac007140628941998a58815328944ec82af13dd01360d28007009a066c05a80bf034e289452e89a701524b5c15f89c0817f002c913809e816b069c01d40a9800e066c0d38a03144a29744d38a1501520d8c7d883df005d02a6003819b034e002c04f8a03144a296c52e89a7142a28fc1b18fb10a1200bc7b09088805f001c501802f14b501360d3804c80ef08d4580404d800e00ec0cd89a7009a29742938a5b140629643348a2506660d8c05f8a3f0a1218242bb82bf0c8218844e08c8d25aa2852026c03b0016089a01dc00713de0adc512400b834a001c0d38a25016a001c06a811b19ce002c0cd804d0076031c0d38a25134e28fc50a83690a1204ec03b8a5d0152197c8e091cb13820b0c195830a80ef001c06a81a70016066c4d38a2506fa00ec0638a1502761494026811b19ce28fc03b819101ae3dec0b8839d08be3e02026c1a700b500ee0cd800701aa069c02d803b0016289452c89a7009a0df4163815d025227042b58a48807703540d3800b04b6066c01d804d00b503d61ca82032126468a06ac1a701a903c629584f881cb14940b686f50a0a162206ac0d501bb001c50140d5834a037400d805b000e28541b7819b01aa269a06ec01b000e002c15f89c10536115405a40d58a4a0522065c37f239902fe003872f14b20ccc33482bd13b20f7c75a40b9800e02d615e89d881573f9c10740a9a2b61c1203cc9d9057a289203bc0630f05016e0038a5a809b006c0038369134e296450a8525065a02a2017cc4f1491009e00382b713dd002e00581a70047001c4f7400b856e002a00dc0071449002e00381a7034a2892003c02300f2001c03b851d0cb6008c003802700ee016c00d850104b6002c026839b015601e4017897f0d420be203bc05b01aa140c00d8023000e009c12d800b009a0e6c055807900ee30144228779271202bc7a4924880ef008c003802704b6002c026839b0156286202dc01b00b6008c003802704b6002c026839b015601e428e804b14160ebc602405b8046001c013804b00b5006e05a80b906f201dc1b38503004601e428e8007004e096c00d93cd0ff203d43bc832b02fe217c4e340b98046001c013825b001601341cd80ab0036286a05ac023000e009c025817a815710d46618147086e1b1c8b4404d8046001c013804b01c9008e02680ab016a140c28f85410fee210403c8c0513ee008c0138df11332009c1ca825b046d02d6017804d12f902ae026801b1411016e0178980809b0134013801b004601e4005825b0156244c3fb8841016a02e41c7805b1f2a02fa05cc0790156244c3fb8841016a30143fc80b9250e135c50540b980f2032c05ac0ab00f2244c3fb88411e4e008c005801b016a016c5da8cbd017d02d605580791226200c3a480b4815701e428e80270046096c01780ab01720e3c06a85010a821fdc4208f95180a067c53440b9815601e428e802f017214042a087f7108230144bf40b9954e01f454e40ab80f21474017801b153e2af428085410fee200c7938749197a2494539405b804e08141a28912809b02ac013839500b6008c03c825b033e013448987f91eae02e411b89aa8173006c531404d804e008c0cf80790a3a096c08a8395005e02e406a850106de)) (q (ReplayFast.packedGroup 6 0x16d40508005083a44da055c0ab235506963ea87b0834729e4346419f8092008a0cdc2bf1301064e024819307a9066676c8eed02b23b120c9c50f0a7d06464bb82b312f506264db82b513c9061e2918230805f0ff4017418587f600ba0c1c3f9005d05fe1fb802e82f70fd4017417387e600ba0b8c3f1005d056e1f7802e82b30fb4017414787ba00ba09fc3ff005d04e62ea802e826f0e0c0e74001842e0002098c37d20d504768b182268233019412f40cf8a1a07ea04cc375092501e603c81a7038a01e408e802f11c20d3c230844b10261c7408c86af22ce23cc2f6833b1ef2026422880be813300bc2f6833b08c604cc21c828104260b9c067845101322edc7418ef91c0a16ec53a411d80f223841a8871d023214c435781c1050611b426f84ef09060c3203cc24d038a06b408c81c500f10466003871d0451044e354815880ab1704276400380aa000c5b78118821f069c003410b891a1b0205ec0bd000d040e01784c71eba4e0a05fc0bf005d03f623a802e809b44544b085de804f0884951401b847200ba004c3bf005d001e004801b004e001c15e82bf032201340c240ef8016027a054c5150a1a0dd43bc8f2b0ade05fc4a384ef0b7d00be06e802f015103b628683750cce46ac240883b107a1f9c3a3849702fe0ef447b40a98152064a06ec1ab001102ee206847b0a5618d4841892708d603b45a9402f9eca0af40b881a7130602ec06e87bd146e274412d82bf137200bc4fd85711e9100be492802e81bb260c51b8f2b02e2153c4538a2c81b311ec10790c504162fa205dc1a102e102e67888f030daa3c4a059c52707163c9c42092790e1e4f3c097869512d6027a058ccb92566333a054c1ab143901f626f8b2480b714a4474404b81fa0d8201dd15d278900be506899f1eca0afc4dc92d725aa18d451c402387ae20341ea40119e66169440584a1081e0f5a004c1a5000f06e40c3800902f600bc0cc804b036e01f416a805b0a1a0dd40088173000e00ea008c0230726008c00883a880fb00440e380228097008c87b80118022008e01781ac802300bc0048187002206dc03e802300960374058809f088202a2025c07d004600440db8009058e468c025819117d6044c10c922908421c9427a818305760612058c1990a4a05ec0588173243a4f3c34b8185108e0cd42eb87430dc102c60bd819900b619a47a6883510763c9c3a181fd030a35c4135407d802206dc0178199001205ec0c3816b03720e1c03e80dd06da02a402d86f50a1a4b1c3348f4d0336391441a883b107a225408381031e4e1f643a18747013e16d42928cb9199e04e406c87230eb205c42ea9061066a0b0436e82b1096a12e405d841b080501f600881b7058e0a1c004818700fa02a429a80b1040604047118299056221dc0c840b1805e06640c3805b070e048c24882c70a1a0b548f292290cbe19fc79a88331616027c29281fa81530024392407d86ea016a008c05b030e0024008817b02d61bd41ba807d01ba19a47a68835107620f48ce87a50e8e094412991fd0b6a06440df80af04f901f60048187005e06645f5817b00fa1ddc3bf8f27107e32f44b791a9013e068c576819a80fb061c00885b5015e01f412c82b1032101f615a8184807707ac8ee4011830e0024017819900b6008c0bd80110eba391430586690322012c06e401180b60dd437a872517d6008c1c1817b02d6004406e82c5065219a47a68835107620f43ba87a50e8e0b8c2da81bf015e09b448581908023040402d8023070605ec16a804b03221fcc305885b106a20ec26281a31e4e1d0c05880b3197a027c008818901ae420c31a8aed10ca388a008c1b9026204dc00881710eda175408786670af500be01d823700fa00ec0c3819f00360d9c00480a902f605cc11e822b0d2a1a5c04f815b194600ba03ec0ef210d00be017803b830e067c00d8367001202a413a819f003602e400d8d41004d00be0a38173047a03740c3819f00360d9c00480a902f6042c1dc826304550026004819f047e06dc01d8009030e006c0178173023a0374126807d013d047608e8185045e008c02d81cb19261ce4485411d857e006a05ac3672112251c32f85ff0756472408091ad064500be0db801b06f20d9c02d80b503b60e943de8f2b027e3f5401740b580b606dc00d811d0656061415b856d004602bc0eb80b5098908fe11f801b001237c4013423f833e002201dc1910012067c01d4215980a027a01dc2bd00350026004821525c200ea117c2b70035085600492b10359075e0eb81cb047d055e9488f590ad100260048023033205cc0c381b90492016a004c1ad02e606640c3838f042a012c02d819106ea1fcc004883502ae06da10ac1ad02e606640c3821500b608bc952860b032108560d68173036e061c0cc80dd06da0e3c0ab805b106a4a9410a8190849314341b9824883b7006c05a81da84eb006c0b98007045608f6291824d013d08e69ab8239047a36da135c5d7066a1b7a117c22f128d03c6288840d01e1098e04f8695252d014e0298a7e84bf16dc85f405390de014c9ed425d8a1e4472000c5bb000109662b6805a8217006c0cd8259030e042c06e4259815205cc0c388e30335095e04b8f8307d2119a127c73705f60f52126c1a11fca08de0cf803a8057169c01540e786ea08dc073424b856e0eda124c6272422) (q (ReplayFast.packedGroup 6 0x4644d0809913fa032c7ea8155059a27a2065c10f130a04644d080b313a64ce495383b2816302cc08789850232268404c89fd099e02c45078337137624341729338816702cc04c89fd1486043c4c282bd13a60b9415f89ba8167291408789850232268450780b314820cb413d809f1486043c4c283670232268448087bd06fa001c9958863147502ce0878985013227f408c89a1000e01e4521809f057a149409d89d3056e04c44f481011ef604a2058c11913420df4003932b14ee02cc51d4099800e02640d38984813304644d080dd143e0df404c846f148502665218a410132291406e8a1f03d6287c08c89a1071605b40038269034e261415b809d109627a4198832503a1026608c89a1000e204c03c81a7141e027c4c284e90356287a032c0070132068403289ad14124a1c1988783138e28040fb80b10f1a027a032c3a3057a277c17289c702aa019204cc369074a067404c87bd0ce20ae45044099800e293c0b58369074a1ef4431809f0c5209a40d089ad0a4a027407c4091800e024400386d3034e264453180cf1436032c00280990329033e1be8369000e0f6453d87bd10c6293a065c007034e264428683c914120b1c1728c1501aa271a04cca630746001c0d389910a1a06844d6837d0792282404c8a1b029e0b1c3f48337138e3034998409986fa068c0034091834226b2041c2bd000b001c4ed8005013e03744e781a712f206e404189d50122277c4ee91ab258e20fc4e5874923b21cf44e640918232265426784f7139a272c04882b71391024608c89950a4e243449889af0d2a08d2041c9db000a027c06e89cf000e069c4bc81b90106277c4ee81510439020e003889513ba273443188d480db230400085e6800b001406e89ce800b276c00383a300da272c4ee931f012204644ca852506fa020c4e681a712f2001406789d501f23cd409183370cbe12ac4d79075068e12140e980df22cd02464ef809102322652048c9db019621243c388450ef22774048837f0d2e148c0368861000e069c4bc850d031a02648de41198342001a041c9db000e06d40d3897880db001c0d3897913b6001c0d0899506fa11bc4ee40678bce000488a4065810628aa02cc2bf031101067608efb02b63b52000c1ff00b205742ce859b0b2e166410980011d963c6c7378041229e1e243c887c10eaa0194707845308b2071476f8f190482446c7484065842601940e28edf04823a442de86f880cb084c2288f1902323a4412091851b8d000602c815d03fe001c2cc859b0b3a00040fd806d028e01642ee815d03fe001c2cc859b0b3a000410982411d1a39a40328b6700ce1e2477187c1051a24cc17b82fd1dca38dc68c816310de082a036c15d00b216740a382130c7a01b43ca8f9d16ce37d422c8e7080db051c02c815d03fe001c23d85990b361674000863d00da116410c8e7112322c341018dea80db05742ce85dd042638046fa817116ce363c3c482411fba37dc03689330442384a0a3c5dd02ba01640ff80070b32165c2cd859d000216041098ecf1cae0b7413981c30f1218f43e08ecd028e11646ff41479d723b3c109847b01a61d442f0886f013e051c37c8e7b048207ea000c21308a61144000824108a218f478e8e711b92078c7084001842609140dd90e70966089c000863d1d25000611480010b6e04640f981ef07d60bfc70940019e3a39c47088001051a3c7c17e83eb1c8108a63ca8f9d16ce2eea113c63d1d9908862b1856720ce418c0ed42199dc205c46e441f38b6e04640f98dee83ff01640ae859d0b36165c74d8eb103fe09046d881711d3e114431e8eb283ff18f4759845108b207fa105c2f50bc10576003855500b3001c2cb815d0b36016406380d31dd105be4ed82bd144d01662cc815d1dda01642ee85970ea2178202cc2690b32165c2cd859d02ba001c0638e5d04261244437850f095a129c7508ebb1dda0b740b7841f209a41948738faf1b7201640fe4203884a09dc4e941ff9d3e39dc72980671bf507f6019828883f7370c21581dd82e23b720edc06d03b9075e0eb8eba81b7036c51341d79b7205c476840018dae00020aec1fb0b3a166c2cb85990bba174c00381db035603f4003847103ae07f451d81a714822614286907513fa0ccc334864902b907f652080070cce1a3441d87430dc60ccc4fe81a705ea4d744c241db800e11c40ed41fb800e03f423881db148507ae15e89d283b7166c2cb80c683af031c50f413f9a9204fc6ae41cf8aaa02fa0e3c177005907166e38edf02e23b2a0dcc36706ca25e20d7cf03027e3bc2071cec91de206146e140ad800e143c26f814f09ba132c2a88511049e071405f81ff02d2132416384e5015a02040d782ee815b001c28784df029e137426585510a22093c0e280bf03fe05a435b81ab0d2a132433991d9034206e416384e126f240cc1a780e3239203449a19331237a035c05683e9060d0716003850f029e137c26e84cb0d6e0b1c0b38e22837f49848b341b98a26001a0dbc6db0ad906b600d85551b863b740bf8f0283470cb43f4418f80de006a085c5b901e2042c493410980863e0a072d3db272212aa053c52b014e434472440a78a56187c0538ffc816702cc3dd40aba6c218fa050d1f3093d0016292850d06fa05b41b486f5235202ac0728481106a20f408481a31e4e06cc3a38cb9031e) (ReplayFast.packedGroup 6 0x48c04c80fd03a240b40e08a4a83a301c404884ef12210706004843c82074ecc0b2801a80e305c404880cf00e101de03b80fb091204640c0808b03be009c081819900ce407c800801a82070f9c25f8091003226a207dc40d022e05c40a68039011213e203bc08b0246077c08184ef26aa01dc0b284c1017e03ec89f40778116048c9aa84ef03be05c40e780bf02ce01dc009809304ad040e0e0814d0116048c0ef817126aa01dc0b280bf0b2e02441f3810280ef4d5408c81df02d2073c0e9856500ee39ac0f882f48383022c09181df02ce05849aa81d08247057424191948117077c0b8859f0382022c0ae8483029a15948c886151fda048c6318357277907062cf81df02e2045c206835f26663dcc34484890ca6070404880ca83d304644d541df80f2046406e810f03be26ac4c78a6314520d9c2fc82bd057e27744e2825b25ae28640f487770f76249450381cb1e9241dc057901b149907a60b88f27108230dc7ca894b119213bc06b829d08d5077e03c85ff03be13143ae8947106a20fc793874903ce267443c8a2b049200da0f3c0af00f20adc15e82bf03c6264c4ca856d13322494006899a83c73c9c057837502d61bd41be81b3006e271c4ef80650ada286c4928a08806f00dc21d41df8bfe021403c89751302264415b82bd057e0da44bd897912ee4b5c4bf8fb10a9e4bec04c85050bde261a0ecc4830385074e7768eff03063b1206ac2bf01aa264a0e8c0bf039f0244067880482e7166418886ec808301043238f02808b011475d8eb702e63afa022c0451da2056c773404582b2060c7694007808a001a014c029000d031e0638006833f067c00341c59682001a0c9c193000d070e8548006814f029c00340a18142001a072c0e5000d042e0858006817702ec00340ed81da001a06cc0d9000d01f603e80068047008c003405380a6001a0ddc25d000d016e02d800681e303c400341b9841e001a0dbc1e7000d06b690d800683571f8400341a98856001a0d3c3b1000d068e33b80068343229c003419d8a5a001a0ccc927000d06564a68006832321d4003418f9026001a0c6c801000d062e9ed8006830323cc00341758aba001a0b8c529000d058e295800682bb143c003415188f6001a0a7c71d000d051e2ab80068263155400341298aa6001a08fc551000d04762a68006822f1444003408f811e28aa08ac61701f3165c2cf86ee81ef0d4c7c540e788a212a206fc0fd013102d62cb8914815b3e6400340ab835a001a048c5e70002177a023cfaf00263852022c55d102a11ec2068f990c8a229421180bb205e02ac0d44029891600a2013c14f000e009c00680df035600e423d8c21008a011c04880871e7e186c2f08f108123043c068811724c21daa023c00d000e06ac01380db029e1f4423d810f049a011c04c8189265a17e40c5819101ce0242023c14f000e009c00680df008a11ec0d59167023a308407c816710ee17840a78007004e003406f804508f6047461080f902ce21dc4b6403ba2be011a006c007004e154423d8c21029e174402281ab021e14bc84d878d0d6e31b408992c107d2114422684cb0dda13cc2cc821f0bc6488c1208169007600b4096800d0bfe159402381b700a317e45144047a7ae260201dc11f0619009e0a7803b23ae0144003852f029e02b435b84cb09e600ec21681130f1a17440228f99004e07a437780bf041a011a028c14f015a1adc003805b0076004c00a83070169011e37793030509009e0a78007007610b47cc8045021e009c0b4811f00a2159407b4027829e001c056803b085a3e642b28045021e0254023802701ef060420f8936815b00ec00381ab01ee02540568727029e1b0c4eb908314c902b600380450a5e053c2ab80ad01be04c2086c45b03bd03de0a780df0076053c21680be8077053c01d91bf07d21adc69590a500ce063a01dc007021a01f402280f7058e04543c68757016a00ec0b381cf0dd6163208ac00700fa053c06f811502ce02d208ac2c7000e01f4022803b039d03de08684df008a043c27884ef0a5e03dc003848b091206ac0a7811510261e3435b8169012e38b491186ef26061a448188c97147a459a08ac14f01be011408684df09de122c0168007029e045432280c301464c3c4a684bf025201142f041298356186c09491e31e0a39941398004825302fc04b80192446036a08ac0450c36043408783d50bc2066425f801912b104360a7810d025204540bb813f82ea00b2094c0070a5e053c26586b7008a155c05681290263186c2f081d8825314bc0a784cb0d6e033a08ac0070a5e053c26586b7005204340228553007201fc26183d5082a00b44828167019e073a022c007029e0454241810d007201140168177082a0972022c0070a1e053c2418121008a05a208bc5b30009037e2f3800101bd03e66e1842b005e3c0a06fc0cf0522177a06ac37d02da27144bb809d1365033e2f380011eb9004605f8011019704fc5fb40b5858e19cc294814f21b643cc91481ab0aaa23e418f90330d7a087c023841304ae21dc8b340b38716039a058ca1113ee055c50c40998132037450f4099948604644d080b30a4e043c4c283670162283c7d88947013218f49314099813227f408c89a10166043c4c280b1141e045c4e983671f621434195927713761ddc05a40b181622904059810f130a)))) (q (q (ReplayFast.packedGroup 6 0x26c07087650ece04d40fa40b59c7e03ec0408ec902e2040c3738ead1e26414418080b501f5040e07d8dc300ba3c440818f1304f22a8410981091d1a3eec0fe8e688213370c764803508a6305c706410381f61a5437640b5801a0022040c1511c29016625c8e3e80ab03cc06f8ee68053011409880b68047084c02c400380aa084c0148c4b0046000c6d040558006084c081822d0426022401485c321b100a60cc8151022e084c01490c500aa204400d4055842600a4056819500de4402014c151032a0154084802880ab05440ca804f00aa3e0c00d40558332166c87640038426042c0018c4b0426000c0858f6f11860e54040815102c6045c0448dcf0b2e02d43d180f1028e015483e808b0b8e1bac0868547044603242e4410d8fae118c4d240038426000c085808102a2045c45780231732373a001c10b0006040a085c1951cbe0662081c08917ba02b207fc01921cd007e5a9801f240903f66208195053e066207bca0b02762672028c5c100a2178a079c0cf00ce3422069c4c51431031e08c899c816f3b7405b8ec8814b0fa401640958a4646ec4d58975133a16440c6409380d2254a048c9910d4225fa046c59b02a20f4a044c11702a2437a03fc8e702c61134250406982ea03c40278fa90ace158c2a4848e80b73bc46e1817b1db9014e7818ec903063bc2028c56306220242017cdc31e0600bc764404b9d9207746e14041856e26c201dc041026200ec2cb811d1e421852020c05300960144020811d025204c406580bf26aa12747f640538262022a025c07500950146020813100a2158c2d080bf00ea00547fa4051808204740988051017e3e7c9aa91932122421402993a500263fd4868861908d604647e7827c80a325a40988075002a012e4c48ff48083047409885970c2a04cc2fa808b0ae900ee098804512d202aa015c039005204640218117032a437c03786cf0b2e0224085402983ae00a46d981591b6d00a60eb817b030a3ada00cc01d0032008c0248167033e3e0c0ca40238092441200ec01902ca007400a813100760104011815b1c7e0bf40158ea280470594011803b008200a400a804b05fa3244647803f1c69012e0b2802300760104014801519fa33ec01f8e9c8083005409880231d1900fe08f84d08077005400e816703b2009c004ca110012054404c402b8bce09e40b98592805338c417e82ff1c79005604580230032059408780c70052009c00a80df257e3a8420f802a8053022c011801902ca059c0e8878d005209e402d4029818e1ba437584cd220a07e406f804300520bd40de841f172500ae7408ee7037a089459440238032059401140299cba386c16d8ea0803b00640b2801d0047009c3cf401d82ca006474c802302ce386471980f3023212cc73c8069027a1dcc3b8879b0fa609bc014801d03f244c472a8287042e07b2014c4b303b63ada011ce3305ee0bf43cf8e78803b006400e8043035244140b290a4803b00740d48eba803b11c40458445083e026200ac015003a025a00cc001003205440114019800205440498001012a05940458019276600a43b0802d0146065200cc001022e05c401c809311ba0844045809501ba01fc0ba81c9091612fc01686ef0032030c0b740238116031c000c03f012a00ec09880a500021bcc0b3802302ca00ac2dc804b27664c8c8fa80408097024c04a803f007600b41308131014a000437880f701f900ee0b280d3005100ae052803f026200043798167012a008c0ec802701ba17a48b38247039600aa000c16502e20294089803f023e04c404a81670046009c049810f0232037400082410bb604ac10f841318c6195c01682650096114c22880fd01ce054c2fe86ed015e17fc32f803b00a1012e0b881130002176c10f84cd0dce012c49080e91e22090c109856504d21b9c17a86d30119012e12184cd0dce0bd40b881130002176c10f82650256104c27c80791a760e84025408d954206a473482dd011a1e3c3d6860f067d02960b281cf014a059c04a802303b2043c0a5803f026204e478140fd823e024c04a80d3089a071c26140d3823e05940b38171089a03fa052c0950126043c06e912101a6029205bc15b1e05029601680b70149034e0498095224200b40bb8167040a00fc08f802303b2043c06e8171082a13e424480a503960bd42cf8688814b03440df403f82ce025401181d901be026401f80a501a63a5a03fc171038204fc03f403f8116106407e8609007e029475e40d381ba106401f8027012602540458a2914320c94503912101be3af45148325140e106406980b7839609c413f40a5821e00244c38419014a03444ea80b71bbd02960138a11021e022c0818285014a4afa081c1cb13fe3a8419280dd14410296052808b04fd03ee2e1809080e3059c05f4011890605c41af80fb02ce05840909051038a173401c8071002202fc029814d02820f1a07dc4830386062c1af8171011600e4038819f0206032c08684a0811705c40ef8123011602842418b1d031600e403883c302ce032a050c1710246045c0a381df01ba043c39380a10b2e168430980bf01f62a1c05d8b23004e1efa050c0dd02e2048c08b814703be1c9c050840d01f6122422383e727a1028606e81710246045c0a381df0e4e185c0918119021e03ec3ea80bb0141070608b81771e9d048e0ef85ff0116) (ReplayFast.packedGroup 6 0x43c057897d0666004a007c10f001d006619981191331004e093800301320e943e287bd00c6263a003c10f015e001c007c003015e02640f48609098a002e08c8974800f043c1be82bf000602644bb89b306661f12001c003004e0e8c0058006801b25d44c680c512f9001e0a8800d000e2b0c0568043001e01d408c810f0142029c04b86cf206e30bc7fa400f80560112003c11702a20674003819900ce006a003c151022e067407d80bf019642148f1803d0026130400f848907ce0d0c2238006801b054437d808902ea4e2c0278fa90ac6003c06580ab007a024c05d848b07d200342089166801f003c00c811a801f05d40ca8199014601bc31a80bc8017058c08b800302a206742068021001602240ba85f304760f34007817706a200b403688810195002e0b18117000605440ce840d001600a406b908b08ce013431788330412032c1af811a8053058c00181510052422c4198c51041100a60b180030042045c0a8819d005202b41e685b900620d44822806d00de032a018c1630006008405683cd0b7208ec0a88117033a103437d803d0376082425184a1013e010403d805916a6039401383a3056e036c21f881b13c500a60b185ff010a00f4104800f106633dc0758b530331003e0b18151081a00f410480bb07c5002e1e5859f0b2e01c425640038302009c1d18727001600e457680270746027c08c8003005e26b4531810f1322012c0d0800f1435000e04f81190006009c087804901fa00a401889ab138a447c96b8a188063148c013837f006225d40d08845180a1c444cd862125a500c688f8f2503560e544bf4029804e027c29181510016045c06c80290d2a47dc15e884512f202a44ee402982c6081c452815101f204543608f21244a422a012c99114c614341e4803114c20c940258a1a801700a4005802502c6054420681170032028404481750192030c01c93710cae0294055402582c6054420681170032043c0508b0f011205d40dc9057009e119c0128a89025a13040b44029821e058c00580290302054420680270746045c0508b0f011205d40dc804f08ce00e4555937109861bbc39340298302054400c9121014205d406480c3005a46fc1f4801b0dd2074200ac99913ee4b5c4d9400b813e0054014800b132100a60b18015149e009c04f80290006271c206811702f20d9c28384950f92072c8e480470cbe04040be877b0fce3d12014c629004d005608c809f002a268c0138181057a26541d189ab0e4e0adc4cb8035180a00a442240359336043c0aa8196805306840878974802b009c15e80ef002a25e40d589dc802b058c01480ef013e447c0a8840d0006005406b908b08ce18843198c09025e046c7fa816901ea4a0c49689b4802b058c01380ef00520e8c04f911f02a2045c04a91bd0c4218f48458199010a03a402880ad006a163c00a83c280a31a5405780c90182034c0484029804e03bc024809e804f0374514802700a228aa013c053004e058c02980dd031e289c1cc86fb02a2015c5108021027201b46ae820901e200a402c807500f602fc1e581a480b343445a98d648053054408b819500360104014806f0019015e02980dd031e289c514809f01da043c4c0405381ba031c0a88a0b0706014c5158117033a043c5148a271302015c04f889d027632e451080a90f05015e087898100a628ac5148117033a289c0458011144246a441e87470b6a02bc0ba405381ba014c04f824d021e26744c081ab1451014e06e870b011e031a028c119021e26740d5898080930124313897b132e06ac4f9404b831e26440328a628093050c2918711108a17e415b81a112f5011e0b187c905d900de9088036806705ac0194031857a00c200ac4f3002901060a88060803f12fc00f403f82ba480a01ec117102900d60a890c48067041c02b403182da0272017c02f07160df4515402f933a0dfc4d6402380be264200ec1a722cd005e01180410311005600984f123c601a2009c01700260f3499f400d809e1d02004c009005e005400680b701ba0074620832101ce1bc42af80da801b002407f802f002a002400e809f0066033c3738f1100a2090c10980311c7e06a4193800c80673c4c02c8edc8063059c0044015805e014c0178009006200548734031805e3bc406f81170056207c0a3402f801200bc0b3807d0302064a017c009005e084c88080730062086c0018e268063000c7cf402f82a200240b380491c7e3e7c1eb83d50b4a1244788800d9cd200f470f40098012016c071800d035e370a006c00d02e206440a381171f7900360c08046801338fc004802f1b863c0c00681511e263c0c0bf8edd1ada0ef401c807f1f3e058c228845301723c447348f0d1c1a16143278233006231048288639020900c62d68e8d060a316c14a87990e6a1fbc31186a2801b370c0bf8edd1ada00e422985cd02a200fc7068f9f18823fd42288e691d1a3c3401985b1052a0172004c00907b6012c8ab8e3f00d6370c6f38031001a027c02c8f13019e1d7c3738aa104263c4401a8e691f763a348c1868e806b084c0fe8dc2801b07140464009806a004c01c8e3f1ada3b7407d8faf02a211340dd8fbd02063b24373800d1d5a3c4c1808008806b38fc6e18edd08a638340408ec9006a02d46208faf1d1a05442288f0d052a16dc02ec1b100ba043c04f88991bce)) (q (ReplayFast.packedGroup 5 0x26ac4d486090a9e20d441e883f10821d1c3a48007135a1d2c26281d5056e265c15f801b03ce0852003c001000a000c04c89ab0a9e20f43a3860913521d2c26282b7132e02bc0a281ac800b0df400180990a1605ac0938001000a1eec3de8f270ef23cac0be93890a9e003c52f8a63009601e40af40058006026415e800110560afc0028a5f13ba17e44e2814914320c945038f67015e138c066877714c63c9c03c84a4800b0afc415800300020264304854f098a075441a80af1e4e00141928cbd013e079c79189c30ada2812002c0030132182426280af0a9e20d40ea80b3056e0afc15e837d0002001402581e3136a278c4e6814f035a15b414580b0800b000c7918a17138605244f8400182321b4c041810f000a25d4008800d000e0afc2c7897700024b5c4be855912fd0006087800512ea003400587a900010016008800d000e1b4c1b38013002a0af40c38005013e498412d82bf1ea209f44c98077039a04c44788008802b004c00680070da60cdc00c89931ece020a009c011001a001c36980030132133c12580b3057a0cdc1998005002a3d9c4e240118da60e8c087800b057a0014003802f135a000c04c899114c600940ea82bf1412040457b89c6801b003400580070da60e8c0018099057a001415b843f002e27d4267824b13c60ccc09289e0801f210479386f7036600da006c10f27ad002e00386d3021e003c00693d70746066c15e800a801b1b4c087800f000602644be800d06c61ef47958cb3131d003e369800301320af40028007001e26ac0088013013e476450c873d0f7a1de4149810115ee0afc4e240138da60af400286fb036a28643d485f88023003c2fc800f140e26ac06287bd0ef24a44526800301320a4c08083330da60af4002810f01aa281c19986fb0da6000c0a48a19010e09ec04f818b03b200fc008903500fe425a007c6d30006026415e80050a161bec003854f107e1d2415f8b07056e003c009801b079227dc0a489b28037000c4c981491335004e15b899707922782007c00f0f520b944d8400f936a3d9c4f1400b800a3d9c4bb4007800602bc04c800700160d9c28593890efe20fc65981e88017043c00540078006043c0688007001e006c16386792032004c19b897704024f5a009c37d015e004a00dc00f06fa043c057897f065a004a000c10f12fe0cb400189910046149c88f8c190456027c42383410f4e0c2415f81e512ee00048f3400f86fa000c057809906ce142c3e29389057e0adc196877f107e32cc50c8003021e03444e2814913e5001e001810f01a202bc04c8007001e0df400d87c5056e0cb419989f70292278200dc00f06fa) (q (ReplayFast.packedGroup 3 0x374000898114520dd4002814f02322674004834d1f7e002c0d182670dd9002e0028009069a3efc03c809f000203740c78a0b029e000c04c83e11f8a115c41a920f0cbe47240f086f28013053c6b08397036d001e06e8001034e2794514898100f2027c0c7800713f2000c44540078002282c1c083750dea000c04c8119133a03dc0888525026e41ac3c1878504aa3cac3d38033241d001606e801c80030464087800300020264002898f12ea26342a788351e4e001c0c78079094a25fa003c005132200144ba80030132263c2a78835108248444bd81270746066c15e8fb112ee25e496b897e800b000c0008099000a) (ReplayFast.packedGroup 2 0x6e80050002000c04c810f023226044ce80b31451001606e8005000228ac0008a29144e000c04c86090272001c09880f31e05001e06f805500763ba2002c00101ba28ac03c80ef01ba00044c08003013228a43048007144200140ab89f8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32723 : (runProg 6 (evenMask 217) (s32723,get4 s32723 0) p32723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h72 h76 h80 h92 h94 h100 h103 h108 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R Z4832 u8 8) u72 72),Z972,Z972⟩,⟨(R Z1839 u44 44),Z6010,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2736 56),(R Z7144 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4010 u8 8) u72 72) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5086 u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,(R (R Z7605 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z459,Z4336,Z459,Z459⟩,⟨Z1370,(R Z5310 u126 126),Z1370,Z1370⟩,⟨(R u45 Z2332 45),(R Z6512 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R (R Z7821 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z696,(R (R Z4757 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6676,Z2522,Z2522⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z996 24),(R (R Z4852 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1937,(R Z6058 u92 92),Z1937,Z1937⟩,⟨Z2787,Z7307,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4032 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),(R Z5138 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2179,(R Z6290 u64 64),Z2179,Z2179⟩,⟨Z3018,(R (R (R Z7705 u44 44) u92 92) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),Z4428,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1411 u92 92),(R Z5342 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2386 45),Z6554,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3300⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4775 u8 8) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1604,Z5656,Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R Z6807 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4873 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1971,Z6114,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7394 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z282,(R Z4151 u100 100),Z282,Z282⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5196,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2230,Z6396,Z2230,Z2230⟩,⟨Z3043,(R (R Z7749 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z541 76),(R Z4547 u126 126),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1469 29),(R Z5388 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6594,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3331⟩,⟨⟨Z904,(R (R Z4794 u8 8) u72 72),Z904,Z904⟩,⟨Z1731,(R Z5736 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3989 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4902 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),(R Z6168 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2947,(R (R Z7547 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4216 u100 100),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7793 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4668 u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5451,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2505 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z933,(R (R Z4813 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1788 u39 39),Z5978,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u120 120),(R (R Z7016 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,(R (R Z4837 u8 8) u72 72),Z983,Z983⟩,⟨(R u45 Z1880 45),Z6018,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2748 56),(R (R Z7154 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4015 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1149 24),Z5093,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2121 109),Z6254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2993 u126 126),(R (R Z7615 u44 44) u108 108),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z477,Z4368,Z477,Z477⟩,⟨Z1382,Z5315,Z1382,Z1382⟩,⟨(R u45 Z2337 45),(R Z6526 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4762 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5529,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6700 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z4857 u8 8) u72 72) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1947,Z6070,Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R (R Z7313 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4041 u8 8) u72 72) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),Z5147,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),Z6362,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,(R (R (R Z7715 u44 44) u92 92) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨Z1417,Z5354,Z1417,Z1417⟩,⟨(R u109 Z2409 109),(R Z6566 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3313 u126 126)⟩,⟨⟨(R u80 Z819 80),(R (R Z4781 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5662,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R (R Z4884 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7495,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z292,Z4164,Z292,Z292⟩,⟨(R u93 Z1286 93),Z5207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),(R Z6408 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3047,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z545 76),(R Z4564 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1476 29),Z5407,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2469,(R (R Z6602 u44 44) u108 108),Z2469,Z2469⟩,Z3339⟩,⟨⟨Z908,(R (R Z4799 u8 8) u72 72),Z908,Z908⟩,⟨Z1737,(R Z5752 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z6880 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3993 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨(R u103 Z2026 103),(R Z6192 u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2959,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u103 Z342 103),(R Z4248 u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,Z5247,Z1342,Z1342⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,(R (R Z7798 u44 44) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4687 u126 126),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1504 29),Z5457,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩,⟨⟨Z953,(R (R Z4817 u8 8) u72 72),Z953,Z953⟩,⟨(R u103 Z1809 103),Z5990,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z7030 u64 64),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R (R Z4842 u8 8) u72 72),Z988,Z988⟩,⟨(R u109 Z1906 109),(R Z6026 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z7169 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4024 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1158 24),Z5115,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2136,(R (R Z6268 u44 44) u108 108),Z2136,Z2136⟩,⟨(R Z2997 u126 126),(R Z7626 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4382 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1402,Z5321,Z1402,Z1402⟩,⟨(R u109 Z2357 109),Z6538,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4767 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1582 93),(R Z5542 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1004,Z1004⟩,⟨Z1961,Z6080,Z1961,Z1961⟩,⟨Z2831,(R (R (R Z7346 u44 44) u92 92) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z255,(R (R Z4045 u8 8) u72 72),Z255,Z255⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5158,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2188 u108 108),(R (R Z6376 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3032,(R (R Z7726 u64 64) u92 92),Z3032,Z3032⟩⟩,⟨⟨Z524,Z4487,Z524,Z524⟩,⟨Z1424,(R Z5363 u100 100),Z1424,Z1424⟩,⟨(R u109 Z2420 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4785 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5691 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4889 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u103 Z2009 103),(R (R Z6142 u44 44) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2921 113),(R Z7516 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4194,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),Z5211,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3051,(R (R Z7769 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z550,(R Z4588 u100 100),Z550,Z550⟩,⟨(R u93 Z1491 93),Z5420,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2476 80),Z6610,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3353⟩,⟨⟨Z923,(R (R (R Z4803 u8 8) u72 72) u100 100),Z923,Z923⟩,⟨Z1758,(R (R Z5788 u100 100) u126 126),Z1758,Z1758⟩,⟨(R u113 Z2617 113),(R Z6931 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4000 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R Z5071 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2030,(R (R Z6206 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2965,(R Z7563 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z347 u72 72),Z4263,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5262,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),(R Z6494 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7802 u44 44) u64 64) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4706,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5466 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3427⟩,⟨⟨Z959,(R (R Z4823 u8 8) u72 72),Z959,Z959⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨Z2705,Z7082,Z2705,Z2705⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R (R (R Z4847 u8 8) u72 72) u126 126),Z992,Z992⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R (R Z7250 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z194,(R (R Z4028 u8 8) u72 72),Z194,Z194⟩,⟨Z1187,Z5129,Z1187,Z1187⟩,⟨(R Z2158 u44 44),Z6280,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3006,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z496 76),Z4396,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1407 u92 92),Z5328,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2364 109),Z6546,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3261,(R Z7845 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z776,(R (R Z4771 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1592 93),(R Z5608 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R Z6795 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1965,Z6090,Z1965,Z1965⟩,⟨(R u56 Z2841 56),(R (R Z7370 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4132,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1212 24),(R Z5190 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3037,(R Z7740 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z530,(R Z4515 u100 100),Z530,Z530⟩,⟨(R Z1434 u12 12),(R Z5377 u100 100),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2424 109),Z6584,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5712 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3983 u8 8) u72 72),Z88,Z88⟩,⟨Z1065,(R (R Z4895 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u103 Z2013 103),Z6150,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2934 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,Z4202,Z314,Z314⟩,⟨Z1317,(R Z5220 u126 126),Z1317,Z1317⟩,⟨(R u45 Z2302 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,(R (R Z7779 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z556,(R Z4616 u126 126),Z556,Z556⟩,⟨(R u93 Z1495 93),Z5436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6618,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z929,(R (R Z4808 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1762 u100 100),Z5954,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R Z6970 u64 64),Z2652,Z2652⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4005 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5078 u100 100),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6218,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2972,(R (R Z7590 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5295,Z1362,Z1362⟩,⟨(R u109 Z2328 109),(R Z6504 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7817 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z671,(R (R Z4753 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1554 29),Z5493,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩,⟨⟨Z968,(R (R Z4827 u8 8) u72 72),Z968,Z968⟩,⟨Z1830,(R (R Z6003 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R Z4833 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1843 u44 44),Z6012,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2737 56),(R (R Z7145 u44 44) u108 108),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z139,(R (R (R Z4011 u8 8) u72 72) u100 100),Z139,Z139⟩,⟨(R Z1146 u94 94),Z5087,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2110 109),Z6242,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2987,(R Z7611 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z465,Z4344,Z465,Z465⟩,⟨Z1376,(R Z5312 u126 126),Z1376,Z1376⟩,⟨(R u45 Z2333 45),(R Z6516 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R Z5522 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R (R Z4853 u8 8) u72 72),Z997,Z997⟩,⟨Z1940,Z6062,Z1940,Z1940⟩,⟨(R u56 Z2789 56),(R Z7309 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4037 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z5141,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨Z3021,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z501 76),(R Z4432 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1412,Z5343,Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6556,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3309⟩,⟨⟨(R u80 Z813 80),(R (R Z4777 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1031,Z1031⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7490 u92 92),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z283,(R Z4152 u100 100),Z283,Z283⟩,⟨Z1254,(R Z5198 u100 100),Z1254,Z1254⟩,⟨Z2232,(R Z6398 u64 64),Z2232,Z2232⟩,⟨Z3044,(R (R Z7750 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z542 76),(R Z4548 u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),(R Z5401 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6596,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩,⟨⟨Z905,(R (R Z4796 u8 8) u72 72),Z905,Z905⟩,⟨Z1734,Z5740,Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3990 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),Z6170,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2950,(R (R Z7548 u44 44) u108 108),Z2950,Z2950⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4228,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1329,Z5240,Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7795 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4672,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1501 29),(R Z5452 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩,⟨⟨Z934,(R (R Z4814 u8 8) u72 72),Z934,Z934⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7017 u44 44) u108 108),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,(R (R Z4838 u8 8) u72 72),Z984,Z984⟩,⟨(R Z1894 u39 39),Z6020,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2749 56),(R (R Z7156 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4016 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1151 24),Z5095,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u126 126),(R (R Z7616 u44 44) u108 108),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z478,Z4371,Z478,Z478⟩,⟨Z1383,(R Z5317 u100 100),Z1383,Z1383⟩,⟨(R u45 Z2338 45),(R Z6528 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R (R Z7828 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4763 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5531,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R Z6712 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1001 24),(R (R Z4858 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1950,(R (R Z6074 u44 44) u108 108),Z1950,Z1950⟩,⟨Z2828,Z7314,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R Z5148 u100 100),Z1200,Z1200⟩,⟨(R Z2185 u108 108),Z6366,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,(R (R (R Z7716 u44 44) u92 92) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z505,(R Z4476 u100 100),Z505,Z505⟩,⟨Z1418,Z5360,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6570,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1659,(R Z5666 u100 100),Z1659,Z1659⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),(R (R Z4886 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1976,Z6134,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7500 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z293,Z4168,Z293,Z293⟩,⟨(R u93 Z1287 93),Z5208,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3048,(R Z7762 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z546 76),(R Z4566 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1483 29),(R Z5410 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2470 80),(R (R Z6604 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3341⟩,⟨⟨Z920,(R (R Z4800 u8 8) u72 72),Z920,Z920⟩,⟨Z1755,(R Z5773 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z6900 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3994 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1099 24),Z5062,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2027 103),Z6194,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2961,Z7553,Z2961,Z2961⟩⟩,⟨⟨(R u103 Z344 103),Z4250,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,(R Z5256 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,(R (R Z7799 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4688 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5461,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩,⟨⟨Z954,(R (R Z4819 u8 8) u72 72),Z954,Z954⟩,⟨(R Z1815 u100 100),Z5992,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),(R Z7033 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z4843 u8 8) u72 72),Z989,Z989⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,(R Z7172 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4025 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1161,(R Z5125 u126 126),Z1161,Z1161⟩,⟨Z2144,Z6270,Z2144,Z2144⟩,⟨(R Z2998 u126 126),(R Z7629 u64 64),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4383 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1403,Z5324,Z1403,Z1403⟩,⟨(R u109 Z2359 109),Z6540,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4768 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1583 93),Z5589,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),Z6766,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R (R Z4863 u8 8) u72 72) u100 100),Z1005,Z1005⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R u103 Z2832 103),(R (R Z7355 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z264,(R (R Z4046 u8 8) u72 72),Z264,Z264⟩,⟨(R u24 Z1206 24),(R Z5163 u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3033,(R (R Z7729 u64 64) u92 92),Z3033,Z3033⟩⟩,⟨⟨Z525,Z4488,Z525,Z525⟩,⟨Z1426,(R Z5373 u100 100),Z1426,Z1426⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4786 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z4891 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2010 103),(R (R Z6144 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2927 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,Z4196,Z298,Z298⟩,⟨Z1304,(R Z5212 u100 100),Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z6418,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R (R Z7776 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z551,Z4596,Z551,Z551⟩,⟨(R u93 Z1492 93),(R Z5421 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2477 80),Z6612,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3355⟩,⟨⟨Z924,(R (R Z4804 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1759 u100 100),Z5801,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2628,Z6951,Z2628,Z2628⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4001 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),Z5072,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2041,(R (R Z6207 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2968,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),Z4265,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1358 u94 94),Z5265,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6498 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7804,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4731 u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5474,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3428⟩,⟨⟨Z960,(R (R (R Z4824 u8 8) u72 72) u126 126),Z960,Z960⟩,⟨Z1824,Z6000,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R (R Z4848 u8 8) u72 72),Z993,Z993⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7265 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4029 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z5131,Z1190,Z1190⟩,⟨(R Z2159 u44 44),Z6284,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3009,(R (R Z7696 u64 64) u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z497 76),Z4399,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1408 u92 92),(R Z5330 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2381 u126 126),Z6548,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3263,(R Z7847 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4772 u8 8) u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5616 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z4869 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1966,(R Z6098 u64 64),Z1966,Z1966⟩,⟨(R u56 Z2843 56),(R (R Z7377 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4136,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5191,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2210 u44 44),Z6388,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3038,(R (R Z7741 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z531,Z4528,Z531,Z531⟩,⟨(R Z1437 u12 12),(R Z5379 u100 100),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4790 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5715 u100 100) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3984 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z6154,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2939 113),Z7533,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,Z4204,Z317,Z317⟩,⟨Z1321,Z5221,Z1321,Z1321⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R (R Z7780 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z557,Z4652,Z557,Z557⟩,⟨(R u93 Z1496 93),(R Z5441 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6624,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3373⟩,⟨⟨Z930,(R (R Z4810 u8 8) u72 72),Z930,Z930⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨Z2663,(R (R Z6994 u44 44) u108 108),Z2663,Z2663⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4006 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5079,Z1140,Z1140⟩,⟨(R u103 Z2058 103),Z6222,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2975,(R Z7596 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1365,(R Z5296 u126 126),Z1365,Z1365⟩,⟨Z2329,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7818 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4754 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5506 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3454⟩,⟨⟨Z969,(R (R (R Z4828 u8 8) u72 72) u100 100),Z969,Z969⟩,⟨Z1831,(R (R Z6004 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R (R Z4835 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1844 u44 44),Z6014,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2745 56),(R Z7151 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z141,(R (R (R Z4012 u8 8) u72 72) u100 100),Z141,Z141⟩,⟨(R (R Z1147 u88 88) u94 94),Z5090,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z2115 109),Z6244,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2988,(R (R Z7612 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z466,Z4360,Z466,Z466⟩,⟨Z1380,Z5313,Z1380,Z1380⟩,⟨(R u45 Z2335 45),(R Z6520 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R (R Z7824 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4759 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1566 29),Z5523,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6688 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R Z4854 u8 8) u72 72),Z998,Z998⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨(R u56 Z2791 56),Z7310,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4039 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z5145,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R Z6358 u92 92),Z2182,Z2182⟩,⟨Z3023,(R (R (R Z7713 u44 44) u92 92) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z502,(R Z4463 u126 126),Z502,Z502⟩,⟨Z1414,(R Z5350 u126 126),Z1414,Z1414⟩,⟨(R u45 Z2395 45),Z6558,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4778 u8 8) u72 72),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5660,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4875 u8 8) u72 72),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1973,(R Z6126 u92 92),Z1973,Z1973⟩,⟨(R u56 Z2852 56),Z7492,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z290,Z4155,Z290,Z290⟩,⟨(R u29 Z1255 29),Z5202,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R Z6400 u64 64),Z2235,Z2235⟩,⟨Z3045,(R (R Z7751 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z543 76),(R Z4553 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1472 29),Z5405,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6598 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3335⟩,⟨⟨Z906,(R (R (R Z4797 u8 8) u72 72) u126 126),Z906,Z906⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3991 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z5057,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2024 103),Z6178,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2953,(R (R Z7549 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4231,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1332,Z5244,Z1332,Z1332⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,(R Z7796 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4675,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),Z5453,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1791 u39 39),(R Z5986 u92 92),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u100 100),(R (R Z7018 u44 44) u108 108),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R (R (R Z4839 u8 8) u72 72) u100 100),Z985,Z985⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6022,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2750 56),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4021 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1154 24),(R Z5100 u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2128 109),Z6262,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u126 126),(R (R (R Z7617 u44 44) u64 64) u108 108),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4375,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1400,Z5318,Z1400,Z1400⟩,⟨(R u45 Z2339 45),Z6534,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4765 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5533,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6730 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z4859 u8 8) u72 72) u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1951,(R (R Z6076 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u103 Z2829 103),Z7318,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z244,(R (R (R Z4043 u8 8) u72 72) u126 126),Z244,Z244⟩,⟨(R u24 Z1202 24),(R (R Z5155 u100 100) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2186 u108 108),Z6368,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z510,Z4479,Z510,Z510⟩,⟨Z1420,(R Z5361 u126 126),Z1420,Z1420⟩,⟨(R u109 Z2411 109),Z6572,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4783 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5669 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3894 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z4887 u8 8) u72 72) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2004 103),Z6136,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7513 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4184 u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z5209,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),Z6412,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,(R Z7765 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z547 76),(R Z4568 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1489 93),Z5416,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),Z6606,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3351⟩,⟨⟨Z921,(R (R Z4801 u8 8) u72 72),Z921,Z921⟩,⟨Z1756,(R Z5776 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z6916 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3996 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,Z5064,Z1101,Z1101⟩,⟨(R u103 Z2028 103),Z6198,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2962,(R Z7556 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u103 Z345 103),Z4254,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5258 u100 100),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),(R Z6446 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7800 u44 44) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4692,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨Z957,(R (R Z4820 u8 8) u72 72),Z957,Z957⟩,⟨Z1819,Z5994,Z1819,Z1819⟩,⟨(R u49 Z2687 49),(R Z7035 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z990 24),(R (R Z4844 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6030,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7208 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4026 u8 8) u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1167,Z5126,Z1167,Z1167⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨Z2999,(R Z7631 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z489 76),(R Z4384 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1404,(R Z5325 u126 126),Z1404,Z1404⟩,⟨(R u109 Z2360 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,Z7833,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4769 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),(R Z5596 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6770,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z4865 u8 8) u72 72) u100 100),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨(R u103 Z2833 103),(R (R Z7363 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z265,(R (R Z4047 u8 8) u72 72),Z265,Z265⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5164,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2205,Z6382,Z2205,Z2205⟩,⟨Z3034,(R (R Z7731 u64 64) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z528,(R Z4507 u126 126),Z528,Z528⟩,⟨Z1428,(R Z5375 u100 100),Z1428,Z1428⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6580,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4787 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5707 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6847 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3979 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4892 u8 8) u72 72) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2011 103),Z6146,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2928 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4198,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨(R u45 Z2298 45),Z6420,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R (R Z7777 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z554,Z4600,Z554,Z554⟩,⟨(R u93 Z1493 93),(R Z5433 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),Z6614,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3357⟩,⟨⟨Z926,(R (R Z4806 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1760 u100 100),(R Z5850 u126 126),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2645 56),(R (R Z6952 u44 44) u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4002 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),Z5073,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u56 Z2042 56),(R (R Z6208 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2969,(R Z7582 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z440 65),Z4267,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5266 u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),(R Z6500 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7807 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4751 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5479 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3430⟩,⟨⟨Z962,(R (R Z4825 u8 8) u72 72),Z962,Z962⟩,⟨Z1825,(R (R Z6001 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z7094 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z994 24),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨(R Z2785 u126 126),(R (R Z7272 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4030 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,(R Z5136 u126 126),Z1192,Z1192⟩,⟨Z2170,Z6286,Z2170,Z2170⟩,⟨Z3011,(R (R (R Z7698 u44 44) u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z498 76),(R Z4415 u126 126),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1409 u92 92),(R Z5338 u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2383 45),Z6550,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3296,(R Z7850 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4773 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),(R Z5623 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R Z4870 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1967,(R Z6100 u64 64),Z1967,Z1967⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7381 u44 44) u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z273 u8 8),Z4140,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5192 u126 126),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2212 u44 44),Z6390,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3041,Z7743,Z3041,Z3041⟩⟩,⟨⟨(R Z536 u12 12),Z4531,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1438 u12 12),(R (R Z5380 u100 100) u126 126),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6588,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4792 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5716 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3986 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),Z6156,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2942,(R (R Z7539 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),Z4206,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z558,Z4656,Z558,Z558⟩,⟨(R u93 Z1497 93),Z5443,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3375⟩,⟨⟨Z931,(R (R (R Z4811 u8 8) u72 72) u126 126),Z931,Z931⟩,⟨Z1773,Z5974,Z1773,Z1773⟩,⟨Z2669,(R Z7008 u64 64),Z2669,Z2669⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4007 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5081,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6224,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z2976,(R (R Z7598 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4332 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,(R Z5301 u126 126),Z1368,Z1368⟩,⟨(R u45 Z2330 45),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7819 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4755 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),Z5507,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z6673,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨Z970,(R (R Z4829 u8 8) u72 72),Z970,Z970⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨Z2731,(R (R Z7130 u44 44) u108 108),Z2731,Z2731⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z981,(R (R (R Z4836 u8 8) u72 72) u126 126),Z981,Z981⟩,⟨(R u45 Z1879 45),Z6016,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2746 56),(R (R Z7152 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4013 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1148,(R Z5092 u100 100),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z6252 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,(R (R Z7613 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z476,(R Z4364 u126 126),Z476,Z476⟩,⟨Z1381,Z5314,Z1381,Z1381⟩,⟨(R u45 Z2336 45),(R Z6524 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),(R (R Z7825 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4761 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1567 29),Z5526,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z4856 u8 8) u72 72),Z999,Z999⟩,⟨Z1945,Z6068,Z1945,Z1945⟩,⟨(R u56 Z2796 56),Z7311,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4040 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z5146 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u108 108),(R Z6360 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,(R (R (R Z7714 u44 44) u92 92) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z503,(R Z4464 u126 126),Z503,Z503⟩,⟨Z1415,(R Z5353 u100 100),Z1415,Z1415⟩,⟨(R u45 Z2398 45),Z6562,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4779 u8 8) u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5661 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4883 u8 8) u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1974,(R Z6128 u92 92),Z1974,Z1974⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7494 u44 44) u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z291,Z4156,Z291,Z291⟩,⟨(R u93 Z1281 93),(R Z5206 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),(R Z6406 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3046,(R (R Z7752 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z544 76),(R Z4556 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1475 29),(R Z5406 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6600 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3337⟩,⟨⟨Z907,(R (R Z4798 u8 8) u72 72),Z907,Z907⟩,⟨Z1736,(R Z5750 u126 126),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6877 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3992 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5058,Z1091,Z1091⟩,⟨(R u103 Z2025 103),Z6180,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2958,(R (R Z7550 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u103 Z341 103),(R Z4247 u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R Z5245 u126 126),Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6438,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R (R Z7797 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4676,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1503 29),(R Z5454 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩,⟨⟨Z941,(R (R (R Z4816 u8 8) u72 72) u100 100),Z941,Z941⟩,⟨(R u103 Z1808 103),(R Z5988 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2679 u100 100) u120 120),(R (R (R Z7021 u44 44) u64 64) u108 108),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R (R Z4840 u8 8) u72 72),Z986,Z986⟩,⟨(R u109 Z1905 109),Z6024,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z7166 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4023 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1155 24),Z5101,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2133,(R (R Z6266 u44 44) u108 108),Z2133,Z2133⟩,⟨Z2996,(R Z7622 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R Z483 u12 12),(R Z4381 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,Z5320,Z1401,Z1401⟩,⟨(R u109 Z2356 109),Z6536,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R (R Z7830 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4766 u8 8) u72 72) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5540 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6747 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1003,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1003,Z1003⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨(R u103 Z2830 103),Z7323,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z247,(R (R (R Z4044 u8 8) u72 72) u126 126),Z247,Z247⟩,⟨(R u24 Z1203 24),(R Z5156 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2187,(R (R Z6374 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3031,(R (R Z7722 u64 64) u92 92),Z3031,Z3031⟩⟩,⟨⟨Z512,Z4480,Z512,Z512⟩,⟨Z1422,Z5362,Z1422,Z1422⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6574 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4784 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5671 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6833 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4888 u8 8) u72 72),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2008 103),Z6138,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4193,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z5210,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3050,(R Z7767 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4584 u100 100) u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1490 93),(R Z5417 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,Z6608,Z2475,Z2475⟩,Z3352⟩,⟨⟨Z922,(R (R Z4802 u8 8) u72 72),Z922,Z922⟩,⟨Z1757,(R Z5787 u100 100),Z1757,Z1757⟩,⟨(R u113 Z2616 113),Z6918,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3998 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5066,Z1105,Z1105⟩,⟨(R u103 Z2029 103),Z6202,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2964,(R Z7560 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u103 Z346 103),Z4256,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5261,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2322 109),(R Z6448 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7801 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4704 u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5464 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3424⟩,⟨⟨Z958,(R (R Z4821 u8 8) u72 72),Z958,Z958⟩,⟨Z1821,Z5996,Z1821,Z1821⟩,⟨(R u49 Z2693 49),(R Z7067 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z4846 u8 8) u72 72),Z991,Z991⟩,⟨(R u109 Z1917 109),Z6034,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7220 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4027 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1186,Z5127,Z1186,Z1186⟩,⟨(R Z2157 u44 44),Z6278,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3005,(R Z7689 u92 92),Z3005,Z3005⟩⟩,⟨⟨Z492,Z4388,Z492,Z492⟩,⟨Z1406,Z5326,Z1406,Z1406⟩,⟨(R u109 Z2362 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3260,(R Z7841 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4770 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R Z5598 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1007 24),(R (R (R (R Z4866 u8 8) u72 72) u100 100) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1964,Z6086,Z1964,Z1964⟩,⟨(R Z2835 u120 120),(R Z7369 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z267,(R (R Z4048 u8 8) u72 72),Z267,Z267⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5176 u126 126),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2206,Z6384,Z2206,Z2206⟩,⟨Z3035,(R (R Z7734 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z529,(R Z4508 u126 126),Z529,Z529⟩,⟨Z1431,(R Z5376 u100 100),Z1431,Z1431⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6582,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4788 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5710 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3596⟩⟩,⟨⟨⟨Z87,(R (R Z3982 u8 8) u72 72),Z87,Z87⟩,⟨(R u29 Z1057 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2012 103),Z6148,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2933 113),(R Z7530 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4199,Z300,Z300⟩,⟨Z1311,Z5219,Z1311,Z1311⟩,⟨(R u45 Z2299 45),(R (R Z6422 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3056,(R (R Z7778 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z555,(R Z4615 u126 126),Z555,Z555⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),Z6616,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3359⟩,⟨⟨Z927,(R (R Z4807 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1761 u100 100),(R Z5852 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2646 56),(R Z6958 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4004 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z6210,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2970,(R (R Z7587 u64 64) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),(R Z4276 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z6502 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7816 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4752 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5492 u126 126),Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩,⟨⟨Z967,(R (R Z4826 u8 8) u72 72),Z967,Z967⟩,⟨Z1828,(R (R Z6002 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z7106 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z995 24),(R (R Z4850 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1936,Z6050,Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4031 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,Z5137,Z1193,Z1193⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨Z3016,(R (R Z7704 u64 64) u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z499 76),Z4423,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1410 u92 92),Z5340,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3297,(R Z7851 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5653 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z6805 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R (R Z4871 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R u56 Z2846 56),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z281,Z4148,Z281,Z281⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5193,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨Z3042,(R (R Z7748 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z539 76),Z4535,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1439 u12 12),(R Z5381 u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6590,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3327⟩,⟨⟨Z883,(R (R Z4793 u8 8) u72 72),Z883,Z883⟩,⟨Z1723,(R Z5723 u126 126),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3988 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4901 u8 8) u72 72) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2020 103),(R Z6166 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2946,(R (R Z7546 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4207,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R Z7790 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z564,(R Z4667 u126 126),Z564,Z564⟩,⟨(R u93 Z1498 93),Z5447,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3378⟩,⟨⟨Z932,(R (R Z4812 u8 8) u72 72),Z932,Z932⟩,⟨Z1774,Z5976,Z1774,Z1774⟩,⟨(R (R Z2675 u100 100) u120 120),(R (R Z7009 u44 44) u108 108),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4009 u8 8) u72 72) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5082,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨Z2982,(R Z7604 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨(R u45 Z2331 45),(R Z6510 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7820 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4756 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5508 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6674,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩,⟨⟨Z971,(R (R Z4831 u8 8) u72 72),Z971,Z971⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨Z2734,(R Z7136 u64 64),Z2734,Z2734⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32723 ok32723)
