import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7674476113383164837896) (lf 57349)) (node (lf 97318390292621) (lf 1116991671687995444) (lf 9076626829067826954262) (lf 97318390292621)) (node (lf 127008023060679) (lf 9298239963929923944478) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1117015860944044108) (lf 7986798663) (lf 7986798663))) (node (node (lf 598025) (lf 3260743) (lf 9076689871766028861448) (lf 598025)) (node (lf 105564995961004) (lf 131948912164931) (lf 8560181070686570725444) (lf 105564995961004)) (node (lf 52232104501263) (lf 16643981388) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063399415980) (lf 1130500272888872972) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161436819) (lf 1335324) (lf 8560081960708442816524) (lf 14161436819)) (node (lf 101717107859607) (lf 864785690750451740) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9150666019036560490540) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1062934734143586324) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 13423108168) (lf 8781541969884674048014) (lf 12819095703)) (node (lf 4094009373) (lf 105563719991326) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 100060793241654) (lf 6376054863) (lf 6376054863)) (node (lf 8121147497) (lf 1130537658700693552) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597587) (lf 3408159) (lf 9076437670186895654920) (lf 1597587)) (node (lf 8707709974640019669132) (lf 105558217089088) (lf 6789194542823244169252) (lf 8707709974640019669132)) (node (lf 4899528713) (lf 109962840309806) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205487820872) (lf 9298239993616737894484) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740957888523) (lf 3359067) (lf 7674485122781442850828) (lf 24740957888523)) (node (lf 29140480991253) (lf 1135023665269669972) (lf 9076861061328427384936) (lf 29140480991253)) (node (lf 7583965263) (lf 138552827412566) (lf 7583965263) (lf 7583965263)) (node (lf 131957436268718) (lf 1098963530625744908) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 2080563219) (lf 5235040284) (lf 8781541968785162420236) (lf 2080563219)) (node (lf 1515577) (lf 1116988373152940060) (lf 1515577) (lf 1515577)) (node (lf 6510272585) (lf 8855337970971087274030) (lf 6510272585) (lf 6510272585)) (node (lf 136905641320661) (lf 1130533258909286422) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368227) (lf 16644333688) (lf 7231862348601457147924) (lf 1368227)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 8855337980866691924032) (lf 876645) (lf 876645)) (node (lf 136905708437736) (lf 1130512371275055172) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 8781325793804024987656) (lf 13221568645)) (node (lf 97318524510351) (lf 109964249628744) (lf 8560226089090658467876) (lf 97318524510351)) (node (lf 128107132035269) (lf 131953475846196) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465800) (lf 1130494775062216712) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301985295) (lf 3195245) (lf 9076464693983683182604) (lf 5301985295)) (node (lf 134702322573461) (lf 1135039060579942512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 9297969755648862617644) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 1130511268139532302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 774706001822973982) (lf 6124994650483552600078) (lf 963870385950048390)) (node (lf 136352328261812) (lf 1080969471201902620) (lf 136352328261812) (lf 136352328261812)) (node (lf 12765570287955020955674) (lf 7379562419573154644020) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9150688575524852891828) (lf 1130533259848810532) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368103) (lf 954857684640227372) (lf 9002839851673342902292) (lf 1368103)) (node (lf 12953559217) (lf 9150395795362336374814) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 9150548936441364922432) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 1130534361642156102) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 7674674271766769500168) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 116553870311491) (lf 9076689893756261417008) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1130534357481406472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3288440841) (lf 3449251) (lf 7305649320498383061004) (lf 3288440841)) (node (lf 31339772796967) (lf 11543085084) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9298059827641410191404) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 1130493676355878932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253979) (lf 963857187447791646) (lf 9076536752677232869390) (lf 253979)) (node (lf 2056383) (lf 117653516173340) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1116991671688085556) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 1130538757541249062) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11611234443) (lf 1116988376039227438) (lf 7305649325995941199894) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 8855337962174994251806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9150666034429723279432) (lf 15638241477) (lf 15638241477)) (node (lf 925761) (lf 1130534364192292972) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9076428662987640897544) (lf 1138821)) (node (lf 130303739125901) (lf 900819991971561526) (lf 8560226081394077073430) (lf 130303739125901)) (node (lf 963880284776317062) (lf 100067101294636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 963886874261880910) (lf 16577798375) (lf 16577798375))) (node (node (lf 13422895238) (lf 3391821) (lf 8781695088973470040072) (lf 13422895238)) (node (lf 1466419) (lf 138549404860494) (lf 8707800059272789360708) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 15033172046) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 1130511268005314572) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704491029) (lf 95668450738204) (lf 7674674273965792755724) (lf 5704491029)) (node (lf 135801968418983) (lf 1008900880973791260) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 810743595539005486) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867123) (lf 1130538756333289492) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8191210140077751713934) (lf 1597516) (lf 9076734911060837531662) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1135007169977614390) (lf 6375989279) (lf 6375989279)) (node (lf 991349) (lf 1130511270958104632) (lf 991349) (lf 991349)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 7231790284410349322248) (lf 1409359877)) (node (lf 26941189349391) (lf 954868679756505152) (lf 8560081973902582349860) (lf 26941189349391)) (node (lf 7047028805) (lf 117659421818926) (lf 7047028805) (lf 7047028805)) (node (lf 13282196226605860044872) (lf 9298276037806919712880) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5167751181) (lf 3539291) (lf 5534689831825006821388) (lf 5167751181)) (node (lf 33538661720085) (lf 1080981565829988387) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223437) (lf 136355548954736) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 698139315632504846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 117653516083228) (lf 9002947933666353479692) (lf 5838921751)) (node (lf 4362543159) (lf 98961147199516) (lf 4362543159) (lf 4362543159)) (node (lf 6510256201) (lf 963865983540887598) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028069) (lf 747687708499165220) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348927599370608674) (lf 783720904101576748) (lf 8707601874500905631764) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 783713201681711134) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1116998268757835840) (lf 1892581) (lf 1892581)) (node (lf 136905708339384) (lf 1130531062973005892) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 7305649318299359805448) (lf 11074183301)) (node (lf 131403519221927) (lf 954873077803057219) (lf 9076734923155465437220) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 12214452278) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1130504670667014152) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3285391) (lf 6789077436038792790028) (lf 783713206178758790)) (node (lf 101716973625493) (lf 10603446300) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 7379562415175108132908) (lf 16309199059) (lf 16309199059)) (node (lf 7584161873) (lf 1130517865209397262) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825393685) (lf 810734798842003486) (lf 7674521152677973508110) (lf 3825393685)) (node (lf 516147) (lf 109956397858844) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 9150449850652492824628) (lf 2056413) (lf 2056413)) (node (lf 8121147507) (lf 1130504672680280102) (lf 8121147507) (lf 8121147507))) (node (node (lf 88859811120685952352403462) (lf 1116999921515298860) (lf 7674737328758622568468) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7896026205547059920926) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 963880277192048712) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 1062963871671484496) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 7305793433487435923464) (lf 10134560903)) (node (lf 3288719405) (lf 131952334995532) (lf 7305793459875714990136) (lf 3288719405)) (node (lf 59928551661581) (lf 13422411848) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 1130538755527983112) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225005487863463944) (lf 3441021) (lf 8781388846397831544844) (lf 1225005487863463944)) (node (lf 65424633159703) (lf 12885426204) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1008900880974053420) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 1130500273425743892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478020865789331144716) (lf 1116982328389730334) (lf 6789194530728616263694) (lf 10478020865789331144716)) (node (lf 1400987) (lf 963886874261880860) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 9298113875234985246772) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142774) (lf 1130511270421233712) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15771984011) (lf 819754099167117364) (lf 6494001593950499291158) (lf 15771984011)) (node (lf 125907571875973) (lf 1080950779504328734) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 123151745400908) (lf 15906676901) (lf 15906676901)) (node (lf 8389599297) (lf 1130538762238869612) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 6124958618387998687240) (lf 1138823)) (node (lf 103915728511117) (lf 954863182198366262) (lf 9076843001849941131286) (lf 103915728511117)) (node (lf 1646665) (lf 11543363628) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1080981565829988430) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3408207) (lf 9003083039456151584776) (lf 11476770955)) (node (lf 12282405043) (lf 963886881576763476) (lf 8560226107782356140102) (lf 12282405043)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 1130517865075179532) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283269) (lf 105564055535644) (lf 9076626823570268815372) (lf 117110136283269)) (node (lf 135802505322647) (lf 810743593928343580) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917328870719638) (lf 819750794927980590) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867061) (lf 828747553654112278) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15033958558) (lf 14228676692) (lf 6493929535256949604372) (lf 15033958558)) (node (lf 16980091053) (lf 136350046027806) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9298113876334496874550) (lf 14967038111) (lf 14967038111)) (node (lf 991337) (lf 1130531062167699512) (lf 991337) (lf 991337)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 9002677715489687502856) (lf 2483134469)) (node (lf 25841409253391) (lf 1080969474624847936) (lf 9076590807967389319204) (lf 25841409253391)) (node (lf 5436416009) (lf 138550143057966) (lf 5436416009) (lf 5436416009)) (node (lf 136904835915977) (lf 698136016694919176) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 94567463469188) (lf 3195235) (lf 6789068428839538032652) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 1135024762163740739) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096337) (lf 783720898263105580) (lf 7584096337) (lf 7584096337)) (node (lf 7584211049) (lf 1130493675953225742) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 131954482479132) (lf 9076861010750892507148) (lf 118209782145171)) (node (lf 8120705081) (lf 100060658843676) (lf 8120705081) (lf 8120705081)) (node (lf 794697) (lf 963865983540903982) (lf 794697) (lf 794697)) (node (lf 136905641205941) (lf 1130511269615927332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413499013) (lf 864785690951942188) (lf 7231916391796985692180) (lf 99517413499013)) (node (lf 12819226783) (lf 8855220868584682405918) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1080969471202017344) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3424565) (lf 7674593206973476683784) (lf 1105927)) (node (lf 131403384971431) (lf 1080973869248479299) (lf 7674674293757002055728) (lf 131403384971431)) (node (lf 1044949476249747592) (lf 136351656640566) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 1130512367248523272) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 3195253) (lf 8559964867118130970636) (lf 95668115988614)) (node (lf 134702322458773) (lf 864777994168942620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 7896071249239915102252) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1130533258372415502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 466967) (lf 900809546275553310) (lf 6493992582353198022670) (lf 466967)) (node (lf 1564861) (lf 5235114012) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8265042163909842763828) (lf 2056415) (lf 2056415)) (node (lf 7986896951) (lf 936839992360697894) (lf 7986896951) (lf 7986896951))) (node (node (lf 819750800901554310) (lf 810743601377476654) (lf 8707800032884510294036) (lf 819750800901554310)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1117002666804363336) (lf 7852630117) (lf 7852630117)) (node (lf 1024121) (lf 1130537660848177232) (lf 1024121) (lf 1024121)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8781532959386884407304) (lf 11208351879)) (node (lf 4362477613) (lf 136347495530563) (lf 7674737348549831868472) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 131954818023496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 698139315498287116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023082331209736) (lf 3383707) (lf 7231871351402665394188) (lf 1225023082331209736)) (node (lf 93696104703966975552176150) (lf 14227767324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 1080958476085739564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1990771) (lf 882790749048438804) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 11544059948) (lf 9076590795872761413646) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 1117010363385823260) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9150449851752004452406) (lf 8389369885) (lf 8389369885)) (node (lf 1112522164304265398) (lf 1130517867491098672) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 24741897609229) (lf 98966985883700) (lf 6789194535126662774806) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 963857187447881758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 963886874261880908) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 7584096321) (lf 5239505895649074839560) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 7305550239107557474312) (lf 1204363)) (node (lf 6936768500368374268044) (lf 1116992774085738550) (lf 7305658340891777351716) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 131952938975276) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1135039055815114830) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 6493893502061884063756) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1080980471888609364) (lf 9003056057440805912656) (lf 16308953267)) (node (lf 5436465229) (lf 138552693194836) (lf 5436465229) (lf 5436465229)) (node (lf 132507192058031) (lf 1062934733606715404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 109964249595932) (lf 8707745985290935238668) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 95662746484764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 8855301942174068244526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582258228) (lf 1130512368188047382) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 319523) (lf 15033983072) (lf 8707538824106122330132) (lf 319523)) (node (lf 532543) (lf 7379472335485979164702) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 900825483691229248) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554793) (lf 1130534360702631992) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 7231799291609604079624) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 1116999922857476160) (lf 8560118002699601379364) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 12080218164) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 698140414741495816) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3228009) (lf 8559955859918876213260) (lf 1171471)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 16107839688) (lf 7084360466799689891884) (lf 16107839688) (lf 16107839688)) (node (lf 7584210993) (lf 1130500273023090702) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145159) (lf 138549404860444) (lf 6789068429939049660430) (lf 118209782145159)) (node (lf 136902151184565) (lf 105558217064476) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 7896161322331974303790) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 1130517866685792292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026919682631049378) (lf 107213927055404) (lf 7231952420594004721684) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 7379508364282998194206) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8855392024062220468288) (lf 1892515) (lf 1892515)) (node (lf 68727329366077) (lf 1130531063107223622) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7674638242969750470664) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 1135017070347386952) (lf 7674728336952530599984) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 12885540928) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 1130531058946473992) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435940877) (lf 3252619) (lf 6125057699778824273932) (lf 5435940877)) (node (lf 9002839869819446395028) (lf 1008893184392282140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 900814488574951468) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074417) (lf 1130538755930636302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 466953) (lf 86866519416862) (lf 7674584203072756809742) (lf 466953)) (node (lf 2056381) (lf 131948912148508) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 963869282075770932) (lf 1728667) (lf 1728667)) (node (lf 136905775538391) (lf 1130533259983028262) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322024707295297670) (lf 107214061273134) (lf 9076861015148939018260) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 900806792127774750) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8855401035659521736776) (lf 7852564517) (lf 7852564517)) (node (lf 991345) (lf 1130534363923857512) (lf 991345) (lf 991345)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8560181037701221892104) (lf 13356032135)) (node (lf 106114751783085) (lf 138551552344140) (lf 9002947957855609290808) (lf 106114751783085)) (node (lf 61028331806735) (lf 14227767372) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1130493675819008012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3211649) (lf 6789194529629104635916) (lf 12013707411)) (node (lf 135802102669491) (lf 16643981340) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151175) (lf 9150539918246993887276) (lf 5839151175) (lf 5839151175)) (node (lf 16577896691) (lf 936833944576983060) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 12215148598) (lf 8781478919489890746382) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 94568603549726) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 8265042165009354391606) (lf 1826911) (lf 1826911)) (node (lf 8121147509) (lf 1130533260654116912) (lf 8121147509) (lf 8121147509))) (node (node (lf 59926403915789) (lf 963869287243235380) (lf 8781442895090918227990) (lf 59926403915789)) (node (lf 98531217821735768226848834) (lf 7896161313535881281566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1135023662652096588) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 8559919828922833928200) (lf 286725)) (node (lf 130304007577771) (lf 1135006073083625524) (lf 8560172038198548529174) (lf 130304007577771)) (node (lf 118210990497927) (lf 9298275992726942973982) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1117024657037197388) (lf 7986798631) (lf 7986798631))) (node (node (lf 9195012228) (lf 3293511) (lf 8560226073697495678984) (lf 9195012228)) (node (lf 131953275027628) (lf 131954482479182) (lf 8781541999571487998020) (lf 131953275027628)) (node (lf 61028197523471) (lf 16912449612) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 828747552983023628) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 94568939094044) (lf 8707655913298387664908) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 900814488306286620) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 9298239971626505338924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 1130533258775068692) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579351) (lf 13423370312) (lf 9076689875064563744782) (lf 14966579351)) (node (lf 8389107757) (lf 109961766567966) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 954863182198439990) (lf 778327) (lf 778327)) (node (lf 66528440295481) (lf 1107982275759226928) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 5534689829625983565832) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 105558351306816) (lf 7231916400593078714404) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 11677564974) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 9150666042126304673878) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1946263557) (lf 3391835) (lf 8559928838321111941132) (lf 1946263557)) (node (lf 64324987412517) (lf 1135023662652096579) (lf 9076897090125446414440) (lf 64324987412517)) (node (lf 62127843418185) (lf 131956428636256) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235950) (lf 1130537656284774412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5838659603) (lf 116559171977244) (lf 9076689873965052117004) (lf 5838659603)) (node (lf 35737953558581) (lf 1135002771930857500) (lf 35737953558581) (lf 35737953558581)) (node (lf 794711) (lf 9298059828740921819182) (lf 794711) (lf 794711)) (node (lf 136905641320629) (lf 1071941933532561430) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1400995) (lf 16644595832) (lf 7305649324896429572116) (lf 1400995)) (node (lf 516143) (lf 9150359766565317345310) (lf 516143) (lf 516143)) (node (lf 942181) (lf 105558351380544) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 936856485035114564) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 9076473698983914684424) (lf 10000375941)) (node (lf 131403519221931) (lf 109962102161480) (lf 8707800041680603316260) (lf 131403519221931)) (node (lf 114912455598217) (lf 105565330604086) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621449416) (lf 792718755695558664) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 43433863667727) (lf 3244397) (lf 6051207673089068548108) (lf 43433863667727)) (node (lf 103916265447589) (lf 1135043456478969976) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 7379517379178834346028) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 891797947900542990) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851398) (lf 878296495940796446) (lf 6493929531958414721038) (lf 963870386419851398)) (node (lf 516157) (lf 1116998268757737500) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 864790089602433076) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 1071946881670430756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144912193109418018) (lf 1008900885470511148) (lf 7305793440084505690132) (lf 10847144912193109418018)) (node (lf 12953526449) (lf 7379517371482252951582) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 9150666030031676768320) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 1130537660177088582) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 8560117987306438590472) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 117653516156995) (lf 8560226095687728234544) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 1098963530357309448) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5435924489) (lf 3187075) (lf 7674584201973245181964) (lf 5435924489)) (node (lf 31339772698647) (lf 11677319196) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 94563235102764) (lf 134704470319253) (lf 134704470319253)) (node (lf 132506789224625) (lf 747682760227078164) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302683) (lf 1008895937332641822) (lf 6494001589552452780046) (lf 1302683)) (node (lf 1466539) (lf 131948912164892) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1135006070466002996) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 828759098861748272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15772000427) (lf 1135002774548742190) (lf 7674584207470803320854) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 9298059819944828796958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9298239987019668127816) (lf 15638241445) (lf 15638241445)) (node (lf 794689) (lf 1099008061853302892) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 5460875831733246869512) (lf 1204357)) (node (lf 103915728511141) (lf 100066497495094) (lf 8781587010278994346006) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 105564659515436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1080980466318344270) (lf 15638257863) (lf 15638257863))) (node (node (lf 13422895236) (lf 3457357) (lf 9076842994153359736840) (lf 13422895236)) (node (lf 3691421747) (lf 138546787237955) (lf 9076734940747651481668) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 16107044942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 891797947766325260) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 98960543219740) (lf 8560117989505461846028) (lf 5704687637)) (node (lf 135801968418967) (lf 1080958476085461020) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 7084369475098456277038) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415253) (lf 738675561106538518) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075615) (lf 1335374) (lf 9076861011850404134926) (lf 15101075615)) (node (lf 16980123837) (lf 117658348077086) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 963870381587415094) (lf 778271) (lf 778271)) (node (lf 8121131113) (lf 1130512370469748792) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 7674512142180183867400) (lf 2483101701)) (node (lf 26941189316623) (lf 963875884313002048) (lf 8707655926492527198244) (lf 26941189316623)) (node (lf 4899512329) (lf 123156980039726) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860028488) (lf 138002668584987) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42334217805837) (lf 3318163) (lf 6051198665889813790732) (lf 42334217805837)) (node (lf 64324987297813) (lf 1117010366271782998) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 138554572243056) (lf 7583965261) (lf 7583965261)) (node (lf 7584211053) (lf 698140415144149006) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 123156241842204) (lf 9076734909961325903884) (lf 47832447049751)) (node (lf 8120639543) (lf 98961281417244) (lf 8120639543) (lf 8120639543)) (node (lf 794709) (lf 1116988373153185838) (lf 794709) (lf 794709)) (node (lf 139104933028053) (lf 792723704772952100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773348923200854310916) (lf 878297596391964716) (lf 9002749779680795328532) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 783713201815928862) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1135012667535753280) (lf 1925349) (lf 1925349)) (node (lf 136905574121656) (lf 1062957274601717828) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 7674584199774221926408) (lf 13221666949)) (node (lf 131404458762415) (lf 954873085252239432) (lf 8781695104366632828964) (lf 131404458762415)) (node (lf 936859236700815496) (lf 117659958689846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 882790748243132424) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3309935) (lf 7231799293808627335180) (lf 86871016292486)) (node (lf 134702591025317) (lf 774706000279355420) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 864785691555921964) (lf 16309215443) (lf 16309215443)) (node (lf 7584161841) (lf 1044920335231418382) (lf 7584161841) (lf 7584161841))) (node (node (lf 188437) (lf 819744752982736926) (lf 8781325797102559870990) (lf 188437)) (node (lf 516139) (lf 954873077803057180) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 900818886621462580) (lf 1810587) (lf 1810587)) (node (lf 8121147479) (lf 1130511269750145062) (lf 8121147479) (lf 8121147479))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 8560181044298291658772) (lf 100617059360903)) (node (lf 614467) (lf 8855256897381701435422) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1135017065582264392) (lf 7852597349) (lf 7852597349)) (node (lf 7986864223) (lf 1130533262801600592) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 7674728314962298044424) (lf 11208302727)) (node (lf 62125695688749) (lf 131948912148547) (lf 7674728341350577111096) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 116561655005256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 698136016963354636) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023080049508360) (lf 3506557) (lf 9002749775282748817420) (lf 1225023080049508360)) (node (lf 93694038668630720082395158) (lf 13422362652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 1116987273641558060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919390896) (lf 828743699054944276) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164980977407000588) (lf 1116979577060089886) (lf 7305703364793423233038) (lf 10478164980977407000588)) (node (lf 2056363) (lf 1008922871206674460) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 8855401024664405458996) (lf 6241820701) (lf 6241820701)) (node (lf 1117028513516011702) (lf 891809493645049904) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8633859947400709554314) (lf 864790095440904244) (lf 6789149499130388987926) (lf 8633859947400709554314)) (node (lf 1026937276696404162) (lf 1116979577060163614) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 131948912164940) (lf 16443547845) (lf 16443547845)) (node (lf 8389533761) (lf 1130537662861443182) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 6493893499862860808200) (lf 1204359)) (node (lf 130304007577741) (lf 963870386754863158) (lf 9076861016248450646038) (lf 130304007577741)) (node (lf 44535120453701) (lf 116559775957036) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1117010363385823310) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3457359) (lf 5460875833932270125068) (lf 11476787339)) (node (lf 12148170899) (lf 1008922875703066708) (lf 9076734941847163109446) (lf 12148170899)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 1044920335097200652) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 105557613084700) (lf 7305793435686459179020) (lf 98966046916740)) (node (lf 135801968320663) (lf 819750793317302300) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 7896026214343152943150) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305913909) (lf 1130504671606538262) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15033958558) (lf 14362894422) (lf 6789077440436839301140) (lf 15033958558)) (node (lf 1564735) (lf 138549069316126) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855401025763917086774) (lf 1843297) (lf 1843297)) (node (lf 8121032761) (lf 1062950677531951160) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9076464691784659927048) (lf 4630618117)) (node (lf 61026049810471) (lf 1080969471201927232) (lf 7231952429390097743908) (lf 61026049810471)) (node (lf 7047028745) (lf 100067638165556) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 1130481580922486792) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11543879818) (lf 3309923) (lf 7231790286609372577804) (lf 11543879818)) (node (lf 93091568025196665124454420) (lf 1117015863829921888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901350691461298487368) (lf 783720898397323308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913489) (lf 747682759824424974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 136350381572124) (lf 5534689832924518449166) (lf 100615985488007)) (node (lf 106115288719541) (lf 100060793061404) (lf 106115288719541) (lf 106115288719541)) (node (lf 991329) (lf 1080959575597367342) (lf 991329) (lf 991329)) (node (lf 136905641074869) (lf 891802896575283236) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229502117) (lf 900814494413422636) (lf 7674638249566820237332) (lf 125906229502117)) (node (lf 1581121) (lf 9150368773764572102686) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1116998268757852224) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 1130537660042870852) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 6789194527430081380360) (lf 1006706695)) (node (lf 131403384971407) (lf 1080973874818842696) (lf 8560118009296671146032) (lf 131403384971407)) (node (lf 1044949476249731208) (lf 138550679928886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 936833943771676680) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 3277173) (lf 8707538819708075819020) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 86866519113756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933445) (lf 8855301941074556616748) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107217) (lf 1071941932995690510) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825377289) (lf 900806791725080606) (lf 6789140487533087719438) (lf 3825377289)) (node (lf 1548467) (lf 116553870311452) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 9298059832039456702516) (lf 1826971) (lf 1826971)) (node (lf 65428660084791) (lf 1130517866820010022) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1035927981531652258) (lf 819750800632234030) (lf 8781587009179482718228) (lf 1035927981531652258)) (node (lf 1663171) (lf 864777995108745246) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1135017065582280776) (lf 7315693637) (lf 7315693637)) (node (lf 1024113) (lf 1130538760359821392) (lf 1024113) (lf 1024113)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 9002893888271801679880) (lf 13355835527)) (node (lf 7583703085) (lf 136352529055820) (lf 9076689898154307928120) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 136352864600136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 1130484879725854732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3473791) (lf 7305658327697637818380) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 14362001436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1116987273641574444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1130511268542185492) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 11678277678) (lf 7674674275065304383502) (lf 1302559)) (node (lf 4362575925) (lf 1080987063388209180) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 900819986133090358) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 1044931880975925296) (lf 2039929) (lf 2039929))) (node (node (lf 26941055082509) (lf 98961281540148) (lf 7305703369191469744150) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 1080950779504345118) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1008922871206674508) (lf 1892455) (lf 1892455)) (node (lf 14167657960940944228416) (lf 5460866824533992112136) (lf 14167657960940944228416) (lf 14167657960940944228416))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 7674485120582419595272) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1135007172595253302) (lf 7674593222366639472676) (lf 8707709976289488486564)) (node (lf 5436416071) (lf 136350985551916) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 1135043453861691470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3424599) (lf 6789041407241773760524) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1117009266760155220) (lf 9076843033735778336848) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 123159664394326) (lf 5436465225) (lf 5436465225)) (node (lf 131957436268774) (lf 1130533258238197772) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087049461892) (lf 5100822556) (lf 7674737324360576057356) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 954858784151683100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 900815588086579246) (lf 6510272597) (lf 6510272597)) (node (lf 112434528969722038816768052) (lf 1130517865746268182) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 352291) (lf 16107044899) (lf 8781325800401094754324) (lf 352291)) (node (lf 4228309039) (lf 774706002426953758) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 900825483825446976) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554745) (lf 1130537659237564472) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 7674521149379438624776) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 1135012670153392192) (lf 7674728330355460833316) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 12080234548) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 1130485978969063432) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154239499) (lf 3260777) (lf 8707529812508821061644) (lf 3154239499)) (node (lf 134702591025331) (lf 1117024659922944112) (lf 134702591025331) (lf 134702591025331)) (node (lf 16107962577) (lf 7379508371979579588652) (lf 16107962577) (lf 16107962577)) (node (lf 62129856716849) (lf 828747553117241358) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 138546787147804) (lf 7674512145478718750734) (lf 819742003734659206)) (node (lf 105565532897460) (lf 105558351282204) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 8855401021365870575662) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 1044925283906158628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026915284114751620) (lf 94568939372588) (lf 7674674278363839266836) (lf 1026915284114751620)) (node (lf 12953575609) (lf 810734799445983262) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 9150539929242110165056) (lf 1990891) (lf 1990891)) (node (lf 14020088509751603462204) (lf 1062958374113345606) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 8560081958509419560968) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 5235114051) (lf 8560172052492199690288) (lf 8781505959783715651750)) (node (lf 128656485138570) (lf 116561118134336) (lf 128656485138570) (lf 128656485138570)) (node (lf 68726792478797) (lf 1062934733338279944) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288457225) (lf 3277175) (lf 6493992581253686394892) (lf 3288457225)) (node (lf 9002857884217955877012) (lf 1080950779503951900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 900814488709169196) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 698140415546802196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261038683465875464) (lf 86866653634590) (lf 8560027918612425900046) (lf 1261038683465875464)) (node (lf 1564851) (lf 136347495530524) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1008905279020564532) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 1071947981182058534) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400875) (lf 107214061289518) (lf 6493992586751244533782) (lf 1400875)) (node (lf 46734412128261) (lf 7822320294045380313118) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 9150548940839411433544) (lf 6778560549) (lf 6778560549)) (node (lf 991329) (lf 1130537662458789992) (lf 991329) (lf 991329)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8707754990291166740488) (lf 1122313)) (node (lf 132503030849709) (lf 116553870327875) (lf 9076734934150581715000) (lf 132503030849709)) (node (lf 61028197556295) (lf 14362001484) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 747682759690207244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 109962102112323) (lf 7231916387398939181068) (lf 14161191059)) (node (lf 105015777091751) (lf 16912449564) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 9298113870836938735660) (lf 7986667591) (lf 7986667591)) (node (lf 16443662547) (lf 1130517865612050452) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 9076626824669780443150) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 95668115193886) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 8855337975369133785142) (lf 6510338127) (lf 6510338127)) (node (lf 8121147497) (lf 1071953478740197424) (lf 8121147497) (lf 8121147497))) (node (node (lf 90671650296583557193433100) (lf 1008905283517022260) (lf 9076590800270807924758) (lf 90671650296583557193433100)) (node (lf 98531217785703672605851654) (lf 8855401012569777553438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1080981565829988428) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 6789032397843495747592) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8707493781512778776584) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1135006070465912884) (lf 9076680872263355498518) (lf 95119232770189)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1135039055815114828) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3342663) (lf 8707800026287440527368) (lf 109960357789828)) (node (lf 131954281685166) (lf 136347495546947) (lf 9076689904751377694788) (lf 131954281685166)) (node (lf 100949364644900102929465414) (lf 14227767374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399366828) (lf 1130504670935449612) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1220629) (lf 94562496643100) (lf 9076590794773249785868) (lf 1220629)) (node (lf 135802102669463) (lf 94563100622876) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 9298276000423524368428) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 1130534358286712852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819095695) (lf 622627) (lf 8560226076996030562318) (lf 12819095695)) (node (lf 8389107741) (lf 10603823134) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 963870381587398710) (lf 6376054815) (lf 6376054815)) (node (lf 8121147449) (lf 1130538758212337712) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1089541) (lf 3473695) (lf 6493920521460625080328) (lf 1089541)) (node (lf 1433647) (lf 107215269249088) (lf 7305703376888051138596) (lf 1433647)) (node (lf 5436416069) (lf 11677581358) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 9150666047623862812768) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3020136461) (lf 3473755) (lf 8707502790911056789516) (lf 3020136461)) (node (lf 31339638464533) (lf 1135023667417153620) (lf 9076870070726705397868) (lf 31339638464533)) (node (lf 5436448841) (lf 136354475212896) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 1107970729880502284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3691241495) (lf 116553870237724) (lf 8560226075896518934540) (lf 3691241495)) (node (lf 3825655861) (lf 864790088797028380) (lf 3825655861) (lf 3825655861)) (node (lf 712777) (lf 95662746730542) (lf 712777) (lf 712777)) (node (lf 139104664576213) (lf 1130537656955863062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 16912769148) (lf 7674584206371291693076) (lf 1466531)) (node (lf 516127) (lf 9297933719155262193694) (lf 516127) (lf 516127)) (node (lf 827459) (lf 954868679756578880) (lf 827459) (lf 827459)) (node (lf 136905708437688) (lf 1130517868833275972) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 6493992579054663139336) (lf 11074117765)) (node (lf 105015240155303) (lf 109956397858883) (lf 8781587017975575740452) (lf 105015240155303)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1130500272620437512) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3309933) (lf 6124994649384040972300) (lf 96217938911371)) (node (lf 103916265447573) (lf 1135043453861691459) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718215763) (lf 819749695282135084) (lf 7718215763) (lf 7718215763)) (node (lf 7584194609) (lf 1130512367651176462) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 6789077437138304417806) (lf 7896026205551422750854)) (node (lf 499763) (lf 1135012667535654940) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 7822284277342989189172) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 792724804284579878) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10847144907794593103878) (lf 1080971124496269356) (lf 7674728321559367811092) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 819741998700740638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 109956397891656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 1130538759688732742) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 8707691939896383438856) (lf 4765048839)) (node (lf 1450033) (lf 123156241842252) (lf 9076843016143592292400) (lf 1450033)) (node (lf 59928820162573) (lf 138551351017536) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130537656016338952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219405) (lf 3219847) (lf 8560027917512914272268) (lf 5436219405)) (node (lf 65424767508519) (lf 12080021532) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 954857684640301100) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 1130494775867523092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269907) (lf 1080950779504255006) (lf 6789149494732342476814) (lf 1269907)) (node (lf 1466523) (lf 136347495546908) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 7896161325630509187124) (lf 6510321693) (lf 6510321693)) (node (lf 135805189939383) (lf 1130504673351368752) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745452171) (lf 1135002771931029550) (lf 8560027923010472411158) (lf 11745452171)) (node (lf 125908377215173) (lf 86866653708318) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 116553870327884) (lf 16443613413) (lf 16443613413)) (node (lf 8389599345) (lf 1130537662727225452) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 5534662808028219293704) (lf 1335429)) (node (lf 97318390243469) (lf 100060658950198) (lf 9076734915458884042774) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1117009263874179150) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3539277) (lf 9003074032256896827400) (lf 1006739467)) (node (lf 7717953587) (lf 138551552344142) (lf 9076843027138708570180) (lf 7717953587)) (node (lf 100949364644900102929432590) (lf 16643981390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1130512367516958732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801187861) (lf 100066497314844) (lf 8707691942095406694412) (lf 46732801187861)) (node (lf 105015642742935) (lf 1116987273641295900) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7379517380278345973806) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 792718756635082774) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1573022) (lf 1597518) (lf 9076870019049658892302) (lf 1573022)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1080963973643878454) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077753) (lf 1130517868027969592) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8559955857719852957704) (lf 4630585349)) (node (lf 61026184060967) (lf 963875879145463872) (lf 8781442902787499622436) (lf 61026184060967)) (node (lf 57729259970569) (lf 131953073193006) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 698134917183275016) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567463469188) (lf 3514795) (lf 6124985642184786214924) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 1117010363385823299) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 138555109113976) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 1130485979371716622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 131952334995484) (lf 8707908114877520871436) (lf 100615985488019)) (node (lf 4362543157) (lf 963869282075574300) (lf 4362543157) (lf 4362543157)) (node (lf 696393) (lf 1135002771931103278) (lf 696393) (lf 696393)) (node (lf 139104933028021) (lf 1130500274499485732) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348927598900822020) (lf 810742501865848876) (lf 6789149498030877360148) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 7822203200455068467230) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 954868679756595264) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 1130533261996294212) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 8707601867903835865096) (lf 13221798021)) (node (lf 131403519221903) (lf 963880277192015939) (lf 9076861023945032040484) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 123157516910646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1130511267736879112) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3482023) (lf 7305586270103599759372) (lf 95667109314694)) (node (lf 134702591025301) (lf 783713199668314140) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 864785691690139692) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1130531059349127182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825393673) (lf 864780749256523806) (lf 9076473702282449567758) (lf 3825393673)) (node (lf 417835) (lf 963880277192015900) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 7822320306140008218676) (lf 1827027) (lf 1827027)) (node (lf 8121147447) (lf 891803996086911014) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875364007) (lf 1135001672419401772) (lf 9076689878363098628116) (lf 127005875364007)) (node (lf 680003) (lf 9150404802561591132190) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 963880277192065096) (lf 7047258181) (lf 7047258181)) (node (lf 7986864191) (lf 1071971070926241872) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8560172030501967134728) (lf 13355786375)) (node (lf 4362477615) (lf 131954482479180) (lf 8707746009480191049784) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 117661166649416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 1130481581190922252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023082331226124) (lf 3539325) (lf 9076536751577721241612) (lf 1225023082331226124)) (node (lf 93696104730989123407855654) (lf 622620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 1135001672419475500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367650955440) (lf 828747553519894548) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478164998020038606868) (lf 1134996726899245086) (lf 7674638246268285353998) (lf 10478164998020038606868)) (node (lf 2056347) (lf 1080980466318344220) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7379562420672666271798) (lf 8389369933) (lf 8389369933)) (node (lf 9150697582724241866934) (lf 1130512369932877872) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1417261) (lf 864790088998453300) (lf 8781397859094644441110) (lf 1417261)) (node (lf 954873085387358340) (lf 1134993975838081054) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 136347495546956) (lf 16443547813) (lf 16443547813)) (node (lf 8121098337) (lf 1130538762373087342) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 6789041405042750504968) (lf 1335431)) (node (lf 103915460010125) (lf 1008906383028650038) (lf 9076870023447705403414) (lf 103915460010125)) (node (lf 4899528773) (lf 117659287601196) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 1080987063388209230) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3539279) (lf 5534662810227242549260) (lf 13624270987)) (node (lf 16308936883) (lf 1008922877850550356) (lf 9076843028238220197958) (lf 16308936883)) (node (lf 53331750412365) (lf 131955623329876) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 1130531059214909452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116558232961156) (lf 109962102112284) (lf 7674728317161321299980) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 864786790262095900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 8855256906177794457646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329169461) (lf 882790749182656534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1835200) (lf 15033720928) (lf 7674521155976508391444) (lf 1835200)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 9150548930943806783542) (lf 794717) (lf 794717)) (node (lf 991289) (lf 1130533261190987832) (lf 991289) (lf 991289)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 6493929528659879837704) (lf 2483200005)) (node (lf 61026049777679) (lf 1080971125838446656) (lf 7305739405685070168100) (lf 61026049777679)) (node (lf 114912455614661) (lf 105565196386356) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 698139315229851656) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94567463469188) (lf 3178857) (lf 7305577262904345001996) (lf 94567463469188)) (node (lf 93091568025198314593222676) (lf 1117015865977405536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353737) (lf 7822203208151649861676) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 1130494775464869902) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532423) (lf 136347495456796) (lf 6051198666989325418510) (lf 118208171532423)) (node (lf 136901614297269) (lf 963870381587218460) (lf 136901614297269) (lf 136901614297269)) (node (lf 991305) (lf 1116988373153202222) (lf 991305) (lf 991305)) (node (lf 139104664461525) (lf 1130512369127571492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905692565637) (lf 900827139401121836) (lf 8560081965106489327636) (lf 125905692565637)) (node (lf 4362543153) (lf 9297942726354516951070) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1135012667535769664) (lf 1990887) (lf 1990887)) (node (lf 8389566573) (lf 1130538759554515012) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 7231916385199915925512) (lf 1543577607)) (node (lf 131403384938639) (lf 1117002666804314179) (lf 9076626843361478115376) (lf 131403384938639)) (node (lf 5302231115) (lf 109964048269376) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1130517864806744072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 3309941) (lf 8781325796003048243212) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 86866653331484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 9150449846254446313516) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107185) (lf 1130534357884059662) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 172041) (lf 900827138461597726) (lf 7231862345302922264590) (lf 172041)) (node (lf 1548459) (lf 117653516156956) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 98961281613876) (lf 1728715) (lf 1728715)) (node (lf 7986667575) (lf 1130531060959739942) (lf 7986667575) (lf 7986667575))) (node (node (lf 1035923583015338118) (lf 864786796906020910) (lf 9076734914359372414996) (lf 1035923583015338118)) (node (lf 1728707) (lf 8855301933377975222302) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 8855392028460266979400) (lf 7315693605) (lf 7315693605)) (node (lf 1024097) (lf 1062977065811017832) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 9076680864566774104072) (lf 11208417415)) (node (lf 7583834161) (lf 138549404860492) (lf 8560226100085774745656) (lf 7583834161)) (node (lf 61028331806791) (lf 138551887888456) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823917) (lf 698140415009931276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 3506559) (lf 8560036924712169029644) (lf 1543675923)) (node (lf 101717107957927) (lf 15033171996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 1135001672419491884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852679251) (lf 891797948303196180) (lf 7852679251) (lf 7852679251))) (node (node (lf 10551816850382935736334) (lf 13087653934) (lf 8560117990604973473806) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 1117024657037197340) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 900819986267308086) (lf 16980386013) (lf 16980386013)) (node (lf 8121147509) (lf 1130531061630828592) (lf 8121147509) (lf 8121147509))) (node (node (lf 59926672416805) (lf 954862087988478004) (lf 7674638250666331865110) (lf 59926672416805)) (node (lf 1630279) (lf 1116979577060179998) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1080980466318344268) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 8559928836122088685576) (lf 1597579)) (node (lf 8707655931444491223180) (lf 900825483422752832) (lf 8560036937906308562980) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 138550008840236) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 9150548947436481200212) (lf 1908841) (lf 1908841))) (node (node (lf 3020005387) (lf 3211609) (lf 7231763265011608305676) (lf 3020005387)) (node (lf 1482805) (lf 1117009263874179139) (lf 9076861048134287851600) (lf 1482805)) (node (lf 62128917192783) (lf 131955757547606) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 1071941932861472780) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116560313360516) (lf 13086851100) (lf 8560181039900245147660) (lf 116560313360516)) (node (lf 9076653869361651826838) (lf 963865983540641820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167561) (lf 900815588220796974) (lf 5839167561) (lf 5839167561)) (node (lf 112434676557187076642734132) (lf 1130531059885998102) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 417827) (lf 16107462768) (lf 6493992585651732906004) (lf 417827)) (node (lf 4228309023) (lf 774706002561171486) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 7822320312737077985344) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775456441) (lf 1130538758749208632) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 8559964864919107715080) (lf 10000343173)) (node (lf 91277957943850287122137102) (lf 1135012667535679552) (lf 7674737337554715590692) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 116560312827956) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 738675560167014408) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154370575) (lf 3309929) (lf 8781316788803793485836) (lf 3154370575)) (node (lf 99517816152213) (lf 1135039058432458864) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430984) (lf 810742496027377708) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194665) (lf 1130504671069667342) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 10940039198) (lf 8781316789903305113614) (lf 963857191810515078)) (node (lf 136351858475188) (lf 954868679756480540) (lf 136351858475188) (lf 136351858475188)) (node (lf 778315) (lf 9150666020136072118318) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 1130531060825522212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1026919682161262724) (lf 107213927071788) (lf 8560117993903508357140) (lf 1026919682161262724)) (node (lf 12953575601) (lf 810734799580200990) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 9298113881832055013440) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 1130533262130511942) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 7231952413996934955016) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 13086867532) (lf 7674737344151785357360) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1130533257969762312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940873) (lf 3309943) (lf 6789140486433576091660) (lf 5435940873)) (node (lf 9002857885867424645268) (lf 1116979577059786780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 7822320301741961707564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 1130485979774369812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 954852741804097566) (lf 8781388847497343172622) (lf 1269787)) (node (lf 1564843) (lf 138546787221532) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 954862082686828596) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 1130534359494672422) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154485291) (lf 954858789453594670) (lf 6789140491931134230550) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 7896107270340352737310) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 9298122893429356281928) (lf 15906709733) (lf 15906709733)) (node (lf 991297) (lf 1130538761970434152) (lf 991297) (lf 991297)))) (node (node (node (lf 73735) (lf 3211591) (lf 8781541966586139164680) (lf 73735)) (node (lf 132504104607919) (lf 117658683621454) (lf 9076861034940148318264) (lf 132504104607919)) (node (lf 43435743043599) (lf 15033172044) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167084) (lf 1130494775330652172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 89620801110044) (lf 7305703363693911605260) (lf 12013723795)) (node (lf 105015777091735) (lf 783720896249823260) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 8855401020266358947884) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 1044920335634071572) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 13087801408) (lf 7674728318260832927758) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 98966650126366) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 9150485880549023481910) (lf 794719) (lf 794719)) (node (lf 991351) (lf 1130534360165761072) (lf 991351) (lf 991351))) (node (node (lf 90673421238059478307651596) (lf 1080962877555081268) (lf 7305739397988488773654) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9150548917749667250206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1117010363385823308) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 7231754255613330292744) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 8781280757807751200776) (lf 1106053)) (node (lf 130303739125925) (lf 864791194952532022) (lf 7674737329858134196246) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 98967589650476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1135043453861691468) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 3375437) (lf 9076734907762302648328) (lf 109960357789828)) (node (lf 131954281685164) (lf 136352529055822) (lf 8560226106682844512324) (lf 131954281685164)) (node (lf 100948774286038799349235726) (lf 14362001486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 882790748511567884) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 107213926793244) (lf 7231952416195958210572) (lf 3557007381)) (node (lf 100617327796375) (lf 963864884028997660) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7379508373079091216430) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1130537656821645332) (lf 2007157) (lf 2007157))) (node (node (lf 14966579343) (lf 1335372) (lf 8781587005880947834894) (lf 14966579343)) (node (lf 12953559221) (lf 10603839518) (lf 12953559221) (lf 12953559221)) (node (lf 778319) (lf 1116992771199696950) (lf 778319) (lf 778319)) (node (lf 8121131113) (lf 882806692436803640) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 872488965) (lf 3490079) (lf 6789068426640514777096) (lf 872488965)) (node (lf 26941189349415) (lf 954868685058244672) (lf 7674638258362913259556) (lf 26941189349415)) (node (lf 57729796874309) (lf 116559910174766) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 9298240000213807661152) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5167620109) (lf 3490139) (lf 8781289767206029213708) (lf 5167620109)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 9076897092324469669996) (lf 64325255864357)) (node (lf 62128917192781) (lf 138553498501216) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1130538755796418572) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 117658683621404) (lf 8781587004781436207116) (lf 5838725143)) (node (lf 66524279136309) (lf 900818886352863260) (lf 66524279136309) (lf 66524279136309)) (node (lf 991319) (lf 954858784151928878) (lf 991319) (lf 991319)) (node (lf 139104664576181) (lf 1107970730551590934) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351717) (lf 16913031292) (lf 8560027921910960783380) (lf 1351717)) (node (lf 12953575607) (lf 7379481342685233922078) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 963875879145537600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 1044942876092203076) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 7231862342004387381256) (lf 13221601413)) (node (lf 97318524477583) (lf 109964249645128) (lf 9002947946860493013028) (lf 97318524477583)) (node (lf 128107132035209) (lf 12214435894) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 828747552714588168) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3244399) (lf 6493929530858903093260) (lf 96217938911367)) (node (lf 134702859493557) (lf 1135043458626453624) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 9297978762848117375020) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 936833944174329870) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675913) (lf 810737553727979550) (lf 7305586271203111387150) (lf 1543675913)) (node (lf 499755) (lf 109956263641116) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 7896071253637961613364) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192639614982) (lf 1116987276527599660) (lf 8560172037099036901396) (lf 10847144912192639614982)) (node (lf 565315) (lf 819741998834958366) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 954873077803089992) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 1130531063778312272) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8781478916191355863048) (lf 9597689991)) (node (lf 35737416622125) (lf 123158389325900) (lf 9076861030542101807152) (lf 35737416622125)) (node (lf 59929625468997) (lf 13422395464) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 1107970729612066824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5436219401) (lf 3416479) (lf 8707601870102859120652) (lf 5436219401)) (node (lf 65424633258023) (lf 12214255644) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 963864884029259820) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 792718756500865044) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269899) (lf 1080971123556745246) (lf 8781397854696597929998) (lf 1269899)) (node (lf 2056371) (lf 138546787237916) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8265096207105371308084) (lf 6241820749) (lf 6241820749)) (node (lf 1117028513516142806) (lf 882802294390292528) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15772016811) (lf 1135014320159031342) (lf 8707601875600417259542) (lf 15772016811)) (node (lf 117111478853765) (lf 963857187447865374) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 117653516173388) (lf 15906676933) (lf 15906676933)) (node (lf 8389599329) (lf 1108015261108060268) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 6051171642093026263048) (lf 1597573)) (node (lf 130304007577765) (lf 954863187500105782) (lf 8781695096670051434518) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 11543347244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1135023662652096590) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3359055) (lf 9076861008551869251592) (lf 9597722763)) (node (lf 7717969971) (lf 963886874261880899) (lf 9076861041537218084932) (lf 7717969971)) (node (lf 100949364644899552838074382) (lf 16912449614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 936833944040112140) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136283283) (lf 100060054863900) (lf 8781478918390379118604) (lf 117110136283283)) (node (lf 135802505322663) (lf 1135001672419213340) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 819750794793762862) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 1130500273559961622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1835166) (lf 14228414548) (lf 6051207677487115059220) (lf 1835166)) (node (lf 16980091061) (lf 131951999451166) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1135007169977630774) (lf 15101321375) (lf 15101321375)) (node (lf 8121131065) (lf 1044936279022436408) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 8781316786604770230280) (lf 1409392645)) (node (lf 61026184060943) (lf 1080969471201902627) (lf 9002803831672416895012) (lf 61026184060943)) (node (lf 7047094345) (lf 136351119769646) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1130480481410842632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9463480452) (lf 3162467) (lf 6493920523659648335884) (lf 9463480452)) (node (lf 93091568025198314593337380) (lf 1135024764781297750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 6641611587432091074604) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 738675560569667598) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532435) (lf 131948912074780) (lf 9003074034455920082956) (lf 118208171532435)) (node (lf 8120639541) (lf 900819985864507420) (lf 8120639541) (lf 8120639541)) (node (lf 991317) (lf 954858784151945262) (lf 991317) (lf 991317)) (node (lf 136905641205973) (lf 882795697320525860) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414894044026257412) (lf 819749701120606252) (lf 6789194534027151147028) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 963875879145553984) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 1071964473856475204) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 8781388844198808289288) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 963880284506996808) (lf 9076861025044543668262) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 131953610063926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 891797947497889800) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 3473779) (lf 7674521151578461880332) (lf 95668115988618)) (node (lf 103915996881045) (lf 819741997224149020) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 7822284272944942678060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7583965233) (lf 1062934733740933134) (lf 7583965233) (lf 7583965233))) (node (node (lf 188425) (lf 864777994370547742) (lf 6125057700878335901710) (lf 188425)) (node (lf 11584834534455200006170) (lf 1135017065582231580) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 7896107282434980642868) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 1130512369261789222) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005338427527) (lf 1135014320024813612) (lf 8560226080294565445652) (lf 127005338427527)) (node (lf 1614019) (lf 9297978755151535980574) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1080973869248528456) (lf 7047258149) (lf 7047258149)) (node (lf 1720439936224313406) (lf 1130534362313244752) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 8707745983091911983112) (lf 10134610055)) (node (lf 7583703087) (lf 136350381572172) (lf 8781532985775163473976) (lf 7583703087)) (node (lf 100344827885064449117683724) (lf 123158724870216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 666609712476880908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023082331226120) (lf 3359103) (lf 6494001588452941152268) (lf 1225023082331226120)) (node (lf 93696104730989123407855638) (lf 639004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 963864884029276204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085497268139327664) (lf 1130504671472320532) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478164998020038606860) (lf 1134993975838007326) (lf 8781442890692871716878) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 1080981565829988380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 7822284278442500816950) (lf 6241755165) (lf 6241755165)) (node (lf 1117028512710705334) (lf 936845489918836784) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 26941055131685) (lf 98966985867316) (lf 9076545764274534137878) (lf 26941055131685)) (node (lf 1026930679425286276) (lf 954849988058923038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 138546787237964) (lf 15369543845) (lf 15369543845)) (node (lf 8121098305) (lf 1130538762775740532) (lf 8121098305) (lf 8121098305))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 7231763262812585050120) (lf 1597575)) (node (lf 130303739076749) (lf 1080963977066709046) (lf 6494001601647080685604) (lf 130303739076749)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1117024657037197390) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3244369) (lf 6051171644292049518604) (lf 13624500363)) (node (lf 12282388627) (lf 1080980466318344259) (lf 9076861042636729712710) (lf 12282388627)) (node (lf 62127843434573) (lf 136353669906516) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090799) (lf 1062926485121359884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313360530) (lf 109955995164700) (lf 8560172032700990390284) (lf 116560313360530)) (node (lf 9076653869361651925158) (lf 95662612267036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 7379562416274619760686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582389332) (lf 1130511268676403222) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 303139) (lf 15033172035) (lf 8559964871516177481748) (lf 303139)) (node (lf 4362592287) (lf 7084324430306089467934) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 9150666024534118629430) (lf 794705) (lf 794705)) (node (lf 8121032761) (lf 1071957876786708536) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 6789077433839769534472) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 1116998271643877440) (lf 7674674287159932289060) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1130484879457419272) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11543879812) (lf 3211625) (lf 7674512144379207122956) (lf 11543879812)) (node (lf 101716973740197) (lf 1135030262339436640) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097864) (lf 8855220876281263800364) (lf 15034097864) (lf 15034097864)) (node (lf 7584211025) (lf 792718756098211854) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 136352529055772) (lf 6493920524759159963662) (lf 118209782210711)) (node (lf 136902151184567) (lf 1116992771199516700) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449786155080) (lf 1135002771931119662) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104664461493) (lf 936838892849070116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810742502000967812) (lf 94568939356204) (lf 8781442893991406600212) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 6715425577628246376478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 8265096213702441074752) (lf 1892547) (lf 1892547)) (node (lf 8389500989) (lf 1130517868967493702) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 7305703361494888349704) (lf 2617319431)) (node (lf 131404458745999) (lf 1135017065582231619) (lf 7305793455477668479024) (lf 131404458745999)) (node (lf 7181295691) (lf 12885524544) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 1044920334828765192) (lf 1941613) (lf 1941613))) (node (node (lf 3288457229) (lf 3162487) (lf 9076473701182937939980) (lf 3288457229)) (node (lf 9002857885867424759956) (lf 963857187447488540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 9298023798844391161900) (lf 7852433477) (lf 7852433477)) (node (lf 132507192074449) (lf 1130537656418992142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 466965) (lf 89620801486878) (lf 7305649321597894688782) (lf 466965)) (node (lf 1548443) (lf 123151745384476) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 954862082686812212) (lf 2056403) (lf 2056403)) (node (lf 113038991888536552793096246) (lf 1062940781927301158) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1035927981061849222) (lf 95668450983982) (lf 8781695095570539806740) (lf 1035927981061849222)) (node (lf 1613893) (lf 900806791993557022) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9298113886230101524552) (lf 7852564549) (lf 7852564549)) (node (lf 1024065) (lf 1130533264412213352) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 7674737322161552801800) (lf 13355901063)) (node (lf 11216124835161333678124) (lf 138546787221571) (lf 8707800052675719594040) (lf 11216124835161333678124)) (node (lf 44535523106831) (lf 639052) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 738675560435449868) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3539327) (lf 8707610877302113878028) (lf 10134659219)) (node (lf 101717107957911) (lf 16107044892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8855392013067104190508) (lf 1761367) (lf 1761367)) (node (lf 13651122103080490516530) (lf 1130512368053829652) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 8707691943194918322190) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 1135039055815114780) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 7896107283534492270646) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393833) (lf 1062946279485440048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 59926672416781) (lf 954862082686738484) (lf 8560081966206000955414) (lf 59926672416781)) (node (lf 47834058006599) (lf 1134993975838097438) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1117009263874179148) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 6124949611188743929864) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 8781289765007005958152) (lf 1335443)) (node (lf 8707709976289488486540) (lf 105564055633984) (lf 8707610890496253411364) (lf 8707709976289488486540)) (node (lf 7047028807) (lf 105564793733166) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 9150666041026793046100) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489035) (lf 3277145) (lf 7305550241306580729868) (lf 5167489035)) (node (lf 31339638579237) (lf 1117009268907638868) (lf 9076870055333542608976) (lf 31339638579237)) (node (lf 6510223439) (lf 136353804124246) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796782) (lf 1130534357749841932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 10939383836) (lf 8707754992490189996044) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1080959575597105180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712789) (lf 7896107279136445759534) (lf 712789) (lf 712789)) (node (lf 139104933028083) (lf 1062934734277804054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351843) (lf 16107724912) (lf 6789140490831622602772) (lf 1351843)) (node (lf 516151) (lf 7895981169550786134046) (lf 516151) (lf 516151)) (node (lf 843877) (lf 7896107289032050409536) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 891820488761327684) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 8707538817509052563464) (lf 11074084997)) (node (lf 97318524510375) (lf 109956263641155) (lf 8560181053094384680996) (lf 97318524510375)) (node (lf 128106595147913) (lf 123157382692916) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 747682759421771784) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301854223) (lf 3342697) (lf 9002677717688710758412) (lf 5301854223)) (node (lf 134702322573477) (lf 1135039055815114819) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430984) (lf 9150395803058917769260) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 882790748645785614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 6051207674188580175886) (lf 963870386419851410)) (node (lf 136352328261814) (lf 963875879145439260) (lf 136352328261814) (lf 136352328261814)) (node (lf 680011) (lf 7379517383576880857140) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 1062939682415673380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8412526040113556504708) (lf 954857689941966892) (lf 8781478922788425629716) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 7896017198347805163550) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 8855401031261475225664) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 1071965573368102982) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 7305739390291907379208) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 116559171977292) (lf 8560181059691454447664) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 123158187999296) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 1071941932593037320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219407) (lf 3342711) (lf 7231862344203410636812) (lf 5436219407)) (node (lf 1499191) (lf 1134993975837704220) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 8855337969871575646252) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856689) (lf 738675560972320788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 237595) (lf 954849988058832926) (lf 9002749776382260445198) (lf 237595)) (node (lf 1564827) (lf 116553870327836) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 963869282075787316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 1130537658029604902) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745468587) (lf 1008901984982138926) (lf 7231862349700968775702) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 8265042151815214858270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 8855446071655795523656) (lf 16443580645) (lf 16443580645)) (node (lf 925793) (lf 1071986464089030764) (lf 925793) (lf 925793)))) (node (node (node (lf 73733) (lf 3227975) (lf 9002902895471056437256) (lf 73733)) (node (lf 132504104607917) (lf 117653516173379) (lf 7674737355146901635140) (lf 132504104607917)) (node (lf 61029271330887) (lf 16107044940) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080994218402152620) (lf 792718755963994124) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 86865915133980) (lf 7674638245168773726220) (lf 14161207443)) (node (lf 135802505339063) (lf 819749693805658140) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 8855446056262632734764) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 13422362659) (lf 7674737325460087685134) (lf 10671546511)) (node (lf 8389107765) (lf 100066161770526) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 9298059833138968330294) (lf 6510338079) (lf 6510338079)) (node (lf 8121147449) (lf 1098975076504469552) (lf 8121147449) (lf 8121147449))) (node (node (lf 97318390292645) (lf 1116991674574110772) (lf 7674674279463350894614) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 9150666011339979096094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 1080987063388209228) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 7305541231908302716936) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c0eb542584560712a11c22501a5508644193ff0389507e306941da82e506e9ac9419829e478aa0bc159246d50560219370a8270f2430084fb07f950463798756a81f1e44313540d910622ac45e87910c414f8e9f1883ca81705548d25409842208041b7540782520ff2a02d2f510f9500e1668118a8030f0c19f53ff915620ea9fac88327ea18829fec21301614fee2e48626a7f3183c3b893f78b761a929fac8ab11794fce1829248a7e308b40e253ef8b761cea9f6c3c70bae135c1f1451782fe04fa28ac5150a9a145a985c07926154fae2638512a7d31be42f585c4a7cf13641f1486b879e21aa9f2c043275d4f5617493d4a7c7218c45f8622a7c30f0c0c653df8056009c87153dd8c0214041fe431d80860064048925506dd0c6e18d835b06394dde0cb9376a7ab06649ea53db83320b940e393910c514f66005800702754f5e003813ca7ab17ec03081c6a7a71be43cd876c880f0f4420342dd80e6102a16cc2dd06a60b6244dc079113518e622085e10c714f463f193cf8fae329a0a1c03b01060044058413f8286004c09f53cd833e01140db4745817e03045bd473f81ee044a342c7450b5a1cfa340c6850b561a02420c8cd10814f2e2fc8626a79317bc0df53c789c2157a94cc6490d3949e61d68314a4eb49e494c9274a78b03dc09e5275a4f249d294cc78f25314f0e44488e711214f0625084b1095637a25abc0a916ad4efe16081128357065c01881f9035549e63cb878b24f14ef63248682a777023c064476f811e02c23b5c76b0b6a1dba0ecc61703b111ce1d48472a77303340f0808f04414ede1e7857307e54ed647b8861869e21b4430485791c2215a9d9c21b0446078405753b18ed21d9c1898510a75f023c05753ad82ce02ba9d5c4c90e094ea643e88d191ca23429d3c08f0195495615c8112a4a7495492953a58346078401153a385ca071a9d0c0150b894e7e30283fb87920fea9cec3c900ca0ff29cdc83111a723244695399809604529cbc1a10c261712425c8d910954e563129393838a4e4635088b4a693004c9a4538f83be09629c6c5c50f5e1bfe37f855ea717065c01885cf035d4e26303863aa70f0f1c1f043f987920fe29c2c8e310f54e0e1728c44a703065c0d5537f80d202129bcc7af26f14df61e385cd084e0f829bdc20306dd4de637d855ea6ef0a942e7803503594dd62e684290c4d4dce39c87c2a6e303dc08a40b788aa158c23640b38166002405b536f895203b29b6c161073a04940bc536b82c20e84061817aa6d31cd439285c488e7077c13c825e88df11bc29d8472a6cf1eb42bb872b0f8d1f163e987d11c4904763d687c30f8a1be42f285c4822f045c005811ca6cb067c01f85ed059606f2045c08b000e02223fdc04b07d91fe600287fb0ff14d8e327845aa4cb01dc932481191c22042932c3d10a1a18542075253a4a61e1493252558f2e1e0492a53618bc20faa9afc5e30c794d7635a85f50c514d6e2e781aaa6b3068418081d689cb1b6c06844df89be13942af5357834218340ea53558bea1ac431453538126093c06453518eae168c313534f8bbe18ea9a6c17f269704f49a4c01901954d1e14c836ea68b1ccc3d3534385220c5a9a0c04b02314cfe02584e902312c3647188b4894f129c5ad80a916194cf607b8140a6770f3c0cf804d00454ce6263855ea66f179c1f548d58bce0fca3ffc7ff11a94cd676a8ed30abd12fe2cd84bea66720b445b5331886a4c6a997c5ef009a0fba996c8ab10ed4cae0bf813b00320322994c6e30509227644e882d91ca20b2993c17f019d4c9621d93238c164c6a960c0f906dd20d60bf92c09003200441a409982ce0262122c245047e0dba990c8c9113d4c7e04a80ca88130f44204531da602113a98dc3d108154c6630893178c32096a985c3d126154c569748eb6a6270ea41e25311890e4c3e4028824a583032c00c813a91274b04449530d8c921a6a985c61908154c2630b81d6a60f03f409d530581ee04ea981c61526030f4420752ff87a2186420752fd834218640ec52fb87120f12447c8f1111d230e46c88c2a5f315d41c792f78f5a1f1297ac8e510e1226e30c81d6900b201444948039006226a979c877115620ca978c38925a54bbe43888e511394bb642888e1102d4ace2d392b310dd4bae43888e5116d4ba60b18167019523a642888e111d14b9e307869aa5cb077c12d52e38c1218e2970c5a90ed1190e2978dd48c8319042d48642a5bf16d42dd869a91d716a42d5869a900f201c47552dd8c1e1da296dc3a517854b6618f92d786c6098a96ac1a3034a0dba969c1df043d337e13a827119bd4b4600480caa59f01bc06552cd900a203c07652cb90ce20564738814909f239c42752c9856e4b0a963c07708154b1614892c383be0e341b748af82be15c40b6486b8bd60fc2351c82b0d43238c41b40d18d4216cc35140cf819e00440684809901221aa424c80910911fde3fb88af0b4d4b0646688f2908b2334422484391e2210a95fc0f700454af626384eea577019c065481f91e2207a95cc8f5104f22b441348ef91e223ba95bc353062d4ad62d388b52567238c4574807900e206a958c15f014a05bc957c0ed255b2054473880ca55716f42dd85ab09be133c00583f2894f02940538cea893b127470184951c2d127624e84a71bd94aa632a83690abd) (ReplayFast.packedGroup 6 0x4562a50c0572942068490d489b83420c0c44d54a180ae015490d91e3293f0c0444d549d8bf65092a4dc0732601519e2e685f50d6a1892a28c6cb0c5151162e587872795500637c85eb28a14b1e30b9444a48301e497f440b8b921b043124089a482500430583d101121044963840b209514262849466a58f4904a00860b07a20224208814f258e478aa4cc073274d52461e880770a1a1032205c06d08150fc627483f0a83f0ecc0c65401a802412c044941d8822022aa00d23d08420222460c8e51181231e46c88c6a7e707dc2e9846928ad4f7e0bf813c91bb0024a3a48598082021215cc8f110b20d3a044c089057201b48258077283121de1e18286857302240289241247a0f249f982b900d201ac03391e324364564302887711ba13f41fe8883115620ec0cc83c3067e0b7c0e48225046a507414248778c0a1dcc3ce879f2492491c27e94130de60ba443b48dd80d6486c0339159244e08ac028806923c618140cc83c9000e004427e83fd10fa220c47288ab10e220ec0e482df05d20cf4924860927be48ec0a591a5059a491c9f68033015e438a15cd24101124fcc91e8f391e6e412ca48921b0c0a50043b9879d0f3e4924923945d09f61bcc44188ab11ba1d5c16f82e90f92478c9229499244e1b640aa91a507860cec15c82c5050a092c121836ea8034904044923d2922486c302904b27e60144a4a806f22b25264913940102aa220c8d288ab078623741a0833f283e0b3416f9249248e13ec37987790ead5266037949781b64562a00d23d282613d492492450c121b64a00542583325092a4ad4192095524e37c8766a923412c03a9418a7e74d2c91b806902a2478a9a5d23702b2412a921c5dd0c921b4433f44f58bfa120c1fd443785c650b2044d241086e412ca4684372096490491e83c928fe022404184450016009401e803b2476469487184d9292250ac9f9921b00ca18149a583fd244e21f4472887109ea0f7c1f1924708d2171c3cf92430dbe18ec9c48609248a1f249245491886e412ca47c083007a46949ffc14b23c54d2e302806503320024005803b21c6035c8ac817f019204ec9a5822505be4ffc441548d87a2182c21f840aa917068444d54898ec20c6a27ac02500824fb491d44f189e2151427a54878b461d5aa42c03d0109180e0328602a9071d8428a53f389ee13ec9f98140a9030f3c1f8547fa46e055ca3b53ffa7fe0722a3ec6090c7551ee1b18258a8ef4694a37c03d010551ae01d8082a8ab177c31f543b86aa0962a18c03b01094f7e2229454886f490421b943b07a2182c0ac923727be1e7c92385d72861518e17181c6a87710dca318159246e1e743cf9249248e174492187c9248a181ca1d5469879e011c1f74877910621dc3ab5463a8d648f2a0fc305067d506e1e18201031a0d0419f83af282f0b1415c836e8c07504ca368602886f10dc0ac923702aa053c8d291e307864e8c87180d522b205fc0c653a380864dc40c68195030715cc0c1859c8c0706649d14437a7be489c06d80e122b2438c04794170f3a4924a0f923d07a2506c90d819900ae180ca268225038a20e4472887128c648ec0aa814f008e10dc8d291e313024afaa0fd3df282e1e74924922701c2438c06d915900b2507ca34921aa8af191c33552b38c8e4acaa29c2cd022d507636c9244a80318ec32085e108954f7e03e946b247a5004924941d243651dc87193df01c203549139159029e478ca37883911ca21c40ac8155246e46941e19457068248ec1669452a8df180c0cc81c528de071aa3bcf391e6e51dc8ac80db244e50640ac8155246e46941e1804301ee080419f834124aa0bf4a3cc2c506dd5076a35941d247951dea139418a8eb05fc0655473848e4d5aa38c5b70b72008aa35d41f28d6486aa37c2df044a4caa9a5c3c907fa13dc9a553dd87920ba49ee942d28db4ffc441546ba8024924a35922700b2504c0ac8883246e22ac1e1883b067e0b7ca16546983321804a34546b8332180402c80db01c245648719469a8d2220c455883b285a071416f82e9044a4cac8f1546987924f748f1942782fe4e9aa00d42702b2500491b54678a0a157aa13d22701b64564a13923d282e053c8f1850d060a145aa13d427243651a4913805702b248dc1e19467067d51a602b80db01c245648718159246e519c30283c900ae0664a268225038a20f4431888507fa13f441a91e2a8cf18141e482df060a50b48f1883d09fa218c44283fca8cb08940665463805a0f1c07090e307c613648d2804301b64ebc8ac5461808602baa2fc8e510e24fb20c3c1870195517602c9412861f1bf41b7430986120c3c1b7545b8dbe18eaa2cc4370c7922c647288b10b4d4dee33d867f0f7a4dea43bc8ab11b91ffe3ff887691af238c46b5401829e478c1829400a8af182c21b94558bc218faa29d3ed248d232e44186951156232aa28c4e9289f0b343a0544d811e0332100c04301220804056541b8c16506aa25c5dd0c7551260cc80572747180c9d154478c9219faa22c30303ad510e1e3802d07c5510636886070d3d50fe27b943d85be0502a1dc7c9248a50e6368930ca86f1be43b4541d8c165072a1ac815104150ce0f3836ea86348ec21b840aa85f00b49f6542d833218140e3542b8c1a4d62a13d42723c650ac181814d246d50ae30694298342075aa13c60d0342)) (q (ReplayFast.packedGroup 6 0x6b60cb81ac82df057c0b7417182be05c20b4c15f02d105ae0af816a87bb0f1c1ee43df878e0f7a0bec16102f905e60b0817882ef05840bb41c9833207221fec3c907f907160cc81c4838706640e143ff87920ffa436c429297520a64368828903b21b440e485f915a217a3fec8ab0ff9220e455888291172334445480f919a203a428c8e110a12176473885c8feb239c3fa488991ce2222450c8f11141214e4788852914b232446d489791b2225a002c8e300091bde46786f68b4f22cc2d3454191521502451c8a50a812286450854090bf229c2a0485d914615021a7c85f069d216e42e834e8feb216c1a740058fea00123fec7fd00094eae302806508ee0fea9cfc611080d13d602f84f4a6d701a4a35536380ca50b29b0c42128b90b761e882dca6bf067c9e453598f5e4eaa0d5c5d503554d4e032939ea66f0f4c9b1532f8b124daa3fdc3cf0ff54bf61e7933691ab0f3c46a5249879e4d82923c07526b148f6306935ea47701c49a9410382ca040a382c7af0e0907ae0d181ea83ab06840ea41d38342074a22dc3d308b506fe0cf81be837b067c0de41b9833e06e20ddc19f037507460d081d087db0f3c1f643f3879e0fca32ac7b10ca91f0e3d687c28f831eb43e047bf8f5a1efa206c3d108190a6e0d2829a899f0f5426741b7833e06da0c4c16303111f1e3d687c687df0f3c1f743eb879e0faa472c07511c948de30a9490a43701d4a1551a580e251ca46ec07925f9075e1e7932e8307017c032914e8113022491e81d703064694034805f11b94566263850e811348dc0c191a500d202249f8947ea0970a7439f48dda2b2237404140898112060ca4b84392476104490d85fb234a01a482594768d2b10a482545a18b421a5291bd1a501121e5c3c0878b246e4924923850d0c2a478e18293d29e6f1344a0141c78bf6066479b81c6844701ac0d0824703a9087610e8355044546960c191a500d6523a8d2d1e32436052c8d2806103ae060c01e94c580da020aa61c6a90c4152562a0834f292a229a79cc4291e71530630a931aa97f01b404254bd80da4c6aa5dc0371e7152e60898019015952de03694a38c224c6a9eac5f71e6e4f520ebd4a303ad52d6324867a83af060c044861d03ae478c034808b2967020c020844886230c44a03c1810275500601e94b0961b17e4a008b0d2795075e044923d083e075c0a58151106e4f748d292370b961734924924727ce48ea43dc5e728d120de0cc85f907924f2c45a88e3106e21eca0381c6a96301a404154a5850a0a1c962c3ad2589525e04581829037206c1a79495915a217a0ebd21b03ae060c8d2943f807a4ffe0358082a48b03dc9ff41d78306486c03581a1287e218c924924503ad50fe0ab9236a83305fc064486380d60f8a41ec8631079064e1d88192a80306641e4883710f6071ca1f83fca7ff0c4c0a0539585ea0dba1f0c03301520f829c9c19926ba08b49c953518082020a9a6c06701094d2e0338083267f00240665309833208b435a9394a5a34e4431252c78d961892913c069244d491618093fe83af075c30987c92489489e0a0800b0105438e37c8770a09700dc9ba92eb1e713cde9c8862691cb06841899308917f01a49a6489fa5a2020a438c1a10606185c0e943f18342075c0ea82f504890f8e0d092c68307412c044843320964cfc90d805701124cfc90d85fb07e20f449a588bf09ee060c913904b294652c48d294a523c6143403b924926a20b7c98283e324763cdc45d88c9113e0f0c0bf915921c6505426881950b2614da1f1c089078e17340169375116e2394438817f07c645642689496a7cf1e6ca00533f87e24d2ca0c904a9e730f1c2e693e687e34d2c45f84f72096022430e923d08a20f242fc805907fa21f444188e5115621c445e944502aa491c8d28f3927964dd42e3923b079e012c1f84f3982aa469404487730f024924a00923b0b9a00b429783e29e6f012c04486270b8e172c92384e907e522fe82580892696528ca4a8f37249217dc79c80f7296601dc9f8933d24360b7c0cc8057038e20f443188bf267d52ce0448f372492187491e8451281713ec6364f39a816412a79bd4952696060c913904b1e723cdc18294b1234a03dc99e813f0022001c037818122b2438c92a9409015952c60aa904aa5974b2c1db54a5829e412a9e3c3c92949139e27393c691bf17dc46f54af833208d40e254ad878e0f8aa55c6b10c4952a60cc81c6a8c706642fd9462a9430e3c1b75421833213d411a9420a93f183c94c5497a82a438e06a90e283b301d40d0831303b1060e82580890866060c27b949f247a4d2ca5094192436053c8f180770a1a49243c08155234a4d4416f930502fe525a9a8c5fb0332071c41e886311bf22fc46f9350a94f1e443145419a7e25062a51c7910111527e0448433079217e402c83fd110622ac0ac814f02aa22f491b91e3234a03dca229247059a0384871840f8086044a0c1c089209610cc0c1934b2942053c8f1807727e2486c2fd840f107a218c45f8155234a03dc99e830524921e0499fd3750c4e48ec2e59247059a4cfa9f8c1a1293d103e04485fb07a2528c9f8840e83070224825861d247a11449a58089086631b427d924909fa478c182813f0a46147c637818318d5529627e83fca7e31864308921b248a06649f854a3811201e4039921b293a) (q (ReplayFast.packedGroup 6 0x225e30793da8ca34544208843f00da10e48ad91550bf61b34a76924a89671ccc275434181120014a7c948e8393181c2ee86d10c75001604580050392453c1a091570306022c1a091570c0a3ac47578773082202243ca9153096611148aa8651227e13f41fe887d25ea052c89a803d2836020c84b80131e6d12ce3c8915a868310fc036915b0f024c0c8b041c98112487c79d8005011611143b9841101123cd423b8605275621f443f888525ea225c41e80d91e620724770803d010600441a086a70dbe14cc2598461015e439a1a0c773015e39e473b90c302a20d0486e4ee18ee618149d5887d25ea221441e80d9039221fc44b84771dc21a9c36f8597096611848d4814b23cd3b8630293ab10fa4bd4442883d01b2072479e918f02a2052c8cf8ee11dbe0d061e1833f294a0d0279ec0d9275621f497a940283930174034936b2962002c012814127da0b7c87581c90bbe08d4a7590e89e633cc479790df26d6477c0a892332836468279ac08b087e1dcc0448795246a3cd479980d921c24daca0d91e10296468a79dc005247e022c04483f50ee6112402094b10f223cf479d91e502a248e406c814b21ca506c8d3523f800a02243c8923f00da51aca7451ab88c24df2002c08b08220224002843f088a46ac7578eb1229e455c8aa81830c0a194489f84fd07fa21f444092f5114a052c89a803d0106004c0a891531e6e425ca0d915fa8221e7c8af4f378066118c9f683df1e6e457a328c60500d24daca5890970016009401e8463028244d416f84d907be21bc350938503924d4c11293c90c0e1b6434f9299050a0a0c32883c1044146ae04491ab243f0364a7c90d8a3570014a7a80890116104490f93ab11024c84302844528e603648d5803d0106004400980af2186518c0a890dd0b2e14dc26884d702320b3487551ab8112022c20893ab10fa4bd44409321243e111423b860528e60364a01918f09fa052ca6e85970a6e135c8d5879f1c2553ae36c9388a31f463c01b84d907be11840a1821323cd500ea759402a8e7221441e887d25ea0174034936b2962002c012803d02824fb416f81c9046a036485590eb21d213642ef86d927120f7c3cf815728e5500e8619403231d487e045841101124eac4409321088a036486f803b28d64dac00991df09fa165c29b921f234153ee2ef86090f3218eaa7ad4f529f300eca358011015d53de2c7859ca9eb022c002843f0112036487054cd824a072290cc593031d0016002808b082211240209219229e455ca668183296244fc041801322ae13f41fe8881264202240a591350b2e4fd629b921f89a2045290ed2df0ee148660458005082202249fa921d243211dc02f85f907f64e1445a94f3243e036486c821302854fd604580050892010404494cd27ea020c00880d9015e43929fac0410116020c008801300d24fd29fec5750f7d4fd6208808901b253dc9fa814b29ea4eac27e8881270a4c8445a853709a253cc08a93fca9eb02bc87053f5a3c253d49d585c90d7e4fd2a7bc59701114ff68d493fd215553d686193fd23cd53ce2e486bf0c4153c603493c4800b02240368005229e51ac06c90d8800b022c21c806d08220224002915b22aa17ec2e6946b212e50ac97a88b70c421acc8ae94ef8c224c02a76c8b725ea50aca359096a9d7052c85554e7859a13aaa6fc8a110250016045843908220224036946b00ba0664a6f94e729d64794872808d0066118c002946f234d00161e380f509b2001443783dea9d701b42fd93750d2a22dc97a942b28de42aaa73d46f2342477aa6fc06d28d60174a6f94e729d3036487254e78bf617349ba8695038e22dc16f92f5267a539aa6fc06d28d6537aa73d42b215553963ca9220a9c715cc27654e18ae6157aa3bd45b0d9a51daa6fc0d921bd53760a8814b233d46860a591a0a9b7172c3c68626a85700cca1554118ee61e748b082e9282153662eb94ac9aef53645ee81251aed536609481271785535e27f9230a9ab0d4418f54d3808253462f083eea99f17443da871ca99b17ec302923ea99718243ce863ea97f0104a5f54c9806e4fb2a63c4d928d952ee2a6859ca97318243cc94928c5750141fe462980d64ec22cfc62b0b3e18a2a31c4fd218516960cc82e328c6071c41c85a50ff15276274886aa92f01b420453098f064c2296cc3ad25b11ff6a5487fd10755246368863ca91f037c06c90daa8ff4bac9255477a722492aa39d23308c64372a36d24b0b9a00dc45b92f5295951762fc83faa8b70174a4e54518bf60712925c5cd0c491aee36686bb249551169a9942da8da4d8aa15c46326f950863d586f90f51500e01784d908c60f7a9dfd3bf26a54fce2e5878d0c554fa62f383eea7bb23948b053dba5be1d9a9e4c47708ea45729dfc885107a07129d8c2492727184c0ea537b8c3210329b9c5e526f50c760b3831ca6b7185c9d8532b8c1e438a984c5fb27b54ac61c092b0a553010ca5c52558bf64c221f0c3c707c149162fd939291e317eca2848e78bfa5082471c06f265520d6037883491c31ec495448db80ce020a46cc0752489233e20f9444919b1abc9f948c98bba516a459c3cf27d122b603293dc886f019421b40f981f24952455c0f9277d22a60cb935a914f1eb49b940b7892a02da0b6c15f02d905d60b0817482f705840bd41a9832e06a20d7c197035d) (ReplayFast.packedGroup 6 0x31149d1947781c64a729d1c6e3088218f2622c5e3009a06f4a8193a303fe082c143913128124a94017908f0c16183494b924f11ce462c071929d0882520437186410e6651dc7f48fe7188a01bc0bf950505ae0dbc98283a7031954161489306aa07178c9a855018c1618f2a74c29106314e8e2f181bb00925372143c28727455026017908f00ae014c92791a523154ca621594e8850f1b8c017908f1fd23f9ca7f927d02aa47641e1804326520a1c0c680f907625022a7fc02f02b2423aa0cc06f28314e8e9d1802f28fe423aa7ec17f242553d60bf806f274d4efe11293bea9db01cc9914c45838249f4909831b05c631129d1c3c3005e423c0aa91d9029e4e8c90954eb98aa31cc3f48c74a9d3178494754dda94a4762a59c6e3050d529e21d82dca94b00bc0aa908ea91b053c909547f82b249f29a8c411005e423c2108431252e4a743059350a8ef00bc84782c928e705548ec5465805e423c0a6814724fa0b248ec54638c3207521f8d213048b00bc0a7908e842b164c0ca41eb842a08340dd93cd0b5216ac15b83f1048a00440e981eb05f60dba10ac2c304294cfe99f8084a87b118c633541b807e06eaa08d40d07f5500e01881f327014fd603082e329514f762f681bca7b701ac8ae53c98a86144a9e3c5a926354eae2f181baa47f20b4111c8b70c49016e43c8801035900be017926700b64a5c91f924d04460094020803d00764a3c8ec9131082a13640f9918ea72744fc0479130a6fb1364a56523f807e088a8b0c03f2961016e02d8069005e499c1118025008200fc01e803b251e49348ec913109b207cc8b081f3247e4c8c950523f8852463a8b0c411231d088ea58805a842b08540db405b80b64a5c036822322c1016e91f808b242613f48c5805b005e499c208937d254217e41fe8885107a4e4ca12924ea727104490984fd2316016c9be92a10bf20ff443e92f500d64e4c94e8443251e21b4a3791d8a727462c01780df24cd4df68c5802f24ce111c06f929ca47f088c89886298076236a2d2c4fd08360ff2111d2130b4a462c3148222a43f00fc042422380ce088a8c7c5db27024bcca5646298b4a462c0339213082200bc93380e5253a10f497f844728de4a5c94792a123b2018c27e80330bf218ac79c45a5805e035c93343b98bde06f2111c085007a0ee207ac35d043d00bea0e8223231648fc898921f01ea493c03592ff251e463c8ec923f226200bc111918b0c524a942d2929709ea21f497a84d91e7252b495085c70c1a4dae22393518dc618f297fc0410886021a91fc0f5249e01aca3552398bde06ea2d2c0f5249e01ac8b085a5087a022a2d2c223243e462a07ad41d231e4764111918b01ea4a842d2806923ce4a3c01b84d90116111c21f929d252e4eac43e92f5295a0f7c2e385db08c64934898803f246b08340dd45a58b4a484a919c06d291916968c783b98296476207ac5fb283a088c8c5805d231e4764919924d007e0ee493e87970d2a4a3c2f781bb041a44c4046802f2962484c07a85a48773088c8c5918f23b25074919924d007e17ec30e805d1fd23f9c9b292a70f16172c34a81c7251e0b7c2f781bb037a082c0ff82b706de0ee43d0833ea46717ec02e80350b9e48cc9bb88a924fa07b4a0788b50d42071411283c3050148ce2fd882d116e503a8f0c1ed041a22a4926518f807a463ca589212a31f00f411191e1252e01b4042843d231d478601e93ff249e18148f0808b082221fc442883d11024c840418013078613f4111918b00b648cca5485930116104401e82df067e1dcc9fa5233a3c20f0c0ca521f81b24a728f0c15124f9477e033915c8447019c8f091d904464a848d2924f23ce4a3c01b84d911b6002401f924d0bb6022c0338411087e52b48ef9296a3cf010422280868447019c1119351251d088e8f091d9044647963c88694a3c3019ca3742238be617ec111924ea3bf44fc43751a9887a02128d3c6b12549468e12680cca343499c126944ca31f4a748c58083007603648985161a8d644c28afc5fb28ed457601f8082a2af1a8489f9363003250f28aac60500ca08b423a93bea27f181403286a128ca071289ac2552725231ea3f942a8b4317e445b88b525ea4e149be849907f50016002806b0b42231c97f91569717134414e8116918f1684002806b011610440448083004a010401d803d22aa425c89a846301ca45449d8915d279217f426c83df10de4e141fc887f09f64f7489f487f80c64f1a328c6f327da1d5c45288748b430014035808b08220224328843f0c1a11140ea822528d60364a47946f0106438486f8b8b2156009423b85fd09ea136443e887f25ea231c1ef94ad0956168221bc2090c9a10da8adc3a70789454e36686b32459453e14882d2a1d7112402093fea1d3185c0ea50dd83ce171279ec5e50f553cee975859e9e6f040c0114f3589fe1d5a328c00500d6022c32894b29e631ccc39883f29dc313a41f94eb18b6619ea5c5c06b276251ac8744651800a01ac97f4437812207aa1a0c86d03074bac3104005868200148a8808901ca425c9b5913f229e022c32891570c0a060c20884fd07fa220444288a5107a3ac48ad843722a6457c64f94a905be0494299833f1716062c64d4eb1811610441a0914f0112001432891570c0a060c8a880e5212e4dac89f84fd07fa4e1445a86cf294d)))) (q (q (ReplayFast.packedGroup 6 0x7ac07c802f211e44d492685db0b9e4a3c9508441253a039c933824d0db20804142409383d600bc847809325424e4c94e94050db2039c933540581264a849c9929d03d6181c07c8fe9249e4d44017908f226a4934015863d18e2171c2f0928f094212aca02539383d6478630386d711d618f2049c1eb01f23fa4927860501264a7425c82bda26a49342e79351005e423c01581eb01f23fa492780570d4e1b6c3129267116e22d441686a1270209a4a284093a6a203e4049806f057a44d492685cf03d63fa49278605005e423c01594650d4e189407180e7116e44c4933882d078647841268280812744d492685cf03d603e47f4924f0c0a4d44017908f01264a74a3286a70c4a038c9c988b4a8cb4d443648c70812744d492685cf26a200bc847802b01f207aca328c71012620ac9c081ed04e6499c1268282812700bc84781eb01f23fa492780570d4244fca288093044a44d40f580f91fd2493c137913f24ce023c141828507120882a32d135249a173c0f580f91fd2493c3029351005e423c35386db0c4a499c45a80e127254d4607c81eb005e423c208927d08424a5a93ec073294544d60f5802f211e44d493e841129464a5c211841d25424a7430385e32a4149f6a5291d9063a4a9c017908f03d603e47f4924f24fa4a842e585fb00921e2c31388b725ea50bc94785ef037a0b24a3f527d809200bc847935128fd484e26d94d8a26b00bc84781eb01f23fa49278057000e01cc0379297242644d49508423028e51948ec81bd063a171c95388378f0e20da8c5c805114544d607c806f2426001c2f1946503793fa60389134971717ec3cb9374857b0af493e43f1a95a2e2c0d640f9a31600bc84780db24ce03e4100c3c328fd03e68c5802f211e035489894dd01b6499c10080431fd23f9c0c694ff24fa03e41f8873f030251e2a90c6d70c7900a6014842b26f950169c3940526a502762f7809caa3f1b5c31c551d80924d42a8dc5df0f3e4e22a8ac36f29fb1bf414d548d808e0fb2a39c6cb0b3d142e2859300a777173ca0153a38bde01341f952a98bc20fca952d38510fd0af6909802f029a423a143c5bb0b561d02122c5cf0bea1ad491f940283d70914909802f211e07ac028805700a6493c8c5817f005e423c0aa815923b249f4180930483d70af4017908f03d644c414392a1254a0354070918b24ce4aa445a93558f224d52954c24524264a9414392a10bea1a8441a932705be091ca54924e863b012416893dc82470b2c0de409d809a520202ac3c9032e015401388b7116a20b49c288a907fa048c04e87f8857b0a1c950802f0866423a0f5c287254200bc847843303d600bc847805100aa014c9099427231507ae0f59297005e423c15e926701b6462c047807328ea523215ec28725420af492685cf2a2a07ac94b92a50bea00bc847831d253a1acc06e8625231622dc45a8073105a1a8445481ad03da0a7495491d9028e054ca7e921324fa4eec9f893a2863b0a1c95082bd249a173ca8a81eb252e00bc847824524260c748d3928f28e6546602194150e7e134414e805b29590c762d883d1005e423c7f4807702aa05648ec927d008603dc1e1811300460634162818106390af6017908f057a51caa7ec02f211e051ca7e42bd857a462c167c045275d0af616782bd24cd0b3e01780db211d0af67f48fe7041a080495482cf057a51941b79213077a06040c65517846a5142a8ac1eb252e00bc8478025005600b4926928f0bde469c94e802f211e0374073918b24ce52ae106876ea34f10d4a3441eba54a0a1c95085f503d6011c021928f23b2531c14391a725414e8e1129451249d07ae017908f00b24a9414392a10bea4ebc8c588e709ea493c43e8883105a22f4a5580db24ce07ac92685cf115206b4312862703da0cbc35393a283d74a9414392a10bea3fa47f3820d037607ac2e385ed24fa189c3c692a6aa1b1734a8654ab850e4a84017908f005600b4014924d251e47642f783f309d2233c95354118bea1acc23a9410a94f22dca554287805e423c1439267294e0384898808f029e484ca89c06f28e954462ed938103da1dbaa87c5e1088251a2a4ec04b29395436a5693872a17159c261950988e2540e44588a2a94f0a1c933802f211e036c8c554778bc2502602583eea6a3178c994c2c9037912fe15384bea34b01dc9914c458bb64e1a1f0c60b294d0a1e017908f050e44c41f09476897f17640d643e1805e423c1f0932926a10f861f086e3005e423c6388c45251e12fc0aa815923b249f4025949d07861efc62a87eb18e931163718c45249a00bc84782872262009c2ed91a510f220049c0815903da4e8e43b927ca34b0f843718641005e423c1439131004e541a1f0d3a3253a1044622924d005e423c1439131004e5024952844108764a3c94b85db0bfa03548c591a5249e5414415886f07c24e02622c02f211e0a1c898802728124a942f19503188a4a3ca8485f30c16183494b924f11ce462ca82886f02aa4fb40ac91d9254e49f402482cd0379541e0179507211d54262f193a3253a1b8c31e85e327464a74371863b188a4a3ca81802f211e0a1c898802728124a9421d92970bfa03548c591a5249e54144379507a7da0564953879f24f954163509385038a21fc112932724254e8e017908f050e038c8984c458bc60a1c898802f211e) (ReplayFast.packedGroup 6 0xa44a18f5b02ce058c4d581ab105e230c46680d701923afa4d5c04102ce058c7978469196208bc0648eae92873d6c74e89431cbe010448e8fae9287038474e491d88d2303a014c907007e00a474e80e11cbd00a60b381652676241c024803f06ae0da410f86af123a3a1c7168e710ba600a473d81d50be61834ac08e92923b07dc48e846919621a4c671491d81c2392a014c22d0bfe015c0e2883925ea00a2483c35706d2087c4ec891d06ae0da410f816506be152c0b389b91eb6564c4a1825b0342008c48395851d3a1abc4e2957f1d264bdc4e787c90fa21ed475289c90f323a82483cf5b120e029c74c49439eb6059c0b189ab12863f7c11780c91d9d250e4d5816702c6034c0b2816713ce068401183cf1285560e11780d31cd53d6e7ad95831d313d6e0f981f71e7d279e4f3822f04563d6a4f3c55d0aa6152c2ac8eb3045a4cd24ddc16702c6034a4dcc35706d2087c7bb89b91cfd24761ab8369043e26ec7bb8e7f123a26e679581f902ca059cac984692b1a3d9a48ece7f1eee0d5c1b4821f02ca059c0cf933b00463d9c23489b9014a24724ecc16502ce56424ddd58906ae0da410f958702ca059c4dd81f503ee39dc0cf802303ee39ec1b4835f25d2096473589e7045619944ec49e79cf60da41ab835f0a960964735822b25ee279aac8c1bb033e16bc01149bb86ae0da410f95872b12564497489baab2705940b389b71372008a4dec9bd08ca118474349bd9d1e11a47d149bb86d205941af816702c609644d58943004626ec49f9593136d250e0b189bd1372250cac9c0c31d7e11a4735559186ae0da410f816502ce56361e789710045562e9748258ab130d5c1b4821f02ca059c74c95890046067c79f81f312e156261ab8369043e561c7ab8e9902ce058c1e783d11f563eec019860500ca562c79f81f30bb64e04ac4882aab1716bc0dd55898d4250940e294231d9d561e0b281670342008c2d795871d3256240dd8f3eab1307ccac45587879e0f44ac381f50baa26e4ac68e871d1600e4ac58e930d8217e420b958fa47e22a2ac5c3cf03ea26e4ac68e8708c2562c747558d83ea5612ac5c6d70d8a2712ac3c5af2b0e07dcac4c9b92b0b029c483557f9d323a74abf9584ab0f06ec73b55859d3a3a642e4835706d2087c73f816506be059c73d825b045a26ac0fa8e77033e4cec0118e8707a23a2c032841724a926ae0b28167135626a4011557f8bea1724353816502ce068401183cf07a23a1c74584170c4a22d49c2957eab0707d473b558182ce059499d8e87007e01247168e71085a51b426d8ea10bda054cabd8e82aaff0f44745841709ea4ba4735557d824e05da453c577071e229aabdc2cb037155e6055816eaacb12542b180ab02de4afcab255778bce179427555758b221d8409b8512aae71ec4327855eaae3068c0d08258aadf1594a50556d82221ccc278556b825e04d40115569898e13b20dfc2d1037d559e0f2825eaacb158ca9f55638ce619b42e255618b6a16a43a0555f88a6112c3059300aabb15542a78512aab70e04052816eaab34a1c84184192521511e3699446aaaf192c22d42618b761d0a0dfc5ed037d0976130835d04b9555632b92f6aaa71a4c11d55518aea4bdaaa7c61703a5553638a82b0aa971334081554987164bdaaa3c5450a254dee03881d084d709ac0ee8661015607f291bd23726f60c5aaa1c5e90375212611d884909154ae61c093930e2a2074476954282fb1f3c95c817c908f211c11d55458bd206e242ac7f510aa0baa423c827108d550e332856d0f755506404888c855f0d340f782aeaa7f1154238553d8e5a1f0aa9dc1cb24f154e633a866f0b8954de32485e50cf554ae1c8952aaa6b0fd428755338ec2144aa98c72b2a5f0e442ba87c2aa5b0bbc42b8822aa5715d4a7f55298bd60fbaa93c61303a5549610c95238bd206f2a90c4c70a2154461ad82d6aa0f1154245550580e2008aa7fc67725ed537603b9304a9b34c3c245521d8c1e48729dac75505164ed2a52c615080d5286083816c91d323a4158547f898e13aaa3cc35d043551963328b76a76b4ed43e754598752097aa07c12905dd0a8e15182b8a80b0a2c15c5403a57e11b29c9c37b0ace02ac9b7c10d02e14d4695f8170a69f181c31e48499092225295fc88b10314a9e2f681b8a543116c2af529d8bce4a5e10c81e30cf54a3e27784eb24cf012c9f441b7809206da927cba101562b6a926c5e30371476605480bd04d205ec9b791a1901e209289ac5db280544c62f1941aa11f1784a2c48998086046a26ec06f257d0af607d8022840318140e241eb8e821cec14894a081f3228444c84dc8127130ca4a402f83d603e4049927d005e423c89a924d00563fa4927805704024a741f0843525424a3c0aa91d9057a0894126945124ce20e4070882d2262010ca8842bd83d603e47f4924f0126080494e83e1254217ec15e80d0840303e403981eb005e423c07180e7234244c2049d2972726024c950820103d603e47f4924f0c0a4d44a0288b5281d024e0f5809326a200bc8479135249a00ac30386d708824a3ca02886f27da541c9a792a6a80b07ac07c8fe9249e18149a8802f211e015ca825393a52e024c017929d08a208040f580f91fd2493c3029351005e423c89a924d0056015c07392672a0a093436c882b050607b49c042018126)) (q (ReplayFast.packedGroup 6 0x16cc1b4835f25d232de12f81d493b3392c72f86dd0bba0da41af854b0ab232dc4ec8e3f04b608b468c957b2a3a398c71a84f309b6309a68cc5dd0dba276471f822d1c8e0d5c1af83c50d720ed468c49d986ae0d94306863b249a2764a14872d00920cd416b4cb79cbe1b7465b86dd1c7a44d40f9959d1c8e0d5c1af83c50d7239eaacec5530ab20f8c9238e671c72144c27f8c14996f38f40f98e5f06d20d7c71f825b045a1ae465b51359c7a17cc306860b1c7e393c1168065226a566e35181c4ab2f00a432486d32b1a565aaccc42108563e7aacbc2450142565674980e11cad06fe02481beab27260c2e255918da64a62ac6c6070d3555fe30386d326194c5e26b89909d5f1e541da8a38848b00a41b4816506ae059c12293172afe562499d82191d5d562620894a30866393c20b8e4aaaff0914219842f1ca54c5e1228433262d539e0838d08a62f091420880a11c5a035c718931728eb107c72754738852392a98bc36906be059c0b180d3262e0b72a11c6110d353abe2f394469d434ba47574a678b761a0a4a8c0db01c239aa366c06524a90916050816502ce25447508e2d1c964cec71e93bb048a20b472f88b70f22059c0b2933b1c7a173c2cf93cb0d9a393c5338e529d4302843c88ea101c23a1a750c0a102ca059c99d80e11cee173c0158ea1116e20b40d6829d029e055473a8e7127ab012c39f4ea182ce059499d8e770b9e167c9ae93cb0d9a3a747458e8f14cf10d4a51495181421e444a849b380b20ff24a8ca6712a23a8497a89b29d4300b42e6816710da52b49f684d11d423a0c06a814f1d7651d47884ea181c239c4a298ea09eff0594024811494cf25447168e4714ce17dc2fd8e6707c638fa533c0330b9a05943138695116e38d497a882d295a4fb489a84d11cc638f41668049023525462e6816512a2189c34a88b725ea20b40ac8e2d1c6a00cc89a94ad27da38f42688e6300920b4408d495192a226ce45b947292a317ec2fc816502ce4bd4416886d02b238b47278e3f1c6a44d40d08e3d00920f4401148fb8c924e5a050c0a106ae0d7c0b183c50319237e1e783d1089d02865338f73005205940b180a1027a04ec16f8301060a3d147c188df2b222c6c3c081c72b0e015c45b8e4325ea55fa46fc5590aa6143c1e88f830f0217ec27b816502ce058cac98023033e3cac2e781c711be017441e8eb7106f508c0e140a182ca059c786958d106e0f3c050802303423d1241bd5890ffb05942a58559022a539c08940a19e1a01845338f730bf600a4ac695931cfe0da40b2835702ce0f3c99d802304323cac01885cf27aa3e0c050814f0296390c773843927ce3dac41b8f7e814301840cc816311f624544d989510142048409287fcab27104421493e91ecd564621984291c8601047b353d58f024f52ac6cf0d2b0a00f4ac4c14b1dcd5616ac28f0cab0f17dc3c08626ab0b053c721557f808200f47b3886d1dcd2c6e2e685cf1ece01347954a679cfe05940b38b1b2afe008c1e78f672b0a3dbc2318f6f0aa6152c2ce859714cd56160b38165163655fc0118f4d0052177436e863d0c76111c721958302b23d8aac1c3d11ed60f3c7b385530a9615643cf879d1efe13ac7c1850f09ae13ec54855818e561f0aabfce7f033e0d5c1b4821928e325c405289009e9b05940b394709e730cdc0c64ef58b661a0a58dc0290bba0da41ab8b1b0da2192477a8e43007e086433f4ef59cfe3bd40aa8f391dcd3bd67a68e7e963739fc58d8e431dea3d360718f6e9deb2c6c7218e7f1dea3ce60b285530ab2058c06a8eb702b2053c1f08f631e1a4f7c98283050a1d3bd677a8b1b9e723d9c01485dd1cfe0da41ab854b0ab200fc01e82191dce13b426c8f4d0dba111c58d8fa38c1a18f258dcf7b06d20d7c7a2825b13763adc11a8cb5014a2c6a7a6cf391ece00f477384d90ab2152c2768e7f1ede24762318c78920f1cac2774029920e00a448e8f671e730104721804b19c924760148e7f1eee241c48e81f91e5600fc0248ef59c8633960aa8ee6923b00a473f8f7706ae0da410f891c805300a474c80d725d23b3a4dec0490355175672d81ab82aa3c02014c90706ae0da410f854b0ab200a47a689bd1f46010401e84ed0baa33944a18f39088e10f47d381ab1f3d33960fb846919ca560406b92e91d5117562ac854b008200f427689bd03ee17542348ce52b0255fca518ef4ab03042458245d58082250c79c94a31f3e06ac8f08fa68357175436085f9083e06aaabfc41519b106ae91f81aa9f47241c0148f4d06ae0da410f89bd25d23d6e06b8e309e7303947d149bd804a38b4020803f007a3a1c7ad8e771ce23ce4749957f137a39c4743854b0ab213b426c8ce4aaff39c4743854b0ab2111c36b93251d1613b4362841509b2375279cc8a910664cb479c541f81c2039c7474f4d81c24ba406d8e6a93733b0c4dc8f4c9cf70ed466949cf876a302a4e2c16702c626e612a80d2918b231499693869287250c02680411c79250e725803f1e5d00a61b4835f00524ba412f482f86024f62014c029105e059c0b180d7128626ae0648e3092870384014c35706d2087c483802912863d6c1ab8369043e059c0b19583180920be1ab8369043e241c01489431eb626ac73b85d50d5e00940b19381105e212c4dd8e6b045e507c13b49ab920e01041ab8369043e) (q (ReplayFast.packedGroup 6 0x221472d93651f263d5c0ab8f009eaf05941688112910b067c0b28167110a3eec1e8802300ee3b7a091c5ed02452216014807b0c3a015441ec3f5089d01567bb841d1f9200a42218e5b0356015479f804d083a3f2401484431cb605940ac811305923e4a02ac83d1e02012c20e8fc90052110c72d8027107a3c042208fd50b9e10d47dd85f9082222147f188cf116e01544168f1f209606b2442c83d1e0205942748114907b10747e480290886055472d4029907a00a47ab8f1f00d201dc4424f57829e3d5a7bbd34f1d3122167dd84211cb520f641e8e5b00522214767806f1dbd221641e8e5b110a3eac9a780d51d3120f60b1802900a2154c2ac883c9eaf022c72d488580523d5c0358e5b110a3ddc03893ba9eaf22140148f571eee396c0a78f1f00de4eee06d8ece9eaf3d5c4428f77277600a41b4855306be1564033806d00d23b3c12c8fbb1e3e144411584fd1a3d22160b193bb005201442a9855928c6396c41ec06700d601b40348ecf1eae3eec78f85110c0a13f443f8bdd110a02f441e94cca8c74f84a0fc1591f254f860b193e0a77f0a7408d53bba77610ac72d53bb805201b420a8fba805300a47ea93bf1f5610a49dd8e9925d23b3ca0f80d51cb5507ea0f93bf1f56152c9dd8e9906d20d5c2ac803d007e13b4780822109b22d2c6e380ab19b9507e9748ecf27763a6406a80851cb54efe9df8e5b010a010472d93bfa7763a6497480d51d9d4eee0b380af0076010c2ea534f808e4eb27efc36906ae059c05780b3008a086a014c41d1f9200a49928fbb25d23b3c24191e11fbd00a620e8fc90052396c9928fbb27764d3c05053bb883a3c347e4534faa1e3eac20c8c68805350c40148f0d8dc612e269cc16502ce068403c8022883b10747678d391d324eb401d80dd1cb510767868f3f1a723a640b38163269e3ddc05981ed083a01cc9dd80c91f56089412682470072176c9d68fdf1eae00ec2ff8e5b00ae566c9c0441da5d201c47ab934f1eee058c20e824d019d10767dd860500ca4ba40338e5b083a058c7ef8475277e033a9ddcd391d32011c1e7934f1eee02cc0b2816702c601cc06480231e9a093413d8fdf211e3f54359899ca69f3c3469c8e9906d20d5c132821b01653c9e1da8c589e1b34e474c8045275934e669c80e31cb5034e12380d29a73036469c8ece9dbf053c78f4e8f98ee2bbc0558c109d174fc403c861907c6144c9804e7f824606f416484ee9cef162c0bd4e758b921892069c16702c601c40694d3980ce4ba2689d3d118bd279e3ee8ca4825704ac3aa8f26937701e4a31487990f226ec06a80d91ca526ee71680dd1d1d21e67188e6b01c63b1a400c60729211ff63099590848b1924309835f06ca177469c81c9272e1d6c18c41218bba18f2046c08d0242091406b80db1c59091609080a1048a38b4735806f029e39d2122c121011a028402880e501c2394c718807300e201bc7278e3f1c72181427e87fd110a20f412247fd9c7e18141b4835f02c60ff4208841f082a033c72b8e4b04b617841ffc6d7269d09160b181c5044a033a090c08d014201a40368067048a048474580d71d85091673a80d71d5504860b1818d06be0d5c27e83c50142154c0b1818f00d6001c2a5859d048a04840a58ee2824302840038163031a063c2a585530b3a0914046806700d21564036851106be0da403582590242052c75442458ffa110c045412182ca058c06b822b175e052c0928e711a260ccc089408d814201441b4855306be15640b18e7f048a3adc06a8e4300d201ac0368f0d1e8a09647b585110332181427e808d01472ebc0608bf0811b0f2404680bf017a0ffc58e887d0242028c3fc424580ce01bcac240a180520914a0f80a10ca3179c020844307dd02861ab8369048a279c01f82191376028473b803d004a19447388ef103e64eec2148ae11066029c9968c448ca315642a5803d09da173c01f80251dbe194443684d910f22bc4400810703593b7e609810915c139de01e803f00f6152c2ac89431cee3b7c27684d91e87304c0528af093cf020c12249bb93763a4c05092e901ae3b2a4ddd41f048a0284014836906ae0d7c2ee86dd088e18f4303860d1e9a096c01f89bb0432279c6168c25180a1a2474e81f31e853a1e2e7923e8ca3194474354418c925102a0fc5530a96058c2ce818e93b30da41af89d88ca307cc797424581420914328941f1ca519463288e2d01ca028289ac6490c0e1b4434d4f5ba5d24cd273dc71f0e0934e60d0890692a3058c0c849078bba0d942ac8649039217143cf879d0e0919460508245283d18e638f87c2848b091405095952b2e0284014836906ae177436e8639043225447168d391cf6393c72f85fd02ce059499d8e4b00660da41ab835f0c76035c71889bb04b650a416f86511cce23943ce87611c720f1472384fd0d720ed46df46518c761dcc31e841109f619447318907063a391c0ab8e349a73397c0b3816526760da41af860d0c1618247a68e3f04b601241168e351cce393c72585530a96156428784ed09b213ec69c4e7b887618f24ecc25b137518e6014863912a2276268cc35706be0f124a8d2e912a20282483c79f0c7518e636e85dd0a961564220926707d619fc34085b3120e18e24ecd5971c5a02841b4835f13b2096c4dd8f5a93b30284acb80290bba1b7471689d90cfa) (ReplayFast.packedGroup 6 0x1b7c02980d31dbe074c718843b1cbe394c23c86b71915014e015802900a610ec20e40538c1600a401586df1ca6014c4dc8e3108f24c3472f40539372394c71f802900561b7c1b4835f1c62014c72f8263046a1adc69940538c1620aa015c02b00a604847298e431066037c7184121906600ac029808d00520da41af89c50242096412f87fd1cae339472783d11a723aac0128043008a392cac48e351c7a02cc26c81ed231d339601580530ffa395c721808d083e17e49d680471d651ff6014883306d20d7c090825f0da61924ab889c50056014c0468e4302ca0d5c0b385dd120e543c99292430cf638f47258e4f03da00e420a918f09a2135c26c8e631c6a546c02188991c8e0f14011872d1d5d04864e2812126ae04840d089c50056014c4198e311c8602340148e570ffa397c11786b50bea339472783d11a723aac0218e4b1c6a10a4a634ce582ca059c1fa841f0906276c68e802311cf011c22747fd82421ff40144121938a00ac02988331c62390c0148e3f045601740908e4f040220ec4418ce51cae107c47394131cbe399c369949e99cb00ac0298029138a20cc7188e3f00ba0484727808d0dba543c725841511ce397c3039298824338fc0468e431d5633947258e5f1d86048472b4ec38b9a10a492a49c5938a0232419c08d138a20ca75fd3ad0141014e02980070076028275bc06511cd3ace7598e4a80b7484c155805a9d6717349d680b3008a07b471e8cb7105a22dc9634ea1876a28d265bc0390bb64e024ecc16502ce25cc4ba8022937301cc974421782ce085a417c071274d200607389b888ff005c9d0402b8056014a122c44127d100ae00380a1008e20047b3842b100209147b58007014200ac01481211ede037423f8eb6848b001c050804310023b9c014802b00b2054c7b18245226a3d147bd89d911ce3ada122c3e304892006003802b06d20d7c400860d105e32dc003883388fe0282417c02b10021834415d439005120064008029005644d400389d901b63aca400c007005600a40e088012afe276400380a1008620ca400c0070142011c4159599005200ac2ee807b105e112c400482f8382001c4ec80db1d863b1c8aa8ed29057001c050802b00520484021815501ce3be2090c60b0dba10ec090402b805610cc015808d0052104443d842b1f4d11ee0cf8045004500ae015808d1ee6058c9d6800701b64e9c765402b88f600ac046882f138a20ac75083d11a72011c02181551de120ae046802b105e0f4475f8d39008e010c0228f671f5e1ad44154ebf811a00ac23d882f138a00a40b281671d7e4cec75580891f9a3dbc7a885cf16353afe9748f6701b63afa755c5e7234d20be046882f138b001c9d6482f938a11ec015882f1d433a8475592e913713aae0148ce586d20d7c6724ea180520da41af8f6f19cb562c767482f938a1734046882f275a010c672482fa5d2036c759882f1637015c92a49c5805602344e2807906d20d7c974825f137527161e88d39008601e44e2883382aa20ca4dcc0db1d8d20ce77380db1d5120be2ae85530a9615647ad482b82c63cbc77885cf1f5e17d431288b7105a4ddc0a38f87105e3c5223fc163274d11ee029800701ce037498a4053a75a0232015c08d08f600ac02980252759014e0b380af01660114021800703da014c41688a901b63a82029c05302ca058c43e80db08fe17e41fe84f725d204f475481471d5511fe9748ec280a7059c0b1805900ae014c4dc402b9ed6016401481670056059c05785f901360574023804516363d9c79580b303da22a44158833270a4cb41fd83fd270e11542c084992a1911ee046847f1ed63dec02c93ad004a17e404d815d008e011458d8f671e56504405981ed115220ac4199385265a11ea23fc55d0aa6152c2ac80db01ce3ccc23f93351f264eb223fc5f90d6a11fc9d680b3004a011c02281ed1e5e173cac7447f8bf2016404d815d005a519c45b88b525ea4e1423dc3fb07fa11fc23d950c9e673efc9d6934f016600940228f9f03da3ccca339333115100ae012802b1e56085e10b80b49f27001c9744f8f95d630340558c669f0717349c34f7f886a4fa2767c6490c221b4c34f4907808a3b3a122c2451ef61f247c142458c1a06840e49583120d074e30693b10492005c03a824503a53dde3448d8a9eaf013402a4f3f81a638c278fc21301653bf67c781531df93c066d887dd1c2d3b7e36f860d02413b3e2f4821703753a663ce947c9cb700fc02a45d58dbe177433f441d8dbe1774a8041ab82ca059c2de85bf004501561079542805300a420e8fc90356396c21e8fbb088e3f542fc80551f56175479f85db082205940b18e9910de4bd49c288b710fe561c9e58f1f1fce1e5c0348f93060a04ea74cc0290356396c02a8fab0baa3cfc2ed803908220594a56937d09a23c044dec03d022906ae76f81ab1d9e221603792e88357035474c80551f56175479f85db007200a4208951903550fc697a882d07e117562ea803f137a396a2eac029083a3f244428fd5088e396c2ea951d283d175601488851faa10747e484470ba9221602a854b0ab23d5c2758f7f083a3f2401488851cb63d5c7f1878b00aa3eac26b85590a9613ac21e8fbb0bf217340cf841102ca0d5c1b2816702c63c0401b937d10de4e1443f8f1f00d2008c2d78a9f037a0b5c19a813a9eaf))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c2e24eab815207f2743c10505120b5a73ac6970d321712731c3a123b1168620985a08693105c1a442138866084a72bc5fb1ce9394e1c09564855f0dec15748c7884e231a721c42722bd38fe2f583ea832f17d40cb40518b96014271ec5852af916961be94a080c7018c2d24e3980de4f7a71ac0572a2d38b601b937c9c4b0174a124de1870226aa315c38f0c55165e1c28596837f01b40df4c4580723112100c0650401377e2f6957a9a73182c8474d15885650ba285c6110a1533fe2f181bc9193183446441ab8bd606aa672c04d24712dce1c59550938b1114a6949ab8ade55e24a1c56f259655e2454c1d710f6086244cc56902120e140b6437586ea09c41db48378ad6556a23dc56f08f520ce39984ee905705ec8d080ee8ffb161409381788d6f0e7c96d464588aa159c2a0462b8e5a1f0230fc25b04be023ca8245978ae205ba280c4fb2299120e25580ec88f7029c0b7445f8d0e1baa170c2e1046d10762f288fa869317e401685cd06924f2c29785270c5652b21a4c02d116e22d497a9385295a0bce28f89b285e30bcc1a482f0851b16249888176842f015ca2842138b9a50bc3c58182837f10f4a1841ab80963b820cbc5c92985051601c85db29590486034933c81a7049c0948bcc80c330bc1368c6280b705940b3847a80a71924a1140518bee1ddc3134031805600a40298e5700621b84729842f00a6395c3c880531cae00a4015805b006200ac01486d51cbe01443e48e6680a301440298e5700621a9c2cf88b5270a00ac01486d51cbe018471f80d31c9e13d479f40d3805600a401886e100a60f4403c8d3901a64c6c229804710f101860298e5700621a9c2cf88b50d4200a401586d51cbe1b8472981211c9e0f4410b828d00a6395c014802b00621b5472f85f502ca059c0b1806100ba38e4718850d028a0b7c41b412180ca5042028c0531cae00c4353859f116a4e1401580290dc2394c36a8e5f00a2399c30b86151c7e393c23a935280a300ac01480310daa1f2472f403180a6395c0908e4f28ea01440cb93cb006222da0cbc0531cae00a4015805b8b9a173c7258f571c79014609080531cae51d402d85a90be601442e785cb0c3e38f473182132af61e4c72340518242014c72b819728ea393c02d803100a217cc41c887d116e0fec1fe86250356397c241868d1c6207140388e3e832f048472780531cae107c0298e5700b63d340df802b0242393c0cb85f3006220e443e88b707f60ff431381ab25d2397c2418e30837f17342e789428357184c3078e3f1cce1d3c9b1403180b616cc2d480310051065e032805f1e7e38fa090c05b032e184472f835f0c2a399c30c8e3f06d20d9403980771c62098c71c831f046a0ba4090419780b6184472f86191c7e16cc2d485f300524ba4718823500ba071441c8031905a00c433f41219a2a1a24688405b80a6395c02d812128e50576003931a8243016c20880290bce0fbc00380531cae107c98d8e4e80b7014c72b81211cbe17d4014815d1ca61acc10981bf1cc6172c31288b7105a016c72583cf0bce065c71e8217115206ac33f428d80a6395c2fa816702c6071411282351355085e35985f50c4a22d4350800700a250447278d3900e638fca578e30832f00ac7ab802880b7014c72b86b30bea172c31288b725ea00a402d88c71c7a38b40cb82168427014c72b802b0052083c0188e871c7906fe01485e51cbe014c72b8e530d66154c2a5859d0f22165c9aa8ddf1c4a2dcc45b8453105a00c467f86811bfe1cac05583f3008e38b20aec0531cae048472f85f5005600a40ae820f006238f441685cf294d065e01280490425057601481211cbe10740298e570a024bd433f86450d021ecc468882d0bea05940ae81630d6e22d49c287fd0d621e4441583c70b9a1a5471a81bf1c7a065c01c8cb711623e0ca5681ad06f60a342b384d109a60a7444c8e2d03e2493c22f858b074a5252415c0531cae00a40908e5f0a024bd4340882d11a2107433f87b30d6e22d49c287fd0f221ac42fa8e4b1066001c4a1804b1c6a4ddc723882b1c9e10d41f5872b1bc120ae9c280531cae17d40b3887f09ea38e47189247227e38fa3fec0531cae398c3c580531cae398c2e580290bea20ac72587fd106622a6012804b035a0aac71a483383563dfc727887f09ea38e40378e309057398c2e581650a9615641eb84d70d2a4fb4275871d1c6a00949df47fd9c9638f44a1935f27460a74268871c8d6f014c9aa8e568a03014c72b88b726a910760298e570bea00a42e385e70bd217947258e3d1cc6016c45b83f18d62492a02dc03900b60fc471a4213a42638d20e9d2d1038900c60298e57005600a40f68213041e38b471e803111510486986802880a7014c303882a80a7397c0908053005200ac36f81d3083a14043ce88851c8e38fc727855306be0d942ac8e39062a144417184fd1eee364a280c60900522324015441d83a6397c0908e3f00a6393c014802b0dbe154c1af83650ab2059c0b18e67083a032c0378e39063e146417485010d12364a20ec12100a622147338e3f1c9e154c1af83650ab238e418f851905d214046c541d39cbe014c72781211c7e0da41af8e3104c608d42418c248243014c727802900561b7c1ab854b01a6074c30688c91c62397c2418c8b0f921f4c7338c8f0f321f0a029c0290056) (ReplayFast.packedGroup 6 0x56a640f8e76ab4f00fc0de55a5820e05a297dc3a725f55536086954cab47177c3a155a18ae21692acfc72f0f5556761be856b021a05b2acdc03d0225565e2d4873cab2b03f414d43b9809a0ee2a61c81710a20ab2a08d46f007a004c089531384fa4c4a9eed2ed05614f06005801301054eee39785c4a69f15c41c294110b2d449610f821b1c2b01149ee4dffa77630aa584c01b001a02ba38ec3d5079e13aa38cc04500860b4a2d1c71d0b461c620c9c1952986064c19c82b690871e4488544bb800e04520c9d4c310860ea49a7838f03260f14aca87c1161202cc25d8dff1946565c33f85d511d6449435891269bff4f0470a8dfeab2f192425d8ca32782449c3448c88ab2b4d3ca61872d056d56462c583a502f11ce61c787390aee1f1a73bc3a51ced530e42183a9269e0e3c13e83c50672229ca61558f9dce3222aa8d3d901094b1e9638c5ea83f39943da8e5ca81f1004228534f9a26329c421940f04fa4d3aa07cca7281e554295dc25b04ba079495d540f994e507ca07558b8c2e1db2ac4c07504b9561631987aaab07068c0d0825a905f097c417825aaae3032cab8557f85a655e40dd557d80ce4e9a33ec5e90cf9503ea078194a99b1d543e7543385221cc43918eb282671ec4a19412d826604b4011547da2da01d412c540f90864efe1c39312a6770e747974f7b8f5e3dea8b6c25f04b243fe309942899d30e3ca9e4b0996ae2c240538ce896d74efc8b680d501ba43fa421c1932676229c615947d182e077457a8b6b108653346444b57814a2d5a384c7090fed4b8637c92e10e751d3e3a7940eaaf713342af5315875e4c52abcc2d30bda0b5aab2c0770281554e1d180c10d26161c24c8455109155463eb8c5eaa9f37cc413834e90230b542f48fc882b7208c408815aaa8723d43e755278c6e1ea2a8dd1a101d154667ea81fc846f0e8c4218853046d545e19483b6aa1b01bc09d55058b220622a69c6370f5553361d180c12aa5530e65294a18a5e324a99dcaf51856528499d8ca703ba09a47638813108632241d19552a6774cec61554af8b2204dc0c454a78c2a1da25b5c813070220dc5b554a18326305a170c821104a1fd442282e0a8232074a08549f82be206aa4ac5570a9213b2a48c8130746207c6f9547d985609a460b419383260652a3cd2ad01e151ce2b59472a8eb15ac1bb9473821205b2a31c06700d6096215fc363057e086a7a6cf4d18bd4d7ea3c83c4856f32943ec8ca28327064c4538c9326be0ce42978ca4840f0e3415b8206a8a30fcc9d1804704314d7e1c6935f28730ea413c83c4a79f16dc2de869aa5870e340d892c2a743003c0108114a6bf30ac0c98c7d26be09fc65184ab04ca229c649856715ea029c084816b26f72064407933b01d94d7e1c692c9878a0eac0c75177a8de00f40098114a2cb164409a81888e6f0e3439b86790f81404e306863a971b19dc37342e7814e05aa0c9d35f05ce0ea40c948af870a11ea3dbc385115d0b9e9e782e718bd1d1631687a885cf4d7c1dd935f074e0b9ca93954f26f6074403a83a7075631343a28b8d024a45343e4914a85cf4d7c1d382e718990a5626587590e460a52173d35f075650e49d0839306b6329c6158745171a37cc0b0858b1042209c47a8125019e0b9c8b291412592056480842e7a02608b411387cf05ca0b9c8a291790fea4b243db901522ee039c3699172a02745a48a192c902b2404aa1cc3bd26bd50be20b9076a84b04948a1535fa79e317c653935f283f0ce48ec541191da1eea103c20706dd4f7e0578218a6bf4f3c62f935f071a0f12280c501228d45b6809909901c645b29dfd0131ff2036482c53bb84de328a9d0d34f194d4df60338083001203229bbd3d929614d7e6898ca726ab09fc9a7c7d319454cee0608c88a5930e34034808303624b22996c06902814b0e01d821885e3097c12c861305db01aca14423d8822189a11cc3b1258508de11e834d046e08e405c87c905e2062211ec2eb05da047c3e48189017208f298ac761026e0c6296dc12505dd4b462c5936c91bb553c46e81d100ea1452966c0bf0b1220aa964c03d05a54b1e1948c4ca4d72104412524f8cee18aa921d2cb02d1385624c8e14a47350d423d523586ba0882909c37708f547663e88ca4872f0e5c797518f880614528afc80f10d20eda149c1a505254376234926aa11f1ec40f1836ea0970e340d9873105a937ce2c58df29fcf4b344124233869a08cc1764fe3874205ea382c0c70e093f56420881883ab01d40ea4fbb9f762082178c11f05e13bc62b686651de13f361b1835506d23e9a382c0c500450a5614a87049f930b5416b804903750a4e14980229f7f1cc43d14847a65e0e844234fbb902a3b1a7d7cf3f000e010498084509f3f096c7cf825e9f57011c2294fa7a5aa43741b74f9f80e250a27c9c6370dd93e1e23f85c5003a03327bdc29506dd3dde1e783d1089137ce05e817a96d72dac23d8df29ee70dbc96a81e30b893c561c68f149edf31f423d8af48e8b1d146444f6b88a23d9e2248f63808252c27adc04707e53d4600c81409e9b09b46154f458bce3cfe229844900da4c02799c1df071a00ac96482189e5f02fc2c4817a9e2b086c77cc2b706dd3bc60548ee7893254fa755c6651d553b860f186549d9f011491a4ec78ae2556a759c5c51d5e073418b4eaf8eb6)) (q (ReplayFast.packedGroup 6 0x4c2207dc0fb02291dbe0cf961a8e331c643b74cd7870a335a958c5652561586e0d1821aac3317a43414b158cae00aa580cb15160209b457e4b1584e209a458a53ef8bca4fbc34156178bbe178c16a56158e9a2cd2b09cffb20a6039483042bf871a0afab08d001210a11a4835560f822a55fa533c5ad14cd583633983f29597029c565560b87de00342e256098b6216fc341541b8bd2506a77ac5a91de90b460eb82d0ac070b24b0142d189da0b442755577aaee1a0a7b9c38d1ee5437686e92769eb7179c7ad42db86b60d4416d560780da487a77cc0a9014a2b4a161c2c31df158161b1835505b558060538b00abfb57f4b00560383ae0b2c2785601983e09a460555ff8952319aafec27104da30129ddd05302aa46ba7a8c0111ea11c8639093ba8b8317042d7874096af15dc5ab4c3f82c630fc0c455fb8aee4da43e155f98e26279aafbc5e504c219ea17ac36f05ea096296dc39d25b557d62f6873ca2eb1e543c89174a2d717b43a14c4d89fa45aa61fc0fd06dd0c8e6268c3f0646317a07ec30b01f957ce8008155216d40c638a810d2061227e033889e935700244d555f18012001c06555ef8cf21ca43e055ed8f2248a207ec0fd2bd71c0414d54c38b0e0304a6155e98aee4bda9b7c37d26dd093e127831ea6df15ac9b74ad982be058456c55e78aee13aaaf2c5e50e85578e01e95e1a962476aaefc0a728f211eaaeec075260d160e1cf8582abb702f44154df3874637caaecc2890e0e279aaebd30f27b957562c893eaaba74a9caa287c0aba351bc01e80130231573e1cf858b024a056e0ad8178ab9b1d8409e55cb871656061d39580ab930a2c4f355c787164d52ae2c373056123a64749366ab871d1c3d055bf8eb2132c28755bd8eb21d74a9c55bb844e0baaac7c4cd02060d9c2af538d8c2a4e32ab8c4a501e15536968874d25b7208c42b92daaa5b07741bd87f4a5b70a2c19292daa9871a4c9ee536786fe1eea976c5b527ed48e63a681252a59476619282b09edf1d843d24d13a4723cba31cc3910c71322600d80152ae1305e1c8836e95eb17a433d49e786fa305cace44d58036005406440cd8032004c06642ef864a0bba1a5d2ed0b490ace1be810729861692156c37d2b3a4bb4aa642378e06133414d41fb846e344c0c782ad18be32244f382ad18be1eb41d881fb0722077c0b1836f0512064c61f8af506fa057c2c3834b18fa3dbc2b780a708aa12644098819102e228444588511dce11b432b93670436324c0d3810d09aa0aca1a5c27b06950ab60c98c3f15ea0df40fd91d9194a3dbc13c832f020e1eb41d8839103be058c1b7828906fa206440b888b10a20ab40d3821b043231f432b809b0ade563a8ecc1fb04f21eb41d8839103be058c1b78289032630fc57a837d02be0f149aa8107064231f47b78c93191215bc05384550932204c40c88170b0e2284445885108da13541584d13831e344c653823723b207ec57a8571032630fc1be81070b4a206440b888b10a20e2413c83b103be0f141908337189a322414582ad0562069c3da821901363b9c63e55af85320c5a871c7a921c61eaaad2c019001602baa66c019015d528619282ac890709bc24145838b065332119c2330f9d08de11b818ea6f70acc0d3821aa5f71c344584237846e06526ffc7610f510ade10f81e30d4908de97d8ca7056e08dc6264c2b87560cf41e24237832630fc1458c2b07462bd41be815f075607ec1c48c7d1ede041c19280a71026206440b82b9101e214415887070f861f042a18677194637fc2558237046203b215bd2fb194e0eac0fd838926f6560465281fb056e19dcaa485772941560619b83c4a6f730ac0fd827f194609940c98c3f15ea0df463e8f6f014e12ac9bd53558aee560297dcc2b03f60e2497d8c4d26aa064c61f828b15ea15c41d1837d02be07ec08385a5064a204c40c88170572222c42881db05620ab43da81a70432026cac78c7ca6ab4d540fd52fba5f60cdc8ec52fba5f607ea9eec4550932122a60bc10d27b91326271811683f707ec60b434b8fc2328a15ac4c90ee107ee0ca8af52b5e07ec0c995bd069630fc1c5931307020294ad2881710a22064445832118fa15bc08382b52b1d56d62b78ee6856b195c0fa87c10e0e0ad21a5d5af2b7a02cc0fd8193187e0e2c13e80a50702064cad295b5069656eaadac38b26260c8413e80a50702064c40b88512b6a0d3408395beab83195caa455bf856242bc38381172b6f15dc3e155b590322104409838102be56dcada82b8ab7b02941c08ca318fa3dbc2b786611032222cac754af87161f0a0fdc1fb031d359e30585c49ab70d4c18c4b578e561efa4d5c007019907ee0fd819490b70ebca5741fb982e2bd4ad780b303f630ac1c08b570716064c13481dd2b6e56f46ad81091356359c42d8818ab7b064c1c58b5704d20774addc1072b6d56e6145881b135556de1c08169215e206408b885b908215dcaaa81fc83f70f0c1c0815f2b5e0e2c5ab83ab03260f141328c3f18563dbc0ee83a303f50a7e428885a83f7204c40c82b910820a7c0fe81fb0cae0a84aa480b30aee045c85855b5854207eaad9c6870dcd56c605f8e3c83df07bc15c429f869a0a7c0fd5485a90a42d2ad7cca7182e2bd47638819111632247788c7ca5f74d5497d55a78bd2569aad6c04519fd56ae14c872126b1) (q (ReplayFast.packedGroup 6 0x1724059828f00ce216423e85fb0c4a22dc45a92f50902444c71694848903019c89f8009010911f624890f3090217e423e428f80ce21643a94035807212d4a5b80b3047614fc36986a7006a0a3c3a9804107de17ac37b85c7225e447c87b87870bf24f8ca2d4753883e10a488946f78b9252dc20f90f30bf6516c35088b50f22188a147c41f213d00d605984b509221a9c14785cf090217ec02e8625214a22dc0fa882d006912062e790f721e607d42fc923f00690a3e25a86a7051e43dc85290e700ba075c2e69118851f1a9c2e4848121e6427c02ec05d051d12062e484b50d4e17e42409097007e189445a938526fe21fc84a44818bf2172425a86a700be0a3c23ed0d9007e50349bf887f21890a3e11581d2807312d4a5b80b3047614fc36986a7051e199c37b87530bf200e484b90e700be17243c88621116a11f49c290df10fe01049bf90c288fb22dc45a92f5270a0ff427b887f282638b486190ed11b242aa01cc5f9016612442e78625116e22d497a882d270a00d40fa8e97214a017ca2e83fd08fa120441c8039295a542c622483980d6216488c403599b22c0c66d81a9270232dc22a856f06fa00d49a8846c8ea7199c88f90e103ea303237bc06b083e10a497f91128ccf01ac90f453f8db63fe422bc4b501150a3e0358255267d08ee05986d70da61b6c25a86a7136620e488090ef220610cc343823b21fa528c03b814f218d08ee2fd80571cae22d435094a9270a22dc2e481d3033212441e49353118a16041cd88c10b9203049e581dd04762124422853f08aa115c33388b10f6a0a3c3a986f6907326cc36984b5220a108441c80b306923034134883b21ee43c40fa81d721b120ee10086a1116a1e444784839896a1b4c36b80b3220a10844d9912d21ea303413481f50402439441c883b03ae4bd44419117118a174c28f9442a20b02cc36b84b5220a52cc30894a3080e0044003858d266e10cc74a8e930856445c1f683ef09ce54f62f5963aa96710cc88e5105936602cc36b86d3096a1a9c882539d911a20746f0510581b6441488f927d2149441606d910524fa528c03b814f2129441606d90f3223a427c02b85c903a60894134826d019e062c66449b381661b6c25a930b136643f406d8fe9213d26ce36d86d30dae02cc353939d0bf2108ca5991030b92189445a93852a7a26cc27b8059282621fc0aa9105218e42bc1818075267954f60ac90f8a96712d436d86d30dae02cc353939d084617e402c84910d0e036ca5985c90c4a22d49c2945d13664f2c13881f504d254f484b834903ae4272a9ec4b504aa033c0c58d16a9673fa485253cb8b02336458184550ade4f740af8891102a222442e82e708da130ca36539da2023fa406d90a28dff02cc36b86d30db612d4353858f1ff2400c80285c90316166c3c895fd044a3d4437f8ff69ea317ec31188b50d4238941008ff124fa3ffa37fc7911c5e058c98586131ffe17e420f93fb116a4e1443f8ff502fe3fc402f83fd282613dc80481d906261a5c3b88f5108b61bfa9cdc3392625105e2e68417279549be26b85d70e3542462fd8626a11b0b249e641d38bf6074a832c58b07464cbc34988272a851fc632087f10c1218f2827c38f0aea54f2826c02d0ba652b270ac2cb1c29411e3b0813a919b083467248c58c0a4e72418c4690066231446644bf8c6a022c251c7f12c8e17842ee86330bc616ac2e3879d0f3218243b987d3209a41942518831208e12fc34d9644a08f1aac34d904e90631aac34d9090897f00e426b82a72c7e12fa251c6090f321e742e385ab0bc618cc2f084a32c8e1fc42ee87d30ee64134832905d208e41cc36286c3054e4154835908d1062234c29685a2a11b06a40f694b2a0cb10ac0ac86ab0d3649ba826d04d08560564936504da0ca4234826906f09ae0a9c01c85a3273606b2934d2690856417a0d7c039035d1fc6251863518aa5924b2385dd0c6a1e6463a87bf0aea1fc463756498fa6591e3cc86350c66177425196492c8e1f5c630564996ae1efc2ba8c71192a14a465156478c6632aab22d0650d56419a9afd05d082a417a824d047082a4122944c58d2a41329e2b994bb09d5128e2f085dd0c6618d43cc84a3194d12ee00984ba98f70e249af44a389461f4c3ea8ca28947128c3e98c708947128c296852518f2590c63d44a38a5a5914b23865d094612e4944564588561094b22865d2c8f3254292857309d6131c64e5645811612e48424ca78f321774b1e85e10c6618d463a8ca72c7a14b42928c991942590e2b9947e994f58f465587df194d59063308c1cac7f4e6c2d1563d87161f02b1dc573257958e63db943502f158de2d294350ff958d63058406ac6718c4224563181865362b17c37d02d958b60389356971b09fc5c642e78ade0b9a1a4c0590691335e1bb8cd6abdf0e44af7556f86fa55ba285c0770a15560e1b4802b0cae0d5c10f4b0d80ca2c328abc06f22ad187eac1861ea76b0e7c9da49438702250a91bc077246d342e1cf8d0a8e3b1d8428742bd8e661c74ab684b3057a13c2b15c38102dd58a61c9836e99af0e0466b56278c2a1dc2290c5210a522a4282cd25920b2106492e56258bd60fca9e2c07527893f8e05e8fe2ac472dac06d80d701be4002b10c0e701ca3fc2b0fc011000e02b2b0ec6190b89586e472850e83d307a432a530980ae) (ReplayFast.packedGroup 6 0xc747c0497592fa0ce41ac836113191c262d387f11d42178c3d887af06b20d842a4819f0e1218dc31885c508fe00740078cff057a25d47b48fb50f3a26361e2897c92eb0d641b089750f321e741e2897d262e3e024bec99f04ea25f24bac97528520cd40ac8f9c92eb3e141b58361133e4f3c137825b12e91c262d38ea10bc643c42a48557033e445c275898d0e122aa47c2802f120e03847534aa98f621ebc30485c50c761b7498b8fe4931b0fd43d785510aae3ed4304935b188a3d2a384c5570a92178c88b84eb0b4e0fd487887b10f5e15440cf87090c124d6c2e29317188a3d7a384c6570fe2155c2a485e3222e13ac750819f1f0a3fbc26b87090c0e17443578e2c8e131ec43d785c50f122a7a2e8c62f1929169e75085e3079215243d685570cfa1b8c4c693890c76404c2f986091c5a445c2758e1d0c8e447c2e885a71f6a3fbc7b084d71a2a066470f8e210e1221ba2e8c5d30ba23eca2d3c6470aa20fd42ab86090a1e17cc1e484fb26c2388c55488830e92169a70ec5570a9213ac2a883f50a1e3f947d68e1d005d447e2f18ea10cfa1b8c9c4863b0c121aac71651178f5e1eb418e94950e7538b68788fb11fc23fb401685d326c221f497a93ed1c5a3e1e7f5831d1e092636371867d0fe2178c3d887af0f5a067c31885c5133e26347c391170fa629e288bc7ad0cba269a86fc46901aa3ec48d18ec09f0f1ec486f4f0d9e060c747f2498d8d1226323f8c7f11e1a178c1ff90f106d60d847c3923d04b631c43458c209f0f178c87887b10f5e1eb40cf91128fe3178c1ff90f10f621ebc3d6819f0fe23e1c889c98318ea17143e8862d18e53e1e7be90f106d60d8491e825b184209bc63847f18bc60ffc1fa90f10aa2155c37187f11fda143ca054ea1a22e444c36e867d120e1ec4717958d1c8a178c3d8836b0f5e0d840cf8e6101ae38cc88f85c50c763e1c0078f9f19fe0cd47248e4506b2560435c8ea0a23f182488cc7c91cd1444e88b91131cb9445e223808aa227178c1fa85510a92155c72685d32226445c73291190c761824275850f1cd2387626b877909f6387288cce651c9a178c3d887af0a921eb42ab819f223239a430485c509d6507c26b8aa4a233399472690f10de6446471b951d223d44b631885c4a23f1d1c3d251198ee63994a6484db10ea234ca0f8716a22f178c3d787ad063a38dca4a873b0f3e055c72451138bc643c43d887af0a921eb40cf86d71cc21f2473486090b8a444c18e94b90f3255a439d51138f5a3994a0f8a590c6e1e2456350f1882243c4a0e81d70dfd44163d887ad0dba19ea879c22f1a6543c620890f12c0e43ca881c22d185943c687888f1082210cc0eb8fa8a1ef1dcc3c187771f12359c7d9466b8c8e1aa433550f585ca3142879d0f10822075c72650f1885223c42158e590822581a478c19f0bc623c265bc7b10c2232dc877c6db0d3543b6a0a8ef6a1cf3a8ca138ed6a1cb3d947c0878d0b3e517c45b50e18f621a9c354869b1ef9437e34d8fe0a1b300b48d550c58f621ebc1e8961ca14b196c00188b09f071ebc7a8c6170ecd3ae61e8842d0f62156c1b685510a92067c75c8f61271a17a42f68f591ebe1b0468a878b1e753ae621685cd005a1ebc3d685f70f02561c34a88b71dca4bd416480bb27da13448b58f5e9d2f1ebca534d678f5e1eb46b347f98f164dd2079c78b1f6502ee2e6842d2885027e2fd8057042e06647b4802d0b9a38e47c0809f0f16189a04fc5cd005a0f1c45b92f51f06510ca6484d11dd20124164811901e61fe405d809f1d724f947404e398b9a1ebc3d682cb0bda1d0cafa84d10ee652b4712d2eb2121359e16595f4996f1ec41b583610c2249f412c86a4988b1ebc3b3876909ee0b7c4d94b0da69238e2581c7d314b126cea1688c491e31ec43d783d11acd216602294aa8cfb1b8433e48498f62156c1b685510a923ed47d083d1271921160378b0c9077054c77b44e58846015c45a86a1270a07141fe822509ee13947cc8eb722ae3af241cc469270d19f63d887ad0cf91d4e3d894228cfb083c33e46ff8dfe39342108fa08dff10542158e508def1e043cb8f9c8d471ec435146cd9ea601947db46a38c221a922e3c7b10f5e067c1e785ef0b8914fe2e884d708c20f72205c7b108163d247c485fb28ce492c7cc86a72845102e1e887b10ab61ebc1b685510a92067c205938d0b8a17cc308853f1f623ed43c1935c8a7f1734a3386270f063fb227acfe128ce3eb2205c5e90bda102c2fd8f591ebe1b049f9440b8816536c7f244818bf217ec7a7428f851e3b1475a86cd1da90a3e9c286a128b63d7427a8f4e847717342e58fb28073181471286a3196d00d636b80b3047600d422b9002806b08ec05986d3096a1a9c29f803500720a3c7f8927d09010a3e80285c9051e120620f8ffe851f4c2c7fb822b0f223d4201cc23b01661b4c01a90050b9214fc25a86a700723ffc93e930b1fe201747fb4039847602cc3698035200a172429f86a70bf200e47f8805d00be3fdc14787910c4222d49c283fd10fe504c27b8ff520120c4c09f428f806a08ec37f4039847602cc3698035200a1724353828f08fa3fdc12a803888fb01940e9428f847600d411280398dfe033a01ac0b3047614fc36984b50d4e52dc01c803500ce2164147847d223e43dc88c85f90b9a189424088b488fb)))) (q (q (ReplayFast.packedGroup 6 0x1fda2d0c4170bc60bcc15e810501e643c40cf85a1292a1ebc3d6873b0f3e055c7c645a1820a1ec43d785490f5a155c2798fd112fa136c4ba8c99132219742e885c4882f0bcc15e8037020a03cc87885490f5a155c20b85ed09e616842fc87511fa2136c64c8c790cba51b23a8d1ab25d625fa2d0cfc71fb6118426d8c78882f0bcc2e982bd006e03cc1e490f10f621ebc3d6819f1326105c7e38461190626244c2938718fe19642e2886f0d5a17cc3508fd90fee4e5c3078f551fba1d449b1441793260bcc20b84610d7e31fa20bc5f905e6174c15e803701e60f2487887b10f5e1eb40cf8e2d1d9e168474886a908d220e47e78c831312261443792f50cb2171445b87f70c1e105c3a48fd29c5b264c17980f307ea43c47b886c1089231c2622c3c50ef5264e35382f30cae0af401b80f307ea43c43778ecf0b423f1c230844918cd16862e985f90c4a22dc97a91ab10723a42179c2bd01e643c43d887ad033e0bcc7e585e90cf61a9c1ed8fc70bf2531a1edc7b10f5e1eb488986370c5e17144d387d113450bce15e810501e60fd487887b10f5e067ca4a83db0bda3e0426c8c6b13220bca1edc2bd020a525407983f521e20f6c30e844909b231aa1edc2bd020a525407983f521e20f6c3c784db18d6264422485a10f621ebc3d6819f120e17a474a85c50c5e19ea1edc46318f2042457642bd8a92155c15e831d09d60f6a4bfc5f90d7e492a3c7cfe5120e3a8a385c7ad08d2189e3da8c8287b70af402480f307ea43c41ed878f1caa1c2c7488627089a319c2348fcb00aa03847b84627863a3f4402490f10f621ebc3d6819f0bc654743138fcb08d225d44be462780aa189a4bacc83131231e42e2870f0c623202385c31d01e63f442eb90f10f620dac3d783610f5a067c4838fcb12ea3dc438585e30f6a269c2e2860d0c0e3d4c12d8fcf045a30c24bec7ad0f6a31d2385c3f507921eb47e3844d0bf21b04635897f18ea319c312870b0cb64ad24bac0f307ea43c43d68ecf041a178c2268c7518ce1994606478f87b61e3c15e4143841a050a3c7c04912fa03cc4ba8fcb063a3f441fa90f10f5a3e3426b878f18d6326463c8c970892197431b8c94907300cc41c4975809217a402a85a70c4f0d642a883610a921eb41e2859d0ef50f6e15e831d00921ec41ac83610f5a189c230846307b6178ca8e85a1120e015433d8e851d021b4474f83c508ea3c9a2d0c5e321e21ec43d7819f1fca3a6c7678f79262e171430686071eb245547f043db88c6118418e90f112ea264c63583db011631147428ea31d2a38bc3c680590b42105a622c9071f2a39740a694151e41264e02480f307ea11349e0811492eb0c7407983f521e21eb42d382c90bd23f94548898d0899189e07987ad190626248788c6707ea1ec43d7819f0892178c2e286310fa2320215ec0f307ea43c477d862718ce525415e8c790896135c9b28f068c4f118423183499e06241c73942bd9dde03cc1fa90f106b21eb41b3819f292a0af42f685e32af23c1c2248a90857b0fd43d887af0aa2155c15e850f1e1213ec3c2899318da327c179d6330b890af617984fd057a3b7430288e51dc90bcea4a83f50f621ebc2a8855705e614444728ee50692231477f8883117a2e2a1a4c7b10f5e18242e28c4513221e6426b8f0685e7264c63685c50c12112215ec7af09ee13f476e88e51dca019415e83fb288a220c16f88bd0ee22e2c3048efe857b3bec3d887af08ea3c1430785c50ece1a6c4c186371eed03ce8788e2d0bf203cc18e8f810ee60af41a493750d2a22d471b9385007e17e488242bd81e60c7477982bd02963c5a15ec0f3063a3bcc8b081551c9903ce71685f9057a0fd4878823b1e3a03cc31388b5270a21fc78b897522c20bcc72649758aae152427590f112ea31aa78ec5570a9213ac71685f9057a0fd487883491e3a3c94635844f007e263485288cf0f1622d434a9385220b21fca588edca14b17e48f28f069e4b135c26c8e65131a3c1a78ece2d069217e48788f1d09ae3e6c732879722c24dd479292a511693c7671685570a9213ac15e83f521e231ac227916107ea15442ab8511192213f478987970f56325a716c2bd07ea43c42a885490aae3ea471684eb1fb6135c635844f22c2144478e84fd192138b615e8fa907ea43c43d787ad0bda0c74a4a8eff0e8613641658c6b1c5a113a7c0c5ed222d3ba616594950e853a8626b87b51bad38b671691611e3938b60a88f909c3b32b43ea87d3194a12d4654477ba7a21dea62fcc810fa2320a100d3850d421ec43d789830b8a185c3078f4b1f624d4c349820095531ebc30b83030ed12a4663a8c6b0e2a30da4c6c03f12fb0b249e081188eef173437987770c4222dc97a88d1017652b41ee8717214a39724bad161089d1fc61e283b518a91dee62f87758faa3192384c31727050b967aa874706c20d9c7c8831705ca313a2d3c049265111fe3bd87751fb50af63f885a70e123a8415e855107ea155c3a3850f09f64d8443e92f512ea11fc68a81551f125474779447f9d421c242a883f50fe2155c3a3850f0b4e0af42f1911709f625d49b0887d25ea43c47d98f9b08fe547426c8f0692eb1e1464f447fa09a441470e42bd8aa20fd42ab87470a1e178c3d887af0a92067c31b86310b8a11fc00e800f19fe0af44ba8f6909f62a4426c84d71dd2) (q (ReplayFast.packedGroup 6 0x9de3d6800300a21aa4132861d0cae0d641b0827719561f5c1e28c6084ef0994ad9424980a21a1c2e4803721e23e844188e8d28ce22dc45a92f50492394482684d104ee13448788e151f86532477b82c9022d09de8788f8b029a3c6413b8fc3299243b213bc31d1075092601b8fa100a21724878824904ee21b418e8ef684ef3e847e194c928de3bda124c06700d60a3a0dfc0371f4243c42a4855726ca3f0ca648ef709d62632028c03700a23ef44838e8d0cfa3db40df8e51007e035c0e1c8db1d8906fe4838e8d0cfa03847b641bbab1a3f02028c8f100a23f5c483867d1d2a3dd407081b581263962028c3d10f621ebc2a487ad0aae067c02886110b8a1a6c2f485ed1f5a3f940ce84b5036713ac26b8c990faa324a0ced30b196d0146028867d1f5a3f842fa80931cba00b47d690f103363f9418e8f811e061dcc34a419ba7da4bac3fc4093887a581a028c09300a2066c32c8f788337066c32c8fe0833743c42fa86b528ce22dc97a8659033600b40198e5d037e3a6a0cdc65921e2066c0dd85ed27da3f920cdc03f0335024e01b90f106d60d840cf8fad1f623da42f490c510923d2c12d90f7045a49146108057087a3932028c3d121e21ec42ad836d0aa215240cf8093033a13d4a3389070bd23a7c862938d00663d742058fed1c7201447f5419da1e23df42fa83f081270f443d8855b06da15442a4819f01263df47bc85e9271a1f247c24093916e4bd487880931fc2241c74f803310da4fb47c34093916e4bd487885f50d6a024c638843d0402066e72e886d04263c32049c6b50bea0f443d8836b0ab61ebc1b683590aa215240cf80930c2a4e34a9c85ed043e3f940df82131cb9024e35a88b9109607b41b583610f5a024c12d87c91ec208b461887d704ed024e1e8836b0f5e0d642a883610aae067c4dd8619291601e48629539036a4c0410f861f0262144a001c03721e21ec41b5855b0f5e0db42a883610a921eb40cf8fb71f4a0f444788fc70c4e000c7e585e90cf60124a9c90c5271a3dc42f986111ea6096c7e98fcf045a519c61088b508021a8461487550385000e31381ed1f4a00dc7db88f11f8e17341e383d121e21ec42ad836d0aa215240cf86570e163f443c580031f9e191c35485f5032e22dc45a88c125ea19a441c8e91041a1ba44cd87f70de61c347e98c4103664e32001c0371f6e23c47e3870b1fa21e2c3138fa50b9a43c43d8861100061a9c360869d1ee208341248e911ea6389441c40038c4e067c3d787b1006e3edc1e886110b8a06cc4788fc701263e343858fd10f163e94878859f116e4bd4a648efb000617ec2fb8f531fa601e44728f1b029a51bc72a40039fa23e9497a8fc70b9a0f1c2a487ad0aae13ac9f684d700060f7464c8c3d0cb64bea049c0371f6e23c47e3870b1fa21e2c31381ed1f4a173471590f10e763d4ca45807927e20b7c1818f1b1fa61bcc2fb80931f9e4ec47b886c10c4222d446b8f34812717dc37985cd078e191c3548197116e22d43e687cb11824bd445888d70cd619a40cd8003033a1d5c22e84670f72024ca56473b806e3edc4788fc70e163f443c586271f4a1cec4788fc70b9a43c484888b725ea20e4748820d1ee21b0402e93e51d911cee39d88f11f8e17ec3c585cd21e23beca6492f5116e18840cb86a711d63f3a39dc8f11f8e17ec0cc85cd078e0f4487887b10ab61ebc1b685510a92067c9c685a70b8a3f4c77d86110de653249598fce8e1700dc7db88f11f8e0f447d287b10ab61ebc1b685510a921eb40cf85ed063a4e342e28efb0be63ba47e98f8d0f061a52313cfa5006e3edc4788fc70b9a43c43d6819f0c4e3a4432c8fcb08d220e497a88b70e163f442f690c51906303c7a9865f1cad1c2e3858fa48cb31ec43d696188c4f01140dd85ed120e3f2c7e88fa50a921eb42ab84eb09ae31e460986651931184e3da8aa48ba31ec43d686d10cf516863d8836b06c21a6c068861304b1105e3b9847f0efe359c7c842bd8ee63d543c387931ebe359c7a4423b948229e431b87d114e508063d887ad15e903ce6f58dc514ba18bc2e240498f621eb42f4820f0d0500de07990f1006e3e941008ef3063a0af47d485f90476012474489071f5a1afc31288b5270a105c9f28ec0882f017c23b945c809300dc1008ef3063a3ecc02480f31f4a1eb420b8f6900aa3eb42328626882f00dc07980e51f490af601b90f10f621eb40cf85e3057a3eb41ed867a840303cc01b8fa50f621eb41008fad120e17a43418e89041e0bce0728f688403041407980371f4a43c43d887af0f5a067c32b82bd1f5217e42e486bf0c4a22d420b898318ea319c638866508ca3034744820d0dd2168410093971f6a0bcc7a545a1a1e215243d685570bda06cc2798a911f65105e15e80f307ea1122179d3850d424d8c3aa88c4857b00dc07990f10f621ebc3d6819f0bc60bcc1ed82bd1f6a18242e289a7131219744cf42f39f4a1ec43d789830b8a181c7d8847518d10af62f180f3006e3e9487887b10f5e067c1ed82f3057a1ab47d88607279e1712179c19f21e200dc2f183db0ee6404c3a6874b13663d2a15ec2bd133e44b465442bd8c6e18bc4d185c4806f0f2487887b10f5e1eb40cf82bd006e0bcc2e984170bc616842308c67190626244c293870b8a21bc2f986310c0e18243178c8118fe1ab432c8fed0e92) (ReplayFast.packedGroup 6 0x6fa0a1c143036906fe00186bf006e231c7d041b5800600dc7d08fb9007e3db49ed8f4f1c86070a0d9c4791d89065e37785a0813f00dc7d0800321e2241c02482011d1a3db4353942b25ea22dc06b8ec5013e3fa4a338fc0813f120446340518006014404f81971cba39344838201037e38bc35385f5118d065e03681b3036e06fc0da81b3036e06fc0cf87af0f620f447f086110b8a17b47f284d7032e247400141bf87a2000c3d887af033e241c2f482010b8a1a9c2f98611118e3a7a0dbc3d10f621ebc0cf8fad1f6217a430885c48367000c0d98fad120e01241798e88836717d400186b321e217340d98621116e4bd4a15886d036e1e3c18e8348836f43c42fa80030d6617340d98621116e4bd4a15806d033e4fb400081b5120e17a402490c51d023b0c73e41b5a8d63a6a0d9c3d10f5e067c3b98f810f161e047f28fef0402196430a9538832f15242ab9495063a13aa04fc05100063f5c48380491d2a03947ba40518126014432b83d10006124487887b10f5e067c72c8e611c9a1afc30884610b8a17b4732878b013e53cc45b92f50a7d027e72c85fb1c8201e49d886ef18fd014600186ad0126396472685f5013e391402888c71c5d01460018e4d21e23b3c2f680511cc9027e00180931c9a118435686870cae124413286e918fd024e01f94c480a3092429f4003806e000c0498051013e06d47dc409f8bc623c4728844707fe021c7e040518126000c028803721e21ec43d785490f5a155c0cf809f1f423ee41e385d30bc6065ca8e845d1dee13cc7e194c909b621bc0cc86130b8906662f986070c1218347e08fc51e9e191c37981990fed065e01b836106ce3e2c0cb81b30c1218343188fc51e9e0c5c3c290f4836700dc2f1805121e21ec43d7819f0b8a06cc7b683db133e1abc34d8fc08367178c01b8fa11d9e26242348e8c832f178c87887b10f5e067cac98f8b06c20d9c304860d1f8a1c247a7409f812623c40018051013e11747ed8fa90a921eb42ab84eb09ae1ed464c409f91e205647c840938006014401b90f10f620d641b087ad0b92027c0cb8fa11f621d4c0498611051e1a9c726819d0d4a12d4112877b03a60f1413b8f4a832f027c001819700a21af401b90f10a92155c0df81b31f823e2c3cb859f116e4bd44368ef7063a3f0c27584d7192a31ac1ac83610f5a1b6c0db41b38f621ebc0cf83d10126398430885c5033a1a6c2f681b2837f1ec422e81bf01263984308819d0d3606ce25a8e650a921eb42ab81b284271f5464c41bf88ba01442e4803721e239447e181bf25ea22dc3c586210bee12044318fc4832f027c30e800300a200dc878807b032e084c111845d1f8615243d68557089e13ac7504223806e3f0403d861d21e20d641b08f8b089e31c436d87f11ed9084e35e8050832f027c00180510b92065c22e82231fd61af41818f5d0bf6084a181d48b06063fb42fb821284471ec430886a50d360a3c11286a704ee43c40e98eb91e8d074e02b81d2832f027c0018051032e0a3c1e886bd21e21ec43d7819f044617b418e85c51e0a17cca63428f8f62184487742239f323fac68a87971e75065e1e8800300a243c43d887af033e088c2f985c50bda0a3c36083dd25ea065a1eed0f1116e167c164c78b0f2e3e6a147c02d21c24392111c61d00a21724878819725ea22dc31293fb0d82438430a9252836f12d462241979a2a0f7204fc003036e065c04f82231c8a05647b24223800606dc04f81970bea0144354828f04464bd416483dd82b23e247cd886d063a3bba164c00300a206dc04f86a90bea065c147822325ea0b2468a8f8885931c1c30e87ad0f1a1ed43d58cac844717d435485c921e2088a147c0510b9243c472482231c9a01442e4865721e24bd446888391c5e083476793cd0bda0a74732879709ae507c2d1409f851e065c2fa80510d52172487882c9116e22d497a86a1013e117413b83dd1c9a399441c94c91c5e0fc471b43dd88ba4bd402885c921e20f7471a8f4b1ebe20e4a648e7d1dca0fc6106908c87bb014434392f508ce11742e490f107e211fc1ee821688ff3d2c75a883900e6513473e44678b9243c41b58361044a098c10b8f4b1072216473e43f18b923d7c1f88225042d11763d787ad0bda0c7477443f19f663b5c41c8073289a3a8a1eec7ad0f6a1a4c647409fa1e2391413b809f1e8d0b2602885c921e218843b98d6700a243c416487871fde395c5548f5e85931dcc6b3861d08fd0a3e02880371f423db42fa86a90b9243c492588b725ea20e4746820d0165065e02885c9006e43c40498fa11eda0a3c7c58797032e22dc97a88d1107221b47468ef7041a0c749e68fc3053a135ca67428f80a200dc8789365037e3f0c124d2f50f1622dc0cb4087807e1a1c878836b0aa20d84333934d010e3d3c762826300d208d468e8189017e2e9a0dbc0030492024c00182490bea014435485c921e206dc7268625116a1a841478f4b04ee05647c4428f845a085a13bc5510aae3a2a0dbc0030492014435485c90cae43c44188277036e38bc70a8e65051e4bd445b9466851f0f1c2fa90f109ae4fb43bb80011cd2495444d8e40836f43c42e4883107a209942fa86a90cae0d9c2ab819f28ce22dc97a81b7008a385406d82131dae01cc04793e521ce3cda0dbd0f106d60d6410f8ddf1d46532473982c9036d))) (q (ReplayFast.packedGroup 6 0xb5c08785c721e2065c307861700a20b240ac8e651ca2398472085cb02a23adc71d88451c65065e00181430882110c1dc87ad268a014437b8e1c8287075c00140939f2201460ac8e5880931f5465540378006065c0248143012618741dc8051006e06cc3b54037832e00dc00185c70ebe32343d687d1191d00de00185c7032e183c30a80930c3a00dc24881991eae1bb410041999f7a11d47f040518006171c0cb86170c1e18540248093006e43c402881991eae1e5c7ca41998f2e3d947a48f8b22aa3e62028c0030b8e065c3ae8050832f024c02486f70286000c1dc861d268a014624885510a9232042ce8c8d092a3292024c1430092000c2f785490aae4d940284143a746000a079c6f328264ea438d40938092000c2f785490aae024c9b285a7013f13bc9d140938092000c04f8445006e3f5c7ab8f7501263ee42e383b90bde0f3c87887b10f5e15442ab8f9101e63d549cb86171fb23f7428784750f0a13ec7099345274503ce30191551fba183c7ec409f81160122043c0870005012601b8003009223347ab8e5d01c63a6a043c09f2745017622881d68093012401b80e71ef2241c0718e80809300dc72e8e45120e039471740378922000c2e385ef033e195c0a180370332012472c86bf010e017472840879c8a0dac1b090c50c2239043748e6104b6440a02ec00319ca195c1b58359006e087c87883cf0bde171c0a181990092396435f85c900ba023c2f983f5010e3904079847d0c1e089473488ad283238ea043c1430092000c2e385ef079e1ec43d793970c2e4464730405d9c8a396424887b106d61ebc1b08e3300ba390430c93971ca21ba4730825f036a43ca024c0490cae00dc0cc849123be065a026ceb51d5a0ba476c40498cae00dc0cc849100921ba402691df036a322a026c0931f8200dc0cc84910cae1ba40248c8b0006021c21c804d08f2070a043d607010d066600180370286171c2f990f10c3a23c4303860d0332271407941b588ee11d476a40f39ca239147308e410c8e11d411688cb26a500de0a180030b8e17bc87887b10f5e067c0eb88cd006e111447886071ca238bc73084650d5a11d40794037892215442a4859d00060ee49d1809f006e06ce39987aa806f06cc36180368367000c0d9849103ae013422893ff0922000c32b85c7036a183c37241b78a221daa0dac00309224e8c04f81b3119a0ee487885510a924d142ce81b7036a11947468e7d1d4e180c74241b78dee105c7ee41b59c02127c6f641b380064e8c46681d702860ee42f783cf0f62156c1b685510a92067c9c68439013e38bc72c934508ca1bdc64041438cae124400185c70bde0f3c87887b10ab60db42a88549033e01ec0a186a70366075c466862f2746114404f90c5271a038c74a8e7d1d4e4c2474241b38922000c2e381b311e2184437441b38006171c87885510aae06cc30386090c1a18bc316850f036a37446e6874b01ce3e120dac36b06c2096c61080e70d263df20d9c4910ddd066636386ad1eea181c7be414380f6124400185c703ae4e8c04f81430d5a066422886110091066630381591f31050e00184912746027c0eb81430b8e17bc1e785510a92067c0cc86310b3a00da0ccc07b0f62156c1b685510a921144862938d05ca3f720a1c4910aa215242ce86bf1946127c645409f800617bc02685490aae39fa028c5a709dd012635f86ad1fb100de3d680371c521f6c71340378f8a1f9c24e4003813e00dc478805100f6000c2488453261500de01b809f11e2014400190f10092050c35f85c903323da47a5805703a6495411286a31f610666001803721e2014404f88f10092050c35f90d925ea22dc72b8f471d72102a0a1c0e71ee90126024809f11e2014400180dd01c63b3442c8e94809300dc028800321e21ec435f85c900923d2c72b81d3116a0894350814308ca3a2476788590b523b0471a86a51f6101268788051006e000c35f90d925ea22dc72b809f11e20af42cf403780a2000c0a180371f5a118c74d80e71ef2216406e8ed0806f050c04f88f107a2014400190f10f5e067c48385e90092080432c9539218a184401b84631d2a3a7c7408e7d0b9a2c6a01bc19f013e17a4862804911e2014401b90f11f5206dc4248f691e9643dc02b92448287014403d809f11e2000c248845321e2319a04fc05100f6000c248803721e23e8404f844d02863ef4483943d1d19050e01b8fa1013e000c248805100f61134878846118cd027e02880371f4200b400190f1033e178c0a18fbd0ba611849c388731186027c0f681991f821b0c0da41998d5a515a04fc0371f42000c0a18fbd08c2014401690f10ba64e1c43786a10bc60f1c3d887af033e49349d5800f0b8a182430681991f8a3d3c7e1944905963e2a028c003006e43c43d887af033e01442f188f11f42394404f81431f7a11840da8fc101e6477c0d941b58f621ebc30385c514da1eb411d4143806e23c47d085e3000643c43d887af0f5a067c48382010ba23a347e084630476171430487c91f89027e01b805111e2027c7b680030d4e1b1c1008fbc813f014401b88f11ca244c40f68fa10bc6000c87887b1033e01247678fbd1d1a174c230883910e6230c04f86a70d5a06ea04fc7b10f5e515c7e086070db229b42e24051806e01447288fb9007e050c7468083006e027c7de806b0902) (q (ReplayFast.packedGroup 6 0x156e19994e88a7f0e943fe452982c20e94aa74277803a09da272c36b09c9148600182188a3b030c2c495d7265d13d653989371392394c543428f870e0a3a0dfc1bf0a56292a279c7d5134d0d9e3ed836689cb000c10d44bd80060dac1ac8279043512761c583c4860709e41814481870e119a211c42320d511fe1c8840b0cee57a42e0447d87224bda23ccd5b2b01119e19c83c487430e84aed445d903e3f8a20bc9a30fda267a205c3910cee1f021ffc39129fd0f7631b88de84cf099c1eac1dd0186211a1e9c4972a7d0f4633b9548854f42c485790ab054e07d43dd436d824a464a147c33322b508ee1c3829106660b5a112c2910666074e1d38314838f18dc3774187a7ba223c409401d803a074c0c34021903a191200ec225030e0f740df800f07a60f5400e80210dc6166436e81c71482157c3d6835906d6000c52c821b136a02c433280a91d3500860df822507a2008400b801d0b3a15e42c6858f149e032c4aa8a47017e0e9473b882711ea04f40939149228e11d427d87ce844b06fc52381bf0b36290448c8573002e003c00e80af010a4e8405384992be5061e0c3836d044a0f741ff8447051e08ea112c5750f5a0f4c1ea82248477061c5368a8306da1eb400b800f003a032c4b380bf04764eb473580a712610a3e1b681870aea16f42db85af002e0f4c1ea869b0816105c2a9835725d2071c97b86570cfe00c4147933501aa3a72147c6890d16276c13c828e882f1eb411d440b8f5a003c9d6823a87ff0f742db85af0c79071e00b800f1d7d061e2de85b706da1a6c2ba81bf0b3a163c0c381c714a6291c52089550d12125c1ff43f196e606321e7c27925e10db60df83f116060f741b681c787a2005c00783cf038d0fc60df83dd06da0f441e78a5307e2112a1ffc0bf230d0db62de85af0cf616f42db869b002e003c1ff823b02c64ba401484b9275a111c2058a6d12ce24c4053836d1cd5102e00793ad002e4ba43558e9d1da6035472f43ff8972111c1ff8a830fa62a321ffc5bd0b6e1a6c1ff8ac108161f5c51a440b94da005c007801d0316032c4b380af126202fc0538e6c87ff005c00783cf003a1a247308fe10d8a1f4c7be8a7921be02bc74f43dd879e0f441ee844f07e3005c007808287bb06fc4c143db8b1a143a112c16304490ee63a187aa86db02fc54143498b1a1442181c3a9271d0bee92f842924ad0bce2ba82bd8b1a1672112c58f0abd061e00b801d030d06fe0df8411044906fe20882f3037e0af413bc9a70faa26620dfc3cf07a209dc21081bf05ca1b7415e82fb24d21e541dc8349132214a44cc42fb84ee0f441e781bf05ca1b7415e83d506060d243ce879f05f6143c2a187be860710442db85af0c7d0b96210843308564a0213bc303037e0af41b6827705ca1b7429a83b9956a14a454f85772a921f8c51c427786da0d241e883cf060606fc15e85af001e0f5417d82e50dba1b8c13b862b037a1e7c3cc904926be143c2a192f72a920e441ed841520de0ee482a43dba0f6415c1dcc1f5139d0b961e883cf05ca0c8e20a841f20d909de15e836d06920bec18181bf07a20f3c1ea86dd0c561efcb1e85430a1e09dc3ce935f064614a44c843498e560d221b6c2bd0a620db455a8ab9079e0c0c0df83b9082a107c83686dd0dae41bc83887b50f9241cc3cc907487730f441e79069085241e436e86d720f641f43da87c920fe1e64840436d857a14c43e88ab886cf1f545634349879e0f54af3434195321f7c54a430388220bca17dc521154e147454a42f3837e12f415ec3cf07a21bfc0df82bd082a1084725823a85cb41a4164c42920f10af60df83cf07a21bfc15e8e4f04750af60df83cf07a21bfcacc823a851f2a0c3f08a2484770f4c1ea823a84ef0f441ea871c8477166c2cc855e837f06fc1e883cf04750926216942e847708ec834841b20d508ee212841520ed06fe21581be844b005c007808484470e1c9cd4201817e39da0e9c3d1002e003c1e784b5038f020c22541c3814e500a0dfc3d1079e10c4210927e837726940dac7d712f5066601d8faa830750ac2138182832f17dc21485cd0f020d020a1c2fb27290486324864d04bd043e2d485b30cfd027e085810715e1021e61e810915c90176020886a80a313b4a9484ee806f15d4a574003800600dc26893a2806f014401b80871f1a000c2e3855106c20d9c2ab805d1f8e23c4304860d0a1e0c5c0a881571e36056477d81211ca901760288037010e3e3402e831d02ae3bea02ec051006e021c7c680030b8e17cc8788fd129b600dc02890f10006171c1dc829d013e3f442e58359010e0d9c16b861d1f1a22dc45a88d1270a1c6c3798fd30c2a185c7db8f530d9a05440e388c51e360b7c27b812100b903ce71087d71b71027e01b80510006171c1dc80f31f1a0b2c7e8878b0ef2027a079c7850f2e027e7e986091f8d02763ae850e81271f54656405180060ee402893a30e66075c07980030772014418e82cb03ae110c3ca8eef02aa3922028c00300a217bc2d385490aae027a028c00300a2027422184410126000c028809d08820b243d580f38f5a3872028c0030b8e17cc1dc829d21e213440a18443088210d40288e491f223e6c7c5878b0b9601640798f9d0c1e185c7cc8f49119e491445a8f65270a139443f8f1280a3000c0a184350882110c1ac83b906ce) (ReplayFast.packedGroup 6 0x290a113c18d0b7e16c40d1819f096a19fc10c8227077a0a9496a42a983460694154435f82e6068c00a81a50036032c53e82a9817e3cbc7549628846706440b9801f001a044c4bb85750f5a16fc2d881a3002a06940cf801b161208cc491810b0a5a147c48a89270b1a032c386859d031a3aa425a838b16e619fc14fc36f077a0862119d5c70319064600f800d0226064447e8231124615d42c7818b122216742968915096a1f844964191803e00340898977046624f44bb801f001a044c190819103161cf419081a5065a281c51393150a3e28aa119cb090466041c85880a5014e255c4db818b2a56287c3f08a68846708cc118c5750b62003439584ef046213c42a683ef048b12d42ce423396120df43d681a3034a067c11980a5014e255c4db8a5f02c60e44ace836f043220540c5839304ca219c1db8a1e8467003400a80831612091449e81071fe6053c8548e710aea1eb42c7818102fe167496a9093096a0e4406d8232848b041c0068015010a3fcc04089808467041c43b90ae846316fc2d8935516ae0e4433f4227801a068c0cf801b031a02bc1e1821883e700dc0c641f18e564af20c8c57516ae1cac27887ab09de0914a5d41858e4225dc1af801f001a1c8408982a5030a064448881f125aa1eb449c87d50fa624ac496818b2626135447e8909017a3af20f8c28b0342005400f819f07260eac1d4813b11fa24240b0812525a2464c8f591dd10420aa41de87f5044e47c20c8c18506be007c006872102260e541b9828b001a067c00d87e10fae1f8c4968939125654ac9aa8575016a240c49187c302161c1c775919f21620ac40f8829e830b041c00f800d0e42044c1af81a3054a0694777836f072606848d6819f233e0df40af828b0b72170c0c8823103e60ab43db87d51026205c40f82b910a24b441588707030a25744b1963b0ee21e920c2c1a1030a46b2118c35f003e00343908113020e067c8cf81a1235a068c15281a51dde0dbc0c8839306fa057c145935506da1c1c3e185610aea1694409881f11de214c15c92d1046606161d583b1030a2754118913884670e4c0d091ad002a007c09d894d12c6464c1d4857d05d208cc4a2436d86fa041c14582b113ce2134513881f07564b444ae41f3802a007c51d83ab02760db44b6419187260df4083828b0346067c3eb87e30322204c42688650b4a05a4ae283b70ac2026c383826503e61f0c10c89ca83231f5c1d9839306fa041c0af828b103e0ae49688749102e205442888672b8a0edc38382270ea21f0c2ba81910762277a3a8c96d0762278a3a4c5a52b3a15bc53a935514bd1cf6192832913d50d7e192872112ed0a960068015003e058c390811306be04ec39e82a5128e049478881571db50a9600f801502c60d7c09d82a51e22052c77642a58342067c3a482a51e160b8c79447499dc60b8c76d473d803e00540b1835f027600343908113121a27a4083873b9dda054476d470b824a3c421afc35f02c6068400a801f034a1c2a390c00d003e06940cf82d505a61ccc08a471b938e26b438889ca8e1b247c05f88fc8e170c54ae683168e130d4418a42ef85160bba382c5470ca9125e24b950682932dacb119621203603848504147828e40ec8ff81532329051e0a3902b029a46ea0a3c149028e41822e8c25f0ba2096237fc32320d11bde2d0867d0c0e1122379c011000e02ba374c2912a751b362b4885c830f061c23d46c78b02126c1fb848c8d87115424c880f11162014075846d090e01ec1eb883c8d83133409785128d7f4cb4005937e8aff15fc7f144eb89de4f5427546bd8aea16342ce8b570e5658eca3f952100963dfa35ac38f0f851aceb18932e8d5f1f4c3f08c648d5b3184047c7d71955003e0478043001d1aa61c886392bde4bdc33885a08d47183c97b864902391a7603984088cfb192430885a08cd703a4956816e8cd318dc3d04667817e115424c828c8cb716348ac44dd8b1a131c04e400f801e137232cc00f2c15191e0078f728527003c1494627801e57ea312c00f0e4104b6007812c8c3f003cade4613801e50ca2f7c00f0e0917b60078fa68bc7003c7e645d1801e23ea20ec00f0839173600795388b93003c75945c7801e39d22e2c00f1d5d1706007956a8b7b003cab145b7801e4e922d7c00f272d168e0079368823b003c08e45a1801e1712011c00f0045156e98d85b308b513d619a934289e701041f644a3a1d20c640e841b78aa2155c74b81b683f31ebc2a487ad0aae1cf434285eb09d907de00181f71e5a3a040fc8f7888ff18341764417996602fc5ca43dd855639ca0fbc00307ba07dc7a043dd83ea07cc74d436780060dac1ac821910f613920fbc1f71cf10d061a086930d1234ea1a0cd310d1638420b5c10902d50b2e3208609094618f2043c09f010d09de13b8c930a46324213bc52b0a3e326a02dc00f00b6028200ec00b27ad003e00e800f0329060e2e68182801f003c1a041bf874e156a00bc3332685003e0df801d1332005c13f83890b5e003c13b8339037a13cc33b93b284ef005c13f8389003a4b220dfc01d13320d9c00b827f003a003c33b963d08fe0e249d982cb2591005e00e899904ee0d0400b800f082e571c04183dd037d105e00e827707162664299852b153e13d42bb9554868300744cc8417003a266413b95c70a560d02153c107054d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f41de92d50a96552433f86e104fa135443c4227833e26520f7c37d08f5069600f81a3833e26543f1897a833f07bc0cf81a5146e068c3ec8a30834b068c584819f0b7216c400a801b0316089c31d89a1127a262c06580bf22e9068e58487ad001a068c00a81a5054208cc0c5838b16e6064498984d50dc20ef4041887906dd0a865848227046707bc4bd4227878606420fbc9e11be625a20f7c19f0fba26820d0c3ad063d067e827804c8323068c0cf838b0432007a0bec1630f5a089a08dc4a9096229a2086c57f017a3f9a064d5470b3902d611086e1043102b635286e4805f02940b4401f803e02b41d4897304d225c200fc0ad07560e9c017801f06a206940cf833905aa0b4c064872d016a0ea41c98971127a25cc4d281dd02c2162c1c1812526da47c405e82e081930054982401f8b8602b41d385b90ed202d41d483ab0726068400a801f0276032449e858b12e626843a6812523de08ac116817c819324f44d0874d024a47ea05ac0ad074e25e2017c02f0ea201343b7802f815a0eac49e802f015a0ea405a810d135102d600f80ad074e00541d5813b0752006c06480b512e202f41349424816b02d405683a9002a006c1d580c9074e003400f819f135e286c4f481dd04d2571c1bd80bd0a52454408c82a1226d02d600f80ad074e00541d5813b0752006c06483930b72170c3b480b5135e28644f48269017a0cbc1dd9168816b068405e811b04d202d44d6411ba2c645c41749142821b0e9c1d489d313a205841d58015003e04ec092810d10425642086c3a70752274c192828b06f60e4c42787f5055e0eec8f840b5aa9a271a017c0ad07520e9c1d58393016a00bc4e58a0312da286c0fb89e2805f1f54017804d015a0ea41d383ab0726270c4b18a1513be07dc4fd40b5805e013405683a9074e0eac1c995c7016a270c50a89df13f624ac56c8a9314ca0a2c0ee837b10364e4a05ac02f001a006c05680b52b8e0ea41d383ab0726064400f800d023615f4086894713a2398c4f7410d86f604344ab895d1296251447e939305160774a4f410d86f60584086892313ba283c52f81dd2b7104360b0837b033e07bc4e98a0b121a07749c980ab021a204c15190aa83df05841bd819f051607dc48489d72b3a04340558813215607bc8574191815a0ea41d589ad127e26a44df890329225672017c707005e00dc0c889c70fb6270a0c8c02f015a0e9c1d483ab072606444ff8969143227840fbc161051654b44108df283231c1c01b83510fb61c1c4fd87132b6e2a4a017c0ad0e36582401782ad0fa61f64561402f87560e9c1d48393032207dc38787070b7e16e42d885c30cb251fc0178a0312da286c4f18aaf06f605842c581dd276a1a4c544402f8b8616e43b482a70cca00bc1b68a190eaa2aaa0c8c70f0ae606420fbc1f7096a064611987d5032107de2e185b90ed207dc1538665005e0db450c875515561f5415e823286db1c443a689e8854f1c344f741f79586280c4b68a1b13c60dec0b0858b05161d340ee886111ee117c3e741918fb62b0a056c36d08ce0a9c3bb800d0036064405681f70cae1de41ee87d113fd0f760cf877f014a4d3c1ee8e788eff1f4449947798f5a280c49c80a5020e39ca1b6c2a70f5a0db43bbc2a708ce01343d689a50edf1f544ca475386b20f12233c2a70f5a26943a882a706b2119a3a8c7d113410db64e587d1138d0a9e00681a3002a069400d82a707160db41b7470d8e2229ba153c70d077e25c41c38371001a006c48089a50ae202b4aad9471103a23b4480857112ee003400f819f02260a9a386c1a3034a1c341b7470f8e1e2b0c501871315411c3e3a889f50e1e27fa3a8c7110e2a2a6a39ec00d002a020a386c00d002a006c1b6c0ad01410d7e0d181a507121dbc58a836e855b27f455d8711157908ce55989fb0e222ada113c3ab07164b520e9c389001a068c0cf801b04fe4f7a0c8c00d003e044a0c2c173031901364bb804d044e06440c28321066e24044d2898f046625e20c2c5b10b8606443a1801f001a044c48089a5131e041c006801501061c5481881592381013600f800d044e044c0c5819106be24f400f801503160ab409e804d06da0f0c1e081d3030a1cf21b6c0150316013400f82ad027a1c34ac0836d07260eec0c2890d1436284c2b896368e1b003400a8085077e074c386873d94261494504436d8b7e16e42d8800d002a170c00d80af0cb20284a4a92d4809b007c00a818b055a04f42df85b9034200342e1801b0196020c39e83bb077e0f0c19b8c890ee21a943a4836d024a02bc05092d5009a3c3c06d8e3a8e9312d47c9473d801a005400f818b027a020c0e985b90b861dc4a93873c83a706840d281d28e7b0db4386c125064a13c68c98155206d0db650d87d3142d0d7e00f8015055a04f4006801b128e27e409380cb13e202fc899815501064032156c5730b1a131c1af859d055a13b21afc58d002a007ca9090470cb50ab62dc80152661089e113897a85531d5417742a58e0e0ac2113c191044d08ce14582ac846315cc2ce42278fae26920c8c977001a007c089819102e608c41198227020e1eb40d181a516120a94738818d07160dbc1d383bb030a283a152c0a714bd089e1be810d161205cc2ba87ad28e614b428f8813103e06341c58b7306be16342ce822702e6005400d80cb0552) (ReplayFast.packedGroup 6 0x249238dc0bf090d1c4e497870f894a070a386c5ab08b5140e2ad800907dd0f261bb832d2596169207cc0f9096a140c1e4849114d6070c49745038fc20f2207cc0f90e1e23fc281870f0e1a24ea387c50307920ecc07c870f12de15d4197470f8b1e19642c785030b3a15cc53b871b15450cbe197859c8a071f5c1e4446b85224c521e4c46b01f20f243878503031625ba281c503031603e4389895f0ae616742b8815f079a0f2c2bc88a1102622bc4ac471381f215c40af83cd0796226440988a10e23161c4ad470f879228f451189130b0e0f1c1e683cb02be15c4450888714421264053846c879311ac1e480f9129e1c362c786598aea16721e4c0f9078e2dcc0c5865712b60f24a95894112b202a424c846f111a20746f088fe8793062c07c895b12ca12840c580f912ca15d41e483cb0b0e1a242428891102a1f644b58ce92b8e25244af959d11fd11ae07c8491096a11ac32c8b730cae062c4ac895b0b0e140c356c15f0d5919661e483cb1442288c51985870d12121444886590ade244a32cc65902be244a235c3c707920f2c3868a3d1442288c2358a328e1b0f341e483cb0e1a1c3c53b8a6b0b0e1a2448d848502be15c48c5470f83160f1c1e483cb12de2594235c56d0cba1a242c3846b27861212386ca8b0fa62a02281c0f9091f062c47f41c3878e0f2c909856f0385121e1e483cb0b124c4479740f981f2162c1e483cb090e12443888a5a890f123c2ba80f90b3a1634243851f14c5121e24785750b3a163407c83a514b63cbc411880314c6298424395c70a4e29c2243c58b079a0f245318a2114c2049c29387e10a0629c45358747001903e6247857501f212d42ce858d090e02fc53f858b074a049c389856f1241121e2c581611cee20844128659100a15bc49083c90796126424340f98b160f241e5870d0e9e1c3c07c474f817e03e607c8a808e43540c23640f98b16123c2ba8161078e0f341e587e10fb2288c542803719d2571c38389f314f6042c2b380f88d5b0f341e5856f014e5422247c48f0e4212442c586ac8e431c843a781270b160e942478161079a29fc53186f706bd1d46036946a8e9f123c2c583a50d5e1c4a39ec3a50b161c4a390c58d0b3a15842a282bd091e1c842c581610e7a1f4454e473d879a0f2c4508813113214bc49a47218b1a123c0b083cd0796162c4508541102620a49b687210ec2144c08f95908e43243c44c8a108e2705841e683cb0a8220a40bc448f891e2ac42c687130b3a0af45518a7712761c6e0848561078e0f2c05382e71032222c236849915151c4e1e483cb09222a2c2c48711817e1c3e2438895105239da247c1270b0a0f341e483cb074a1ff44128823100a200c28187c9151602fc247470d8e1a12642508a6a8e1b296c2558a808def20a479746c186ee344a0bdc161079a0f2c2a08829103a05ec06c816e8d5b1ab4357c5710ada246a356c161079a0f2c2a088a3103a20143568a5b115e2482356c3c9079602fc24346a98d52030405e8bf28d5334cc05f8bb08d4715fc0c4404583be0d4c14b821b05ea0114011467d814e3f8c05e826f1fcd19661e583cd10b9106622a817b10422094444880f100a11b40758419090d18ee2ba87c68c4f2d043e98b448c4b1e7c3048305286d045602194cd0229188e36e92e28c3f077413495528c270ce4ae381168bdf13fc27d91fc8bc7064c6a845cd86b64b5a2e4d1fd09f648022e3c5c7020e042c5a545c7964e04246a645c58d5e1ab22e1c5e50c9607da1c1c5cf0c4500360068382801f003400745c1801a19f22dfc00d0ded16f600686a28b73003435445b1801a189a2d1c00d0c4904b6006812c8b43003430f41a3801a068a2bfc00d0bdd14a600685cc840f003410344e5801a171a26ac00d0b8912c600685c087ab00342de430f801a22ca142c00d0b450476006811c83ef00342d04023801a008a0e9c30f0f8506ee34983d4836b052c0ab91f0809b052c0aa9034803f1634980400d801a26940da804d003e074c0fb404d809a0a1413e81ba850b00340fbc9a50fa62672026c1f7050a0f0c1e084b103f601344ce87d9134112c60fb800d09610a1614281f783ee09fc0dd44b18faa1f7c55e41f7801a26943b7828107860f040c5804d0fa2271c0fb8fbb126509162b98244809b1c8402641bb801a06ea24fc3b10029119e015836e88bf522cb0d43dd8dda1924377429383620a4a186c30d060e0dba1c9c6072a3d0e0e2bb872b16ae19cc33687c30f420d4c31693590b410db625f959e86bf15b422a8540865f163c0c64323898e55d217ac27b25a50506005800702810ba63f28c6085c30eb41b182990ba1068e19a81a2834b127c0d2416b8ad605aa11cc16304710b4e21083228493109c12442bd8ae60af20f8c57703e10b0e2c886c0855f0e24a1c4017874e005a156c0430e7d06be2ed81ae821b0d7408642a786b21392151c43d296d0a860018f2c84670b1408b4227875a0bd2103c3ad0b91068e1d68612833f0cac3a741918006081a0bec3831d55046e00182c2821b0dac2f140b18fbe32a200dc9bb063500563d68c16801b067c3d6800d002a006c1c880b125aa058c4a8835f03a60994113827913b2046c4c3893d1202029c08640b183460ef458481908037003400d80b102f9069613480c1256105f63d685bf0b62069439e81a30716)) (q (ReplayFast.packedGroup 6 0x37f242fd1270f9244aa26dd129222a136c85b41a1839a0682426c32d020e490a41cc84d1072217c3ee8e22907321340d381950aea413c42f8dfb1c2235ac5b780a7242615bc40c888b1dce195c97b839110720e641e4485f8fc2213242ec39126a90ede1cc904f1ab22d541bb83c9020e0cb42b583b71be2219c39588152a5e1fdc0b44859817e162410086892bad21366df8da7032a069c59f8daf109a1f646e0484d8ade029c2ba904f1a8e07bc40c888b1dce195c33092f707223342425c37706e62cb2424c0c106fa061a0fec0a90cc207f2423c6790ce207da422cc1504e2317241dc6170ee120e641d8838907b4b7c14d474d98961d3464f430986121c04ac5483b84e209cc6df483999a209d467e48318de64e9a3ddc0a71bf9082eb0a8b7081471eec05141ff83fe082c1b748039bfa1d346c247f9a92222ba3fbc7f70152029c58347f799ce02945aa41a7834e32823e2d3c31dcd1e4e24c80bf0f251de605387c48b631ebc9a34419817e126420c41a78fae069a07cc0f91161069e62e81a70b6211bc57981a7115e204c0c58779103e08043e88e128ef31f445fe45b18fa237f20d3c46f0fee2bcc2b885b10446069c0c58d5917ce1694409881f0402379a0d3c7f708de2bcc2d888af1026062c40f81a70402321a0d3c8af1032222c0d38b9f1de22fc20d3c223177e22bc40c888b014e09f42b88389055e077c0e1832117920a2c15981a704362fc432b8ee68b6315c42d88d2903162f9c05e8e77104220542d288990f6e1de46ac8df1020a0e2434683390e6654422d8c8af1026207c0c585b10ff1070e1c481c28ff322bc409888f175e530c5f847f78fa632723fac589017e061a3f8c107021235922b4c5690e2a4d9a3f6c1dd04d207f23f3c4b5038d05f613481dd02f91f3604095708f970e7409281092c711f1695785968f7702f405f8d308f7339dc8d080ea8f273f9c73b478f88921e1e30a8f3e8aff0a5c2bf423b84f208ea3bccec7115e339a357c6991e7d1ab63ed8c9e8d1b09fc24045b19be60804698446f88de326a2b2c1251b29123e5fe874d1791121e6148269182911be3ea8ca087ff06fc9e28016808b14a402243cd9042208c3fa88572b75030e2c4868d01864cbc9878496879715f424a83c788aa4cbc061869329b10d3e96d936c84770ce49df41c384fe560207cc23b01f21abc0e18565069e0ffc40e85a51402229c243434f8a66070a11dc0f90386123c3ea81c283e30e2c2d8417b8e6608ea07cc3c703861de40bd81f10faa1f7c55f83ff103a1abc0af83cb079a070c2b2857d10be55bc502838706721ccc11189e5074603e44e6838103ba05b4743834e81f30ffc40e81c30d5e55bc502838701f209fc96443c7878e20741ffc6af038615940af83cd079615f42a043c783e2571c35781c30ef21f7c54b8a611bc2270492781ef13ed07c63c386af038615940af83cd079615f43ea83c7114228f440981f108de1abc2bb83ff144237844d841f18d5e070c2b283cb079a057c45088130d5a1abc0e18565114e07c44f681052c5d1ab635681c28f1b0a6473d47878fc6070a3c2cb57001a19cc33687838eba1d640fb47798a56070a3bbc65716ad1cf614583272bf11c6e33c87c68d5f1abc0e147138b2212c40c4471183c6078495046af8a6624d429589250fc61f5448995c712750f1e3f183c68d5b14ac514451ba0d645f406d9258891f14cc56244878a5614cc54e446f945a146c51443c78fbe28ca0e1c0f9132d05ee3ea8aa281f3070c268817b01f211bc24341c3838605ec07c87768387070c1e3817b01f21ab4247846f14911ab60bd80f90ef22952247d5c701f2062c247857114ae25bc1d28712891f057c0bd80f9091e25842928952891f05ec1e683cb0b16217441083a51e5e1ff453f41c382f6070c51680f90a4a28721e3c52702f603e452687730ef105ee0e180f902f6287451084a502f6070c510891303860f1c2c38a22878f15bc1e3417b8e7a163407c848f092216742b0857503161ab4252895314ae162c1d2838502f51ab62528916891f1cf40c5848e878f0f1c1e683cb02be029c390448f8d5a1abc1e383cd0796123c0af80a708da221c44688a1103a162c2cb896e8d5b2dcc32b87110d5a123e24783a50e351cf607c8a3f0e7a131c2968a608e7b062c4ac873d024a283408f858d0a26144430a87610ec629c43ec87d114d629dc1ea8b728e7b062c4ac80f9147e14b429a8a6114e2571c39e86af8d5e24ec2b78a7683871f740e1477f8b1a4faa3bbc9290a4a245a3a7c71f09c91c4e3bf849b1515070e0e18a71038603e451f871314c614b43eb8a6114ee1af62b984c7209e1af439584ea8e27070c07c8525147d102620384090b52001c1f7449387de590a243c51f149911be2968525151d070e0e1846f0eee1d3c07c87dd0e1e29544b58a850926121a387c5730b3a15343958b57194e499c277446f8e9e15cca7b41c38eee1d3c24887132a56229c3ee8399078e070c49a890512162d5c19680a90cae0dd4aa0846e890f0e64243870f0e371c6c49047118b161c42243c953148a0e6405f8499090d1dfe4b7871b15151de6292853515591c4e07c87e10e2629423bbc0f90fae295c387893a8edf0fb41f58007278d1d3e1d980f90e9e14b448b81c309220cbc2ba87d714ad1d3e07c8a490e1e) (q (ReplayFast.packedGroup 6 0xe240d889ab00b64ebc0de860703920ada0dec2150362033c4d5805b01a2164c1c4893d275e4d2c2c8866f0af60a3c22686d3043e4ecc0f181bd0b521a92226c0d11262183c226457b8b2608541c482130362033c02d89ab275e24f433780d1269616440668969089a1b4c10f85b700e6145228cc57b2a0d113606886ef126219d4308851912961132337c4b724fa145430789310cdd239e14c831e836306c4303944100b6257c10a83890d4a078c10d821f2b5a239c10a83ab2431239e15383891e2a0f120d8c593128a016c10982150b2603444b481b112da53e447386d3043a458428a48e787124b24045818f077616447b3818884934ddc28a41b18b26063c02d92ed01a206c436986750cee17040a48451095a21ec12441b1842a0eac2c88189026a0064109859300b60e24964833d12be034415386ef1e2a12dc0f185b70d4a06c430888e7043925b6151896b8c2224c24b4d2dd0c1e4fda4b3c3a70b61259682b80d521f9258e2958e1e81631f6c058405b842a09fc06840458396011402d836e91ef073447b42cf84f2077c1c482ce92c3055c815495f805602344aec6571fbd011614c81cd0089256e0608b8692330be448c45338a6614ac64b49598802182428a495790b61f54629466fa53219ba48ed17301ae442248dc0952aad245e8b9925101b6418247ed2632106036c8c248f78eca0c6a46bc4cb0ed122b6263869f0586021241ed3e9293a1f1a34fc041007a13b2337c8d70d3d0b0e034806d2a4107660ec8510846f4f64379891c842708542c98213046e063a11dc1890d32491a11bc38903be09e4ac0823b0752058c11b8591058619bc41a85130b420b3e1e782cf043519be2c883a90606117c0c442c38712077c11d83a902c608dc2c88279107a20d428985110eba3e7c4758053122e086c00581bc849309244944213842a0e242c982c32592084caf782c3042a0e2419c866f115a0f4433b840b0a8a150c892871f0f3e143c0f181f70c221b9a456c21504261f06ae387df0e2714ac64a466f8eb21f02109c2c3042a0e242c992c9009208541618593067223dc109818f098e18dc1c4958102c616441d5801911fa19bc45640198032002c0668712915b22b437348f7842a0ce40248389058656042c988f70c6618b43ce818f0712058c2c883ab1236254e4aa851291ef0ce44a988f7098e12dc3768611013a16440c74953896e24c2337c66f0b42168c3d049518e0a1eaa495c36f046e57ac289491da99a04ea3e0c75d0f361f02382c4490e0a1142161c2c3243123163ae84bf0c79211e2ac891a8e0b0104b1242c3842a09fc1c483ab123a24ac4a880d10e0a18c4161875929f61f0642387c0858718c42dc85452aea058c3d282c30e5a1c7ca7e88c492a3085413f80498fbe0122495c215123a164413f808b125657bc0688705059618f43d2860b0e5a1454287813712a11c16af787a928421d743c188470b72078c382492b842a022c48e83ab0b2209fc1c4892b098e254c16595d512ab46942874953898e55d42c881630f521eac3ae836d0b461ccc3d881e3122e033461f49518756058c1c48545046e080caa4483d84f2216c41e494f84f2077c1c49525079d25368ae82189297131c1f94949a77605640ab9024928f16a4758494590b6063a4a0c559046d24fe8298151206924f60bf818e9277540428a47a7a9fa57ac3d3493982ca4b0249bd297043924d637994309267019c99f49318dda0f74352492f81822fba109c52b042524b63ea8c30925714ac29887d51bad0ee6a1083b892531f5463a45a78712169a41ec3a9071211cc181883d25be23ac09985ae924f45cc0ab913a907b0ea40ef916d08e6004c41e49258f061ea22d3c1df04f20abc10c89210b4d248ea31946a9243087c2f48218923f4de4ad1491d8786085211bc557046e0dba48dc4cb046e246684781f6922f1e0caf5908e922b030405e8bf490931a4c42449138516041c8ec47758fc61dd2488c433085241aa097c12f0535243e26384b2921b1124020845092171bb4375862d0a5124263989584920b4f649b849038c2a18242284901898e143c03b93ea91ff09d41368c2c91fb100404e48fbaa961a8a24fc1df093d23de2da85a90eba1d0c3d048f19b52029c5a148ed82ca55ea38dc3910e521c6a46fc4512552112a46bc1e3043d23460379304919f02f405f8d2e919b44ac84380d5231122b697688ad0d49232e69b80bf17690cae1958c4288d70cd423548c78a8a4f22462d08f1165088629482209187022c02744238b6e0052124d5590492108c93f48c187320e8c68548b9a68200f422748b38c6218d40fb46a387621a8a458c4cb0a2522b614d908e895b12b4aff48a3a61649f4972489b80321334950487f9a4a21e640f820090e701b48d4486583be09ec10c44bd8a5212f2430c0730045212e2c98276908b0df468947678b7616cc3b34143828616c4272825a9073004c00381188f9b13543d4434f8e8e0d3a160c2c10e810ede0c681a7032a20e41db952b10890ede0ca858f107231740d385750b3a069ca958575092212d41db884b0f9a2182425c7f70166069c1c788a725ee4bf437086dd21f6440421487911bb50edea9584b50922413c1db87cd8fee1f34909856f1032203c078839901020f246a747cd90962cb45a6832d0732457c3e648618fba) (ReplayFast.packedGroup 6 0x77c157840b002a074c0c582bb0ba220c4295d5f1129d148e1c887c70e72449215fc2bf22491486943842b2105146634e849689530b9437f44978c221216985825c88df04a40938bc487970e3c594810b16a50e3e08381091aad0bbe92782ee85670294662421583ca008a0fac75f0f510066159821503ea571c00c884a85df0e3c396862b066a0a4440842b38032148c35642b186aa0f120fac0190b26148c23741b1825a1a8a0d2c27319a9063e199914e828b0d0c23d40b78fe22cb40858b68813f0e340ef8521047100365ab800d0ce619b426a40498f520c6418b862d03a900663f180490032315a024c04900321f5464195c70a5631e2024c7db190200662548215013e012400c87c080930064024409f803206c43ea87db0fbe063c3d18e1712c606942bb95c11ca5024e28687a08033024c00c87e3013e1e142958c5a813f00643ed87e318c5024e3ba8019816e06c490c801904fa02cc1d880930a820e2c1e285330446184cae9809f0a562bc204fc0ab0a56321461e809f1ca642bc0fa90aa81271f5457d827d01261f542c98de11026223c0a280b9191e394c28c86570d0e1b9c47386ea828b158c2be8de10a62204c429888f11de14ac0af827d0126088c42487d50b220ec4a82811f191e115472988a10cae130463a86370dce1a1c24283f5028a143c6c88d690e8e0e7c177414584fa1b9c34b86990d0e15f44ab839f0f9e168cae140b78362486400c857d0faa1f6c05b8541079502de13e81b10ac633d45878d0508aa057c05388490446125c2958cc71982204c40c8817020e0df4192828b1142222c42882b1056614c405b85d70dea1c5c3ff814491cf18dc25b4497915e125a2a0c7ad0b22058c2bb85412a9219b444d4849866e56041a993149037179c2f5963c8f471f6c3ef8d008e272e843328c008dbf073419e462f81522bfa2cac6990c5d146e0e7825c808b000c02244978b4a3784660418f8fb6063a23cc88f092d0e8e0ef88652b0624840018142834b1f6c3ef8b74831f1f7c7144019831e069410a95c7003214ac61341a5803224b20c7c0190fb630ba00cc595003100e63309464803737840559518803308543ea87df0fb6006400d8e051c06571c2958df48037085400c8479034a00e400d851b074630e40ee837b188e0a2c0c78aec8a3706c4607401b842a069400c851b170a04dc00d451b8b2624f224ac6df0f5106960d880190fb633ac5ad81a51bd911e600c87d51905063e0af881b2ab502c61d38761031d006610a801900921f7c05895c70e250ae619b87a880731cb414a862b06720ae44734019803206c4570861f15dd006610a8039003248642c895c708f208540d895c7079511e60af8de10a56204c40e88ef111e125464243cb8a56304a15cc3d50dbe1d743d14039807206c43ea852b19f6187c707418f866e11e201cc039003215f43ea8215098e55d40d883cb05720ce439987ab0c6e063a1e5cb670c3e2c3a15cc3a302be0ae40ee8de10702187c4098d8f280a358a15cccf5109233020c7c1b10faa14c46e98b4f034a338201cc019042a1f540d8803915be2fdc0d28ba480730e8c0b083cb19ea2d9c0ee8de10702204c40f82b925a256441448d8f023e0e9c3b08337063100663ed80390faa08542c9818f0756006428d85410a56383430f8cf88a830e2c3d685910756058c26388a70aee4bdc3e1855f0cda116c04a809710b6545228dce1b0c3e341224ac57d08aa12542a084c10a3524f60b9818e925324a46f749238ec2248a494d5c71bc9248e19b9526923302a4565401b8ec20cdc00d9482922b01d409d46538ca6116a489c65d0cc22e92473c38b0e5a18ac927848106720d6c40841d983b2143a317c62f0dd923760b58cb491af029c0548afc8ca7194c1b748c596c61a4c58f48a98d122eaa41ec04b107921c60b2958e83fb09cc0fe42cf859e237228cc4950a311e3646286408e6f0df448941ad8b9e06b2311c5dd0c450aa61cf82a8860f0c1caee46a58eb61e32337c439297d16fe13c93be8b6f19242df42a982520aa20cdc42903350de61bc837716b915ee08396388a370e8c34987cf090a1d1ca9a44ad8212351222cc2950e6207da0f4c45903d1113666b816e808b077c022440b80562574ac142cf937621c41808514847701041f9421385861a7c04141d1880218c40e842098ec656ba0e8c75d0c3506f60eb88a9043506c690c8215007206c415782130b2206f40e882ce837b0ea4239823b060506460ef946303be248c4a64135a136038480a405b9c2e1a4c69e40398b26063c0de895f042a016c109838907560f140d8803902fe08240c88134841306c40de805b0426164c25b86eb03a319dc049413587120eac1e28c2b026a00644d593af03a21b9c67f93b283a319d4a91844d016a0d8c2db8071063d04d637686eb2c5a1774317844d11ce14a201cc1b1042a0e240de83ab078a257c02d821310b630ac01c8191011500e610a83ab0b22062409a885b03a20e240de821318560f144af805b0b2600e425b81918322024e3ed809283231eb42058b8d0e6e1c9c15d862f0c8d00e60f686ed0dd6052433b819104123dec294862f0c1612b443d80890a3624a482c80812036414401c9076889b1d8c3b28918856f235c28a41e3922a34d405f8bb2837b085413f81b1842602c202dc213042a)))) (q (q (ReplayFast.packedGroup 6 0x107c20a91c6933f053c2198155232d0f2e4ce83ca825f04dc09748c3aa8a230a4cec0a701522b82474c10b11d1266e09f8d7702991fae8ff814f20c10ba617487eb195926663eb8e18932f153c2ce47d58faa10c4217841b20f11f563ea843308424a4243bcc2d0d26322a198c87718fd0cae198832a8bdf17bc939499586a248d24c9c0ff027926362f3898c922749b493b84632219235e237812517cd0cc6198832918a10b2e3d282cb0f5518ee2f5863a910b1a2469a48778d161a2469240c38186366a388c3690e211c4e2ba95490b1a0cdc3b095cb29121964389948290ab131c09d93d9260a226c27685ab07dd21361bb884c8e3331040858b6c8e271ea421d8ede8e170af401b8725098e16342ba95490f5a157c2e187650cb6100425c46b58aea1ad237fc7332c751ba6690826d1b411a7634e8d030fa2340234ec7d30fb23412278c3a9070e0a4442a82d4881708fc18643a38956577a1abd0bb02ae4432126c8d7014a2c5a0b3c8a718810536278815902ae408a095cb050cbe2d72065c9131736197c5f6406f8e262fa201ccb0b00722d62018c12702522f2a014c0290816059c0b180cb0052587c046402984f209f443b92e9048e09e401483a9049a00c4095835706ca01bc34e86e90ffe1dac3998fc882574d0c0b181652a1a04ac1ab83650e3104ae1d1814d014a058c5648ae702562bca0a6c16316f230240958c14806322142a9855913721442014c27d04f2091c1b2816702c60ea40148877259e0c52014c27d04f221dc13e8279049a05940b192e92be220d40338113006205343588028829b058c6208c4f171e0c9438540319e46397c0a68f9680531aac01480310d023bf437f95c70e77021c39d48e9864a0a2c38a88e893230a2c08394a0931f17842f386ee931b012c1f945e3888a0104a4040198032178a4c5c019258d262600c8f4c930f00646f447f380321fca29bc0190a6d261600c8d78930700646db498180322f7a4bfc01918f925f600c8c6e805f0e04017497b9626530c5984979968a029c6d549779e7e100c22447eb8fd6318a096c12d12ee2c32096c0c5025925de09b818c92eb0af408b49738fc236724b8c971168e126c5a84971894a12645a440458cae19d4015804492df15ccab4496d8a225304289496989ca043412f4967904e162caa149658bba52d23d8c7af0f6207da4b1c377259651d23e2c7c515c202a457647c5814a029c60745b98aea16e207ac35101e90a4e3e294c2834b0a4c0d28dc28fdf414c92880e321f11fa606e9168890b0b7424246a3922e037c07390148b630b2462a457f8fa21f7463242e98afe1fa4174457f99561fbc632429384ea09c468041938032064a0fdc01903f5027e0ef838d013e0a4c10c424f96ea1a245b241b1876204b40e692d90afe0c7a081c1b1025a040c351421b849e16c2022c1df075a16c4272827b03be0eb42d8894f039a0114294821a92bb257456641b1852e06c2295c1df04f214aa4aec0c115a9232e46580c1017a2fda184c3090b99255eb008cca8d1b09a45bc420b8d1a082a497c92f175918be1378273180917c605f817781da46840bb41e1a31213ec8bf40af80d204f2023c21b043a17c40f08047015d0ace159862e929f09ec972494d864a5722488c3d3199d0f961f28f3e895b12b445cc10702162cf2454c3551f3d1f8e3f188a917610afe1b182be8d67162435943099f060c2233ec4ab0cf907fe00181fe893f0e2c989429b82c6127a080c1010535050e1d68142823322e408c430986c60c2244dc1651135074e3d781d291531f8c454481b90360faa317c62f166101c6038891084d74e4c7ea826a855742dc155912892971854a4d4945a3ea13f492e493da41a13f4949468d8eaa1a32496c2711821246648c8ef917352446a4594290c1a1142254c06f2b110b9677a86e48567029c15942d3a9160bb430b8514859312a417282d30591239e98c949a90ab04cc0d1485384e2306210ac21522d9212e0f3825e8a371a6428d484992ca035c06d8ffe9023114448688da856f0adc28847ff8b5a16a43b847f1800607fcabf47e38d261a2c5f9475b866a37fa251c4a304491c0e2da959685371c0c14d4691814e029465e432b8656318a347d2650f511a363a58b3687570eac34643cd8eb656aa114c161024a0f340ba822b0452215207cc68f0d2203e23efc8152b411f6e1a994d48a431f6c48885208fb71094217843120d91f56841841f20ed1f067d796248f4701dc09e42618bca098434147858f0a055c0ac902e8f0b46fc0aa9066809b01348c8814f20491dd630781f68e730e74b1b472d82821cfa38bc007022515de26b89e68a4715dc29145af8c9e16ba384c497263516061a9870880370e0400d40218b0200821e3c58b078d1bfe087944a88f3161c23c426b870209aa37ac4c709d51ab63be92308d3b004c003960e8baf079c973425186de094418f44c3a8f60c7a25ec515118e170497b43a39d3a1f24752402182be4e4c2618020844f09fc20581df07520e241d18967106220bc11386990979164e1c28d1283bb0e040ee8269003515f62b984ee8ac718cc33a86ee8a331c9c1ea44078a32101a2a0d2fd24921bba299c3d525ed14ae239882f0a5505f66f9926b02f90f4e2b786610156378495f83d28a6300dc5b985e5071615d43d683a904f2) (ReplayFast.packedGroup 6 0x6c40968147037200340fd857503e61b7431686e325ee0d4445441b9820606c40968147001a07ec82781172a5602cc25a857503e61eac3d4872907d6091c97b835301164a9c0278599031a06e43c181e9096223ea0dcc08b022e529416481b90b6201d41948206848f040c0d881fb096a1eac39483eb0f5204b40a3904f022e54ac33686e10f06101c0458087129216c41da8206825b040c0d8800d03f612d4a95904f16e6062c01b881b0ce619b436e871f011607dc3d4875d294a0b2409641b18e562d5c36e87aa828f07ec08184b52a56413c08b81b10116051a0d8c1b103f654ac0f987a928421d741ea82810dcd06e605985c70796055c8838429221506c608181fb096a022c081800d03f6413c08b952b096a07cc0a387a928421ffca52883b07d60b24403814d11c606e20a3c6e32bfa2522096c117016604fc6bb85c71f1e42a2081c00d03f60bcc82785750b3a163c09f812d135a1c3c0458117020504b600681fb05e615d42ce858f027e153409681030356012c9fe94d3251e5832096c9c50cde022c3d5872b12a1040e0a3814d08de126446b4049829e465a006c0490ce619b4081800d09aa3ce43d44103801a012433686770baa572c0c6400d820615d4024858f001a1b742ce400d8092040c177800d022e062c33b81f3036257f4140874925fa022c04380b3236a42bc8d8812d204906c61238103009219dc05982ef001a045c339866d09aa07cc12f874925fa230c3d0825f02c60124339866d09aa07cc3d6871f0f7a0f540a181e50361097e02481030b1e15d4370859c848f0124339866d0f99081e05990b1204e46f48dc812d885a3e3a081c049032a0cdc339866d09aa1254ae54049809254ac0e181948093012408187f90e52135415c812d25ee15d40ca412d82060c643fc872903ee13540f980490dca02cc12f8b5705de0d4c1a883550716045c0ca82071bbe0a040e682630fb612d41f5808b009e04b2103c2070501040e0f980490dca040c2ba84b7020615d45ab8195124609da081d549032a07cc97b954900921b9412f8b5705de12d408141b9822e02cc3c282c90b8e3e3c85690931d6e42d2081c5ab07d60d5432a854f0aaa07a40dc82810166091c119808b031a013c081424785020d541a883530f520e3c123951306290e3e13188e5071d0fc684f84fd2129012618c825f03e618cc371862d03ee01241408195021a15d44cb8654809318cc316831903ee097c0f995492c7a09f41de83370a8e1e6402483630ca90c6638f86a50a8a1efa12fd5cb032a07cc373862d0c6615d49fe92f70e3e1e7c3cc835306a20d540fb83190092097c0f4951285f71f0479f41f383e607ea133c01d26fd07ce4d086d507e20bec2ba82f32a56413c34389a70e1e4e7c4e487d503e61d3c3de85bd0f52099c30985c71301099e2ba859d0b1e1f544c28c2118d230341338c5483e715d42ce858f03e5272604589a793420bec2ba859d0b1e07cc395871f134e0f524d0c57516e60bec197498597b22e9c5eb861f17310fc617d85750b3a163c36883f093033e3c059808b1fe642bc07390b6900f01d409483b68c5711a423291c485f71b4c0fd952b096a00d47c7857525ee0d445ab89810e520fac5b9874f0c561b5c36d82fb273e49f4a51858d00ee0e3e0c4818c85f70bec08b89a1133a0e3c58042fb900e0bea4c0c6d30ff358f49fe81948e9f1ca43a747139b962f8c6898dd28d7f36846648d9b07a6366235bc11f024a1c4c03a43018cb62404a51407580ea35b44c28b2f03162f0c35b830119860e0435f8d72860301d46b68985060235fc0c58bc30b162cbca958d7b1ae614c433e8d0c86030c04597451d8d261472180c9811a1a01d46b6830117861fe46b9498193021f4c6bd49818fa235f403a8d6d130a088c69f95a11026207c0c58bc3040235d2180c18b130901d603a89850fba35f48278d3f165e2604661952b0601260613880a507322132425c72927f91afe6898d7486031f846bd40758fae35fa00cc30100ea0064a14459188b6193c42541c187de54f41f6401993921afc90d830100ea0704a0786190c2e1f5400c85910a1e15142c882eb8b3a07ea00cc11f064204ec07f850f0af216344c08985074a4db4411885705d60a2c00c49c981164fc490d90ea8d7f49040fd921b1392114435f8301027e272c2c78659034d272e09f858f0cb208c40c5851f1bae1f5c6ce49c98602489a35fd21b0602104435f87d4938f020c045806d0891201e20a841f24b5128e14883a70945063e1c3818e8ad356744038568938701cca77490b8ac6139448549c1814a213204bc09706dd16be260864486970d2c39b446d88aa1264236409983ca559c04c825911d64b7c2d749bfa6324c6a4dcc6b9241d235e643812702522f1a237c8d708de36124dbc7d30fb2300a4dad15324511c0e38194928baf09642eb825c8bdb1ec42f649b3874a58e24d8c9b11366590464149b38cbe197460749b198fe30643328caa89870eb426149afa192053c7fd49ad896a18dc22487a92842589a4d4c9a902aa052c7fa49a9a152053c7f949a78c6e12d4308860f0e0b1c1433444939346124a4d2c7d11b5506d60da919102a246ba4abd0af0296431a45cc99d12ae029459c44ad895a22e459249a3ac86012cb1d47199882041c38c49a19342470c21491ca9343)) (q (ReplayFast.packedGroup 6 0xa944be857519d231cc297897d0aea33a463980c315d6371c6f08cdd2a561f646ea42a58446030c57582a5113222bc6e342a59bae030c57581090549088e57580c3044604143db88a7054b0b9c6e5422392fa229c1118c730fa231d20fec58d25ba0c02046c08d0786210c72380d522e905b64be80c315d605b45f195a117721edc082889917b6088c0fe8c72844715cc399833902f64af4045899a83fb05b43e88be282db030c575816d1772229c5ed810905ce2f5a0b6c0c315d616942b78bd6818725f4111897d02da15d40618ce918e6204c40f95910fb2047c0fe897d0aea33a463980370e4e229c5b98225037e185c1ea86428187030c61b416d98ea08544be8813103e0ae40b6422383162e0a0b6c16d034e0c641c38339054a01d43b082910f52005c0df96170c1a04e49ab82230c790c664be80c303162ee2152c97d1026223c0c582a504462f5c5d394c317b10a9618c881282db204c40f81a702da07f6968807482db0cdc3b087a90f4a177c0b6828f002e06fc30681d504fa18f20b6c76112fa204c40f9591023e1dfc0fe40c39026207c06182a502da0bbe29f81a682db25f40c582a502da0bba152c2a50186204c40f897d0316571c1938bdd0a3e2f6a193c53f18d90c6640f8318818725f4061807502da205c4288813103e2bac0c587370e0e00dc18cd2d105df2f843e98be2818725f40b682a5066e1d843d487a50bbe0e9c14e8fa30ec21ea43d285df0412030c081c4b90579030e08180c30e850a96639897d031605b415287d917c10a960b681b90fb2373a0dcc879102505b64be81b902da0a94177858d098e085419b876112a61ea2177c16d0f66069c4be8813103e0ae60c5853f17050a9614e81170b8e06e415281c3066e3e3c05990b1011605647f942a582da08563e88c7282db05b410a8c7483fb163419b87610a265574463855903f9085614e811712fa171c5b98037071654ac00685750cda5584639811d1f1e02cc3be90c082db25f410a952b001a062c6068c6702da2e0a10ac97d15d60df40c58be315d60e9438941b99026207c4be8075054a06e4006818b25a22f8a0dcc2a500ea0a2c575837d053a205c428897d18e60c9c39e82150b8e06e46eb421598e60a9403a897d053a205c4288aeb0ae61cdc2938707006e37742c69643098e58ec4d184930bc213ac28881130b56085474b889a854b0a9403a897d1026207c0c58dc526762f5a152caeb00ea205c42887370f6a25f440c888b1026207c0c592d115d62f6413bc0a72b6909aead2840e84bf3154081c7d70205091e28f83b6820731d40fd81030fba31ca10ac7890f221df495141fd8f4a247c3d441e982da162c1d28c7303f607a410a88a70fb2091c0fe8aeb108a336a0fec5312a5634847f18821102a07f2123ccbb2a56310210ac1e902da31cc10a82470fa20e940b98ce11a460e249898dd315d60c841138d13040201d41a29238848f162c7f18825100a530c3e88dd2842b31cc10a87d11bc508563ec8c7283fb07bc57541e983f605b463987dd0fb253ac664952b1b4105b64be8c7302e62bac3e88381074a1c4c0f680b315d602ac0b6882118e605ccac8811f0a7e4b4403a8c6d0f5a15cc2c684c70efe0af43b28763031a2dcc01b85c30c46157c3c88e9282db20546f08aea820700341d981e90fc205b4081851f1bb1040e1d9858d03d2003457587e1020605b40af8be118fe51d42c58813103a373c40f86452b224b44260811f2a6601d20b6c00d12e63752061c10315d6413c2e38117018636746a68bdb1b8e00dc1be856f0e0e05b41a583a5102601d4b1b881f2b96097c13c81fc81872bac0068215048e09ac6d08d9917a2030c68b426bab3a204c40f837d0ad600dc383834b0a3e01d412fd5cb04ca0cdc5b9800d04be2f845eb8bdd174e0e8c3b0868b00f61e14a2087a884bf37ccac886b71a3d091e827800d1882352c5dc8d070b1619f210ad04f186e2bac2b585752b3a204c40f81fd2a5e1c6c1c885b90c7214c43838bd10696147c73b959100ea367c05c811f0ebe073425e92d883fb2bac00681fd16e600dc08787290e3e3e3c059863d03ee42e432490bd0d6231c20fec00d0d7d040e0818aeb209e00340c585c7022e08546d08d411b3a36641be856703de029c40c8841048e345c12f80b3199242cc13981fd07460d340ac857684bf062c8278d412a5e16e414d870705120d2c28f89e700ea367c190813711ed091e006818b209e35040f78819101e029c2b38da104d6120c66480b92a5e1c1c1a5851f00ea216c6cf4215801a1f846ea800d15d631fc2b3904f18820cb40c583990792337c3748207aa5e576414d41f39a9656746e341e9a09e00340f48c5515d654c400683990fc2306466f89c083d331043f08d40839f1ccc16541b9854a00da0d8c545297503262c680c8825b2674594410387d64bf4425400d83f607cc08181b1001a0f0c3a4400d8d4e00340fd8575020606c401b8b730e3e0f54a9580b30f361e7c33686570c26571c1c5818b209e07cc3d6881b0116230c0dc858d11360eeca7e812d0786073c233412d8c3604b4202813a839f0b3c91d81cf042906e6045813f025906c6081800d032f07ec827833a828f240c7d7412d822e04b40a3899f205a10a481441478102052c81e9039032e410a096c0b3022e3e3c4d441038206) (q (ReplayFast.packedGroup 6 0x237215ac1512129087e0c981c3067209fc240835b20960d741d5838908e2022c10f8c7b01ea19242b987330f561e943168493056a0b4210fc08b05ae087c399831d0c92086210fc08b05ae499c3d586dd194e022c0068649043e086416b831d0f4a1684294c525034d0b5e16b80790e4614a409f4649846e045403c45298b421d1429444718e92534c3f386490c1e549a055c0ab0cca11c20b8c3850ada11541af8721103a0f5c0b8810529c51956045816c861f538c187857c8c1f1be43ba430f8c1e0c3a329c53509ba36ea323cb7d18722b943158c3a8c87121c3fb90988c771f5c5bb462b814e02fc24c80eb1016203440f8815028b05147974623a23613f48674621a1a213f488e461b89fe4332028c57300a1186686384fd21f913b62c684ed2a41185e630826f183d104620886208be31044a5643df88220f7a2cfc411270d14de208853687fb10441fe43fb88220fea1fcc41107f110ae208859e804f10ac01344298852009a252c4a5004d126e24d80268a6b14d401344af895e009a213c427004d10c621880268a4b149401344218842009a20fc41f004d106e20d8026882b105401344138826009a219c433004d10be217802686cb16242f8430986ca0c2218cd3190631180e35d89b489470ccc25145e384f6242a2ecc36b0e21175636c80d085d31a9c17442bf86a60afa2e8c6d112c917362f085e28b8f1ad40c9439ba09e064a114c39b045109461d682508b631ec4323459d8fa236ca2bdc7dd0fae381a2bbc7dd0fae386a2aac32d065230ca2a3d1d10c5642da2a2d4972c6a0f2229ec0130e2d14e600e873e8a5b0edcae381a689db15cc3bf84c72c761854276931b000e54a2246cc4d2285109621280268913123429e8488871f0e3c3f54521a7d6131c4aa44f1ac2e3efa26ec52d004d13261db9549034d12c63ac88b0891713f427d91fa883347cc27f9260841f077c1c481ff87520dba0eac6530abd068ea00868f03fe1eaa089c1132802068c0ea81ff8356113a0eac0f724ca01dc3d48337031604ea0d1c7ab066e0ce40ea4113834618d431b8e990f3210643b0830b09aa044c0c5801c82270e9c07b8113070e0a3c16a8fc9041e0abc0ff80d10aba3b8220cc1d5031604fc4828573057a110448741a383460cdc19c879f03ab045c39685730de9068e0c5841909624dc40ea82af0c6e0ea420c84b1022e413c34084810f4a163418e80072be24f6424581a309e24ec42ac854b0aba2382258c2bd0876196a245c6310c6a1ec4ad79343062e22cc08b84c906ca173432794e08833007420c41d58c62075431b80f7020a062c245843b00ee4c1409e83a709ea25d2245c11f08224c9c06884bd09621f8c198887709160b9c409881f2b2112f625e895b16f512f605e80bf184912c68c691672302180c8bc448b95922bb442c8aee883303dc09f83ff02250a363448c8481030a34006858b024a12c404095911042205420c8c99115e31e220cc58d001a0e742b984c7048a009c2458c8f190615bc053841889170e7409283852c7215ec08288331876344c61c408189621634006858b073a049457d8af115da0af4122856d15de124401380bf2b22199c0408419104a0fd4415809b133a2014adf84dd04ca14a41c494c325a62b8a146c00d024a12f457d8af30b1605842c68aef15da115405f8499051a56441fa8821104a222436688051de21304a61848b15c2143c2888ae30d0e23941d4894e897b00342c581250f960424ac88821102a0b9c64144b1801a069a202c081004d0936363802681974b7c0fe406f819601ba0a6c24d133a32c203cc14d0809007e30c8079003d125635189170fd2414a241c0df2019088e3f782232c2511be23780e701c257ca237c157205603947f9414d82a20532096c6910259119e3ee8c1a88bb303c1388c5688a7318462b8b8110b23162228cc2f04de32a2216d13902964512207c0410699101e3458884880b05340a5814f204d0e3e0ac838e87970f2c0a5815520750fde3f1812706810f66817814b20810f2e8ca814f20550f262908453004d0e8e23290dc871f054481d434da7d218ec1f74327864e1b2c4dc4327a3f21ac48fb4319a482526c12c430187ee009a022c1df0cea011406285d085930ec498c89bf080e0b748b242b98c6e1c12152c3b1106a51f212fd11101ca49ea111c0e701c2442210dc57f18c61f5c6564215923a07ce06f80e5213507a6398872312d105b622887d5004d056e489910708c24422081c2c9004d030e37e821a812b0f640134075812a2182013c25f12fa062c4be802702da07a4ae380c32a56040c03a40c395d6030c0b6897d004e2dcc32b815b03e6088c65d81ef19b107ce1c080a52ab61fb429c845d107d07a611180c315d6171c17381f282b7009c11181e90b8e056a0f4c027044605b457595c702b6041c0f48d4a82b7030c4be8aeb05ce00bc68d853119b101d663981e90a4e3722013c0c315d6009cad085a50ade372a013c2231aa6085411180c315d6009c6a988af1a95009e0618aeb06fa56840838169004e0294670402781862bacad085a51ba614ec3b9816d03da0e240138075038656046f182790d12348c25086b2804f2bac1be80c3020e05a42d285392b3a05b4192839d024a4db40ad88211046009c42788570e6e264415485d92702227429b42238446) (ReplayFast.packedGroup 6 0x3de28c85c681bb30d413a8271188254ac60340bb883e1054946409198b609b461340758ae6131ca9080750abd019647f861680c718bc61682691831017e02f827304ea302a02fc85318c10166630868918b1015e3a5875518a100ee840841520e900ce006802d8fae326200ccc5b04ea3252007c0190d5a00cc007904502b248840aa919d003200b4914844f0f160952016c00f208a0564910814f23b600b4312922e8067003c822814f23b605548ce80f702b2488401992310a1a0c14ab240338efa0062016c7890033003c8228019029e476a00cc00f208a05540ac919d2442006402b802c8033003c822803b244a00cc9118019245213dc27d92310c121e748f1922f1a2a21d446986750eda1bc4937829d0e59015e01d9225003248a490d92170c0a003c82280590066488c01383fd10fa220497a93211a2a14dc91784d1059a20e2016c00f208a006491480f70066488c1508f2b0046436c01684692456177402b803b244a0064914921b242e1814007904500b200cc911802705be19d418283fd246221f444092f52642229468a85370eae48bc26886f10f3e513a016cf2b0542003c822802321b603dc0168057827605fc02b402d8076489400c92292436485c302800f208a01640199223005a009c16f8675060a0ff4918887d11024bd445294870b3d00ee00790450066488c013801924520a847958077087602240aa8159233a488401190db08c600ea011c0f700860ab40118091282e17bca03403b801e41140199223004e0064914843b00ee557c007904502b248840aa919d0066488c013802d09ee060c26884d728a648ba019c0192452003c8228033001e411400c92290882022407180dd0bea436a019c421234a489200cc00f208a0064911802d00764dd40cd8695116e48bc8ce92f501761344019405781aa4542019c00f208a514c019403b8c3a003c8228433089e17dc93292308033003c8228019035605548ce4019801e411491785cb003200ce0ac9220803300cc9128077001e411421984350032485c02b85fb047a22d445d86a1264252a40aa82df233a4cf498284f70a6e13440bf9415029100ce0079045086601642fc815502b24674910823d116a1a849c2936107f60ff491884f70cea20d446c9151242e030410b400f80660104007919d02965782007c03b011600cc2229229001e1e2c3c0922f27ce48c2007c0330082019439f8065011600cc21c9225088a48a42fc800f00be02248ed806311024c8429b84d12ba109569f3922e80cb00ec04580330872489422292290bf2017c04482cd245e172c03291db00c6220c45e86c9082101967b180328077022c0198439244a111491485f9001e48840a8879702ae476c8ce806501ee2204990853709a24e62019c08b007600cc21f95ec806700ec91280330c021814918921710c65392019c08b00be489401d9223011253e486d803308c60f7c8ed825500c50f7e911805f0112436c23180330076022c032825590fa4bd429783de80cb003c02f808901160fe41fe847708ea01948a8922d242e0954993403ba446003c045851721b61d44912803b0bfe2204990853709a213648bb919c8bff003c02f80890116018c1fc91db08ee17d6a7a91508077145c86d8751244a00ec30293ff242d145e911800f00be0224045803308c6145c8a8806703061364a37919c8307060c29b451780be022404d948e83074bbc1ef400f8a2e017c00792210306476c00c921709ee001433e85f5244a17fc4e1922c8a2f060c8ed808b001e488402f84f7000a10e491286750a2d17d6293805f09ee0014044808b244617d486d867d244a10fc4e1868f245117d602f84f70cdd060e04584fd244a10fc21c94d700be13dc3c3400f80be13dc0028089011619f4912843f0872270c9149223245a180c3cb81570bea060c8ce90db001e476c3c794d68cfb017c27b867d0009017e045843d244a1a449108157233a017c27e95e280bf022c22392290d224884221922300be2e2c90b8157287e467202fc08b088e48a4348922102ae467401e843d244a17e445a938507fa017c46d91508d23022c21e9225088e1a8caf6808b087a4894352919d007a4ffc90b8065088e48a42fc83fd11024c84221869124451a960458447245210f49128443244613644368875264257b435185368d2314dc26884d70d211a8e27b84fd0d4619d627d84fd0cea48c2351d22723b51a4691782cd2ba11a3e30181828cfb13f445f91da8cef06c41a44675860a476a337c629000917be17e9416809f013c01142358fa62f3a116c235045a08bc11591ec845b4504116914a846b47a48fc8235228517262e484fd0bdd19ae62081051065192644f82f088c312d4179445788c611a484243ab88c23ff21adc9c707910b5e03c81ab07910b465bd8693170d09fe29381a684fb21bc9c283fc805f07ec0c5827f005e2674059827d04ca033c25e81fb05a23fc422b90a109322bbc608856f070219aa168c4bd019e267405982d1214212d420242d1933a0b4424c8aef170e30442b794912c5506ee8498153213500be63b802f04fe0994607897f0376062c5c2402f84fa2c5c13e81fb03162ea4017887f102500be13f827d1962029401785971a590b466118499184900be13e82d1106e37840178d27114e539a168c27f04fa32c40f78caf114e))))) (q (q (q (ReplayFast.packedGroup 6 0x40ca84b5058a00cc0008195096a019402f8265005a018406380c5013e18a49d7804329ea01e2016c02d00c3000401982cd032900b60198001032a12d402f806504ca257c2c780c50b3600b43d6829b07224bdc3388101254100b60198001032a12d40fb80650762031c062817f005a09d46458cab18fe31046278af70ada22bc1a588190f6a222c13b402d832a000401984b500ca017c1328c57005a01e45749461014e26ba016c1df096a111c314915d043a251c7cf953718c21eac1744001832a00cc1328001278200b41db932d00c2020ca3580090082064c033934b2be20ec404a805f03be027c473833b03ee24342e4847f243a4b9204ac6370d5e1d22033c02d00020184a35915d27824cb40c682650b1e06241a8835d07620864afe406180024f04016932d076e00cc003806700da018419f80910ffe1e743c793b7065d024603580df00e324f427f84fb240d01ae09a84ff09f6451a030c00100d601b403393c1005a4cb41db803304ca01840f9822b00ca09740ef921d054a060c0d681270a01018601683b70656097a016c001006609942c6802d00e2118404895fd269608ac1958061042a51ac03482c300da145404a82b725c2256493a409180e200b42c68033000209940e2832b0346020ca35946f012201040ef81e912de02520f4c7c52211068e03380690a3601b415b409181220ec40c64091800200cc038802d04ca0714a37832b05e20af404a8835012246ea038c2f30b8900b62c6800104ca0cec016805f00ca077c9618083296201b40d88510805b00b419f833b052a00cc00093c104ca1d243f382bd031a26f403885a10ac6170415c407187360994afe941b1dea0ec415281e92c0900b619f833b052a0e6c000803304ca4d2c03388db0c5251bc00495f100821bfc04f805f0e92139422e8731133a00b424c81a2805b136c01640018066099400082d900e20cfc171805f00ca1634118883503be0cec1c6833f01921e741e4945107d24ebc49042e38c6e1f9c41a82bd01920f741e4878307d2235216cc26500660004038833f05b218dc3a489c302d90b6603882c5867e0ff419d4071800201c441a838e84bf1dac02b917b01be49ea0c9c32b067e0edc3b5805704bd0256195833f012904d68c184fd229901c62488001026a099424882231316000407280e700660cac0f9822b00e23fdc1718ff5032611ba115c6370e92534c3d4856307ba183a0f9c03304ca57f40e2805e832705fc46840958922099404a8001044604d69f282c4812b037c072809503e6236c01e90b1029643240bf9376812b18a4a358069097610b2019c26501160b6420281350002064c019822320c2523482e84270826418ca76905e806700cc25280948067315c26e8032812b022c09a833f032609941ef833f06760e6c202809520d615042e24033867e064c0198018832708ac1da819306750ed609a840505b2022c83084a50936261a162c83500f108ae09a8525057a0eda09ac135067e12dc115833b076a580c399857304ca1bfc263890f092651dc162928f008e017c22e86e7133a00d21efc3df003108ae09a833f09ba0064019822a826b137429a84b9026a325c1efc00d005b00b462d41fd87c21b5c12e4135896e022c2cd82d90a6a14941db84b904ca131c1ef8061026a124cb21928f0b5a17840fe86e6826b022c1ef840504ca0fbc2f5813487df417420a842920be418c1f0849728a90f7e20285990b360f7c397813520ba10a483187990a4104d62cc859b080a39241f794690096001c7fd84ed10aa035c0bf813487bf1eac95e94772c850e0e1d8947d03110b6619581f713160c841c1873307be075c16c94770f550f7eb2183b58a4a0eda1c1c3b50457137462d41f78aaa310c1928c34838b00343a4863729a616543f3869721c6508422c85a32bc906b65c08275171d068e4968c588123052c8ff4023995209d463140018002114c353826507be1dcc04886ef04ca037c47e8149004605b41e4948b10f6118c215939128b50246229826507be18cc31b814928d2068c229826507be003400080df0292008c835841520ee1494a4581a708c60af411580910de61c220d1c26507f100061328001092a262c01181c5203a05b4a4584630bf609940008495203610bc22986a70f2e10ac45a86a127ea0fec0a483df034606b20e2c26500021254011901b08a60f7c31b849b1e4d0006011901b08a609940a4800107be18dc319842528d2405a0d6c3c903ee1f9c3a486990de60f747ad93010353168cb1d4001804640740b6948b08c617ec22986a704ca05241ef833b0ee60a743778907201e0e0c2e788b7116a20b435081ad0352000413481c488c7404406f905085c70b8c6218275189d114e032805f03be0a940c643fd87361712152c26507620a940c482f10b1e0fe60c983f887f7120c81d402384ca01ec0ac849501b6039c7648149100205540a7913b22921bcc01143f993160cec24a41f78c6e1d240b683c907ba18444c792ed03ed0f7e19f832b09290b7e3eb8c1c859b12d4229827518fe313c57b8b8f19160e5436042ada2fe13f48a442a1a11610a483a4273a0e210a48444255a032105480b423d9ffa10547ff42178fae2bea0cdc7d7191d024604880951845060e0cd82750305066e62c80bf1701060e64580bf171d04ee84e84292145) (ReplayFast.packedGroup 6 0x55f486b42d98866497a16ac405200108d6094823500610b364db8bff0fa23002164c89706110b160aa913880e701cc98f42c380f60f2c073804c8573320c42c8c8e856f0fec81a428da3ea1b248fb425f9b5a260ca958db9072215d497b8da50cae2cf413b888d103a07bc12f8d448517546c73b425f87361f646dd424da8f2165a114c9830b1e047c0948189075e35ba113c4cd069107663f08daa835315ec4d28da882f70a3464a405b880e016a088c4310836109483440c5856e12e202ac3cd066e0e9c0c583870e660a44147817b018a04441ff87ab05aa1d7c1b680552756076426a82af0aba175477041618a3e2e22096c02f0672242423840ef87120abc1e2802f01a1020600687dd16c9017e021808b00be0584059808101de04b41d480b900861014017895f0b32166c29284dd035200440038591044e00d4717825d0952157c98589a901f6138411e422792be035c3fb8f431c8a4ce20d4c05f008605840598081017200bc26e85250b361664077812d080a05cc3848849083e05d406b87f71e86391442a952082eb02cc0178043006a08f4801945904ba17841f594090c1a079c31f81a90a59058602f808101de04b405c804305161bcc49a82b8825b02fc05e81731632349468892d1014e208440a8de10b2e105ca9588ca81df02040b984bd005e017c04080b9008610140b980eb01161f140598035200e516412e87c906aa072c80483e3262502060218405092202043dc40eb844e0aba040c08101360a2c3e240818086017c2028173019e0204a9580b301163fc429a80948103010c20284910f7200bc040824d051e010c24880eb00ce14d464080a716ca0f1c59040eb933a0534096858b1cee097c134882115c21f7c67640818086017c2028491073a04940ba8825101e03ac29a8081012b54ac00684a68103010c02f8405073a04940ba8821102a1244412880f01de03ac29a8229105205843158805010234ac70380950d26419444c8dfd09121d1c6fb83f50cb5020602184050c5602040a68d2d043e5684684408180be010c040416180be010c0b08b5b162e020604a808082c3162c02f812502c2010c248899d0cce0f1ca9583f506022c8c5908b1d06be087c2c684c116220d3c2874229857e2c645a88b65133a003410f8b6716560dfc11442bf814a029c6f68ce3001a087c6f795a11aa90936021805f080a12443dc82b32a56093459980a71b01093673b8825100a25ec73b8825100a208440a84050c56343c6c4869320ca2264244824d0e8e360c1fa865b1b090ae61c4802f0086077ca2c8709037a1b5c081428b871205cc98982f50da6023a114c28b064a08a215bc5750a650a9e0ef88a304b1076682585b083ab26ec0ec4097812e0752120c281076224e41208188854b122c20c42998de6569409e4289a1a60544886426d895e129463f425f880a0e820c9c1931971091e29a81e284571f444654217842e41ac210927e842f009c10b421596ba258c6fc40dda492037410a83cb20d6469410bc41520ed085620d842520d240a48d2814b207104d609a8def0cc233d2103d40909ce07de2d4870d00224c6a0f9d26524820c5a0f4c7e115a106b62d4863507c9068e65f88a719f106564cc8db0832731043308d4283074a0c210907082b71634a45845f069104d632f865d19c504ae63f8e190cca33c204bc0970abd015e02b874c8237244c1d1815a807300e45708661025503760aa8027086610c48e29249239d031e3b084f4818b0cd43998f6e8157010c7c9409f8ade378495f80aa812b1a4c060858311260932047c2790752077c1c48473105e00a4af892d30432046ca91406787125602032c421082a4152030c3512875017e02184b6808b008c0f74043896a07ea019c587017e5364100402d8b1a1c7200cc1fb003200b4000826500ca017c0ef8ae90212023c6328899102e21440228033071a30d403385690a3e010c32b83b718c61f9c09b80608067077c1d7816306de00cc2e24045870a077c1d7828906a60a4414c8c3500ce1c54022937a811f2ba40b187ad0aea0a6c1c892c5186a567440c888b012a0afc3e3405f80ca006402f808f18ca00342978c62812b315c32b827718b1023e00c806518162ba400087d118c6023c61a846b048d023e00c92b908b90196138806500be1f7460d800d05bd019613a802d02c60004132806505224b1414d8033011d01960fd802d04ea0064000806515ee31041968067040e32aa033c7b30b890196a95821728ea20740af952b0fae323c2c387dd195a091caba85af19050186164948280670ebc1ac87af0065008e95f8276803300b4000816304ca01840fd858f0032316c63287ad15d2008c0ef952b05364b142918c6101ba19e462b837d05c211ec05c881318b2016423c402380be003463182450a69006603082710032008c60e800d08cd008e00c81fb0b1e0184000952b1932008c1918066804701840fd80192a561f74656401984ea07ec030805f003232aca9887dd004501863d9877b00c21ecc000858f00ca0c8c2e28067876e091429240658fae316a030c7d718c6010e3d9857e80670114153402d805a2624afe80652a5609b43eb8c30805b2ba462b89892bfa0194a958c65183e22bc409888f29863162000c02d006600040ca84b500ca017c0ef82650b320e0c166402d8066)) (q (ReplayFast.packedGroup 6 0x6c0b38ad501ee2d9c0c58081167503de0c587d7167502c607b840e803705cc0c681670036042c0a184a51bde05f46f787730162208440a82bf0b2d02c601795910a7e4b4408f81a7016236020a1c10b0036059c01783a50b1612440b481a7033e02ac0a186871026207c47795910f9e047c3a380c8833f124415e819f1c3614bc707419f8fa232320b4c02f074a1ff44108823102a215c0a18169115e05f63e88dec82d337bc70d847b03de0d146b1819f051e363a0a1c773025a0afc0b4859706fa358a085c01b02ce12444b88b6716a215b4085814316c214fc41188570fa22d9409681c316560aa4599414396ce00bc15e8b5f028604b449181c716562ccc32b837f11d1050e0ed8b6682172d445b3802f01663a3c570817d163216540a182bd0216076e3e88b6482172d7c5b3802f025a071c5958261022e1c5408590be82872d9c3e88b650156071c31b8f452779006e0b3800d003625c45b283fd0a4e2d8200dc32b02ce0f44006801b19c633cc25283fd0a4e33ba00dc167070619cc32b838b0f5a00bc2488269093e006c0a1416988f605a40838d548287059c0068491067a03dc2ca84a518ed006e017895f0286076c63b8de10036204c06f95a884d30cac0fb83d11d1e00bc0b980cf029201ec13480bd184909a61c08e7705162084134881508f634920cdc00d0335059e17783eb02ce2d8a204c51f1c15059e1f582ef092204941958167085638420b3c3eb18fe15bc177812508122fcc28f83a51c1658dc0b343eb89560faa204c125092210221f5c2ef024a12441f58be508130cfc1e643eb85de0494248817306561ecc2158de70fb2147c6f6892903190bbe24c8418824b04942558409024a126470c8bf316c60e1423d8813103e0bbc09284991c322d8c1c2847b1026207c2048bf309224b44ac883eb1b1a047c20bc761019110260c58417024a12644cc84ab02490fae0928499095638643e88e16824b31fc25087d31bdd00c60188d93024a2fea1f1d1cf0d9646ca170c96120c10866467892e80070e2413c81df0432000c1e7865707523ccc2df4235824e08d2150d1d70d9646da14bc7d71b21081e3d1813f052e48da0fbc3d10165070601786ec8177034444b84c2810b10241a7808503820024003931b0ab616a41f584df07c5021610387fa807715dc2ce8db4804f1494013803b03ee0a8494a841b0176021494d42a1883e10a42179285252602160208651010a01a428a81a7065613220fbc1f72102107c84541f7884210cc94a403b804e1494045803b080a0a840fb81a7076e00dc0c58383293a3dfc819801d0296410a0fbc40501160d3c0138e690542399c170834b098e24042af81f70a050b86013876f054100ee01d929b0866421a01dc42f0862422a013c03b2466121401d82e1004d121601d96350076182c8d283a32086052c81984bb2635009e013814f234a4812170c2e10077149429a808b090a108420d803b210e4924a8783a10a5a40243dd8b70890b42040aa8027239a51dc942447788ee2cd2187c30f062d120e26380fa88ff12ec1e5447980ca469402644638fc2333a20ac32b02390a9e98582a685b3105421082d8882b415c20f905a8307118c20a818288ef04a40928ad688e31f646d940158cfe19ec1018014864b0c9492d802720b511be4328351129d11ae0ab854685c30b8499143ef82ba0af4204415da4920fac27983ed0b5205740b6434d8a4a0d341f7821688d30d3c23443ef869e0fbc0b684f308d30d2c45643ef857a49221a6c1a706560e2c0c58217069a20f41f7801d0795085e04581118222085a233c7551891118e0c1802720f91186292852c88bf118422f84b888c3118422f86092526108420a9087251617348f38641074214b4034807088c3182420d84310116420222fc08b0c5a1b8c01785a908be0cac1a583eb0352129410b445f8dc60bac19f845d805e0632229c6410f1a089c49d41d998fe1f4c0ec444f9b2e1f846b8442b869e0baa213c7951085109612d95fc8833128463f414584ee221c446881f103a051220bc41718fe12846d14417895612646d84413898e0fe2113c5df097e1e920fdc22703f5031606281fa80ab01540fd412d825a07ea0bac17503f5025604a81fa82b7056c0fd440fa5f207ea187c30f03f5103694481fa880f19dc0fd43fd88c207ea0b8c17103f50fee23881fa86930d240fd405180a207ea1fcd4e303f500b601681fa80eb01d40fd41c5838a07ea065c0cb03f5007e00f81fa8227044c0fd43ef881e07ea1a6c34d03f50fa62be81fa836306c40fd43e5934607ea0e0c1c103f50f8e24981fa819303240fd4231846207ea1efc6bd03f50bce17981fa87b71c2c0fd43cd8cb207ea1e3c5b903f50ed629881fa87471dfc0fd4245848a07ea1d0c65b03f50e76b2181fa806b00d40fd4391ac7607ea1c6cca703f500de01b81fa87072dcc0fd436daa5e07ea1afd52b03f50d4e9db81fa869f16340fd434b8ae607ea19fc58f03f5062e0c581fa866b166c0fd432f8b3207ea195c57503f50c96219842920a90af615e81fa8647182c242431787b607ea184d1c70296480a180c06d29dd040e227810285eb4bcc2f842f1a63a103408142e983be5494969406585d2019492b42e980ca009c82b42e39e7a2492170c00729a1071e02181c685bf410c06f80e5229a) (q (ReplayFast.packedGroup 6 0x4b6021841e8217010c20280cf0de624d40859019025a543c20f901c825b010c49a8405019e1bcc12a810b9c6238cc0218085264a405c214901c806b033c1af8383123202cc01a865701d22e7456a8be503ba2eaa074c0e902162ea45ca939d04ed042e34980c1214d03a65708acd0c3e2b4a06ec0e30a4a0edc15e924901ba044425d932281c70f241f7816c81bf063419d817f10b501260aa804881a7034c2b28bfc808305548304025a78202ba002c00501be010c0d8818d075e55d401294d30cd20c14020402581c6010c00280df031a0cfc118802481c718dc021800501be063419f8231036255d42d482fa81bf00bc19b81c729a617941fd40d9809608c2055d13d02ae45e2044c3a512ce14fa020c63700860cfc0c4894b1021009602181b10c6e003419f83af2aea0bac0128faf121a16d43af92410cd213d43a1402586a60d6a007c3952a2d001631b800d008600140128041069e0af425885e30166003c1e4808900f20f2c4d4832101ca2674159804d073e00bc10a88b88113010c2158549057a0d3c08b9399021608cc4c6812d038e09040c6400f804a010c0208005069e12c42f1842b016615842a58549057a003407481c70156071427285e901b2003c044948f01ca425c071825304ae050206cc043001a00140128041085615840648407069e12c42f180e901561a1c0e283f50e8e0af406f8e8f0566161c1cf87cf11e623d4402882726da24640c580d901ae039424440df808603243cd8407087201ec1a784b10bc602cc20182bd0c6e051c0c583bb09020d6ca3795f112ae191c04382ab01be424a0a3c04301560d3c25885e3085602cc2a58549057a06341d8950504a6050400c89568283505c08b40e980f60af4132802f031a0ec4a8280b901b203a44068815089a070c57d40d9848a0362071d0ab0296430a06cc8b9133a0e6410a40ad9296236c0b6406d829201b421c80ad0c46037c1f840ad81ae0394156406d829210e44a2861901b21232020c043000a01043ff800d00da04b405681c70156165427293bd0f621c0411c818c815b01b431b8043000a01043c787ff0362003413d80ad21c64f4c3d887711f5e299c1a983f30dca0bac277824b0486154ca0b40ad8d320b92036c6370086001402087ff001a02b413d806d29a6438c99582e4815b18dc021878f001a071c055895f07ba165434184e50f623ebc3808353041e0bac025c33f0319010631b80430cd21ea402580411f5e589479885a300da0f72048c09109f6186a048d0d709fa448a041c091054901b6017833a808318dc00680430b6a1a64020404b8c6e003402183c908923cfc18085b500831b942f18ef4804b001431b8043004a050409f833f04620104334962506b501063ff80830f1d009631b8043004a49947b54025808606c431b87a90cd20c5c200804107924ddc021842b0a960092020c04303620c5c20086690c6e1ea4215854b057a58949ec802583160ec419d8459058e0aec09940058c6e010c11080ad0cd200142f5802502da01b40178041010610ac200854b031a060419d8295057616c414040418086001405686690bd6012c06480408097033c4d5804a8107050409f804b86a60cfc1754041801a069c31b8043044202b4002802502da01b401788c104ca0c84020819900960f9c07183cb08ce12645768c7912c6315a036c637008625ac0554041815a19a40028221005e3cc419d40258cd217ac02181b1001a10e4020831706a6069c175833f027e033c048845d054900160568669044218dc006877300861a9c1e4844900da4d940a385f3080218440d381c1015651ac041934b28de0a0419d9227004a55b400281ed053a063428f81af061208a40ed90ca835f176c17a81ae8453173c9c593330821051e31b804308920f2403680ad0cd208844989301005e4f84064818d05020cec0c082950e620aec2d840ad8c6e010c0a3875d126200bc0c680ad079211244bb946b24ca45749a582812a0a16844ca40ad828e1d7431b8043045216ac2f380ac8453051c02182bd274618dc3ae8931005e0634110879b04760fcc0b689ab00964994a8282db0675051e31b80430ffe1e3c114833f046208ec0a383f284534fe402186370451088631b80430f52088421582eb27f20cfc114c1c10319088631b87a929a6010c1a5895124ca0b5ca7c86370f52010c1a5895124ca1854498802f031a534c17d82292a0a0d741a882d700da4574a108221050108563eb8214848b22e419482b28453010c31b895129a61ea4932934b05ad076e09482970451070e3eb8ae8833f2c845d98d2b0c5634d20cdc7dd117105f65f280c1175105a61a7896c82874994081410b8356534a071c10b119a03640719020821740240aa90c081ef11941d54081923200d200dc49b003500ee2b8856f1bdd006e01d801b02ce0204085814317a60cfc6d987d101ee36d20a1c18b17ca2fd425287d117ee0ff428f8bf08217006c01d810b1b46062c5f2410b8076006c0b384a502162f4c6d6833f0489042e040801b031612445fa8b89057a149c5f840818102006c0b38491001a06c4085818b005e2f945fb84a5014e18dc09681c701560f745de8657269e15a43838b890cd2534c1a582bd2aee0fa419b93f904d6169a085cc590077059c0cd83b300361f745fa833f007603de24883cc8103) (ReplayFast.packedGroup 6 0x13a498187a080db00040c683c907ae0144002833f079a0bac118809301e615840ba80a702120b9c40c888b08da04ec0ca40018002105c000833700a200141db806d067e0f340a0406d9e72000603d8051000a0c8400082f307360f3419f80d90786571c309806d016e038c07295cf17f503960be83e30942235a071cd931b1612841f1406d87860144002806d11ae00c4093812909420f8c5db8107159d03660cb80018002069c0ee806d01b2014400280e280db06c4028800506720f0c0be94f92782566c072871906961a7c1fc88db00d903968ca919101ca42a2000c051000a101c0648403057a218c092817500020ce40c583c3077651bc44f85d701f6021c89d400180f6014400280f30126042405382e71032203c00080f083bb014400281a7046a0cfc0c581418462038e28f80f280a307b402880190ca9024e31387e10281014600c81ed01c6525c045834f03da077419c833700320f24118818b07864bf408b86ef04da0f2c049850727b253740288e3e83bb022c0f680dd03e103ce07987e103b907c625c80e281bf037c28a41ed83e212e43cf879d03da06c41a789550191037600380dc83e31e7c04d81ed8a4a06820eec7d31b79076e1b0875283b3053c1ec41d7816a322a0e3ce170a4e384207fc13f2a1a03fc18b41c5a02a055c80541c389060d220a3c7d9028d070605a8db0837b142498141af885a055c0a891328353022c08141a38fc223c20d0c3b7006e069a0cec7d31c1d066e18d92790b020b220ccc4cd02b506461d483890321062612e83ad04b60d8c0f292cf034101ceaae80730bad0446225811082ff4a7410e4175803631fc3e98c828037006c0028c5e82bb01341e580e51351020e18b81a7015e020a06bd0b72276035c8d9401b803605d4017815d01160624305932305ba05fa0c4c02f038218440c4401b82ea057400d834c831352f493e94a302ff1bcc0a44175835205d400281d882fb0a3436786cb241105d60ec852501360eda0aecc83000e1f4c63f40c7870e0ce41d382910ec21d6c06384f11f4505366248ae7028a2dfa0a3c7e118c5050631d8b4082771f4c3f08db4826b12f45648b85014e429a060c74b018104ae09a812a825b102c9ab40fb91961f4c35440f5886a0c5a066c8c50d121a2c58c40c18eaa361a05ac0b5000e030415e82f301ea14bc05a40c1800e03ec1e6833f0656030405a818d0a4e14bc06640fb84fe02d207ac7d11c1d033601780070856069c2648b611c122fc41e8866d03e233bc2ca8268818314d405acc8d014b001404d800d0a51021600280070109026e0028007057a057400d809b014a022c07140a5800e4c8c91991a508fd026e0028007042d02162a2821681030014292405f897604b2021c39b022d00fe0c5813e807b0e9c95b9580806b0d7415840198972001e02184050086022c0218007005e00d436d86e30a6a14941db803d007e025400c827b00be01940608693067e058c80f8e6104e626ac066817f00ea0fb2032cd2d014e2c8a02fcdef014e2d9a01fc043006a058c00386e30dc214d401e803f005e14941db8265092204ec37980b3041a08441af827b2772216c078880f10d2017c0078c5280bf0d1c1bc83771646554c5b3403f805e00fc09d80b306be319201fc09512f100f6003802f0fae00f462b80a715d100f63eb8007005e2ba413284910499006601e899d014a2d72003c043000e050400c82d900be026a00cc05f008614941db8141000e00d401f801900c900fe021924929a217841d083e50c121e6431f403d933a33b2003c33500be00d419f81630086001c49a9233297a525c2348873054616d42d485b3001200fc01e86e708b602042af850701ea0d441ae80b5010a3bd207ac043292e00d419f8873001252f42d9845b02c624d401f923305461b9c040855f0a0e00f42d485b508d24c2c0c4893308de096c77a8355010b00343e18741053a02144ab819b0129021600680430a6a13743298271034502063d6835906d602d477a400780864c2c02f803502c6001c042836106d60d9c0ce84251c89001e19a805f006a0cfc0b18043028e1b740409325234a0f84b1a860b0022001c379818910b603d41b080fb0a12116c2dd87690f3a57f449f40fb8a42144c07d95fd08f1051e021805f064a026e00c803480bf062c01ac043006a0634017805f013610144af808b0752051c0ef8389054e06f408141478166246409dd0031c5e107c2148fff010a3ff204dc18d00be00d436e804323c203a41e78919005e101419181410c3a026ca6895f10a4a05d2074c83108e602ca04dc3cf123208f2040c04326161b8c0fe40358086101404d80cf031a00bc02f895d02fa029c0a0813b016602047fc9007045e00d45ca8bab11961994074413b866a0cbc0c6802f0136010c1c4852509ba091c0518219043e019c26385d9037a104c29e812da60a05a2085c22b03c5026e0c68043080a026c067810b025a3fc4a5f9233027504b602f809b07ea04b45d480a7159904b602f891906be124456480a717ca2fb434985710912224440a85a517761f4410f8bea8137051c04d8043011604b20a3c147019e010c085909f025a271420f90a2828f033c021840504aa0506021808a825b010c20280cf203209540678043080a3fc40eb812d203a478436e86e3203e087474786930299)))) (q (q (ReplayFast.packedGroup 6 0xe2c2a184c90342154c2a880fd060a4dcc060408580360d3c01981a1034e012c1cd80b10e4e0cbca4994b91ea21854112809502d90106019834f190d006e001834f0066068438381a7067e15e400d8e1117e2235c5b08d8b074a05e43ec88211c26213c1cd87371abd006e020801a8103128434491d280370d3c01981a700360e6c2968117016e0cfc09f800308ee2dbc250832f232901061a78033034e006c1cd852d03421c1c19f804117f22efc4a68bc8808300cc1a781a700360e6c2a184c90cae068438383a51e5e0514410884f1ab21cdc6c2401b869e150c01984c90cae012c19f80270416123c0a2801a8067000c197803280771ac438c40338112059c019803b0a4a0d3c19f854d0102036c082815707d20214020802523fd0216025834f067e0cdc3cd879f027e021206dc04b01020d3c0d6833f01b60cdc19c813f232a000429e8e990c624c0403840db8096571c0408175069e0cfc06d91950532038c85b80bf01bb029c07040db8096150c2a68113071e504425989c50365020602595c7067e154c2a8854f0a8613fc0a8814b09fa08d419b8055237649ec938853d037900ee01981670112036c3e980810096571c19f8bf716ce358c1d2803b2c6d02061a7804b067e015419c8733027e1e9404085248067022401980dd01b6147c1cd819c81bb012c04480330672059c19f852501ba049c05f80e3071e227c8a440e3869e012c19f8b0d0226249a070cadb0fa62b7a019c03301ba14fc410881501c2147c6f281ef1ab900ce0b380dd0066038c28f8b6c81c721645764033874a038c422963718fe14ec344803281c7310442c851f1aad038628f8b5e81bb0cfc0b040db867e2fcc5b181270a7e208440a8409067e2fcc1d2804b0af2150c2a695c71c32568433596388113022406d87d91919036e1a781c6811302242938ca8811f023c15740898a4a0d3c19f84a10d12036c10080bf011220943a3880509120fd40388b0d03c1036e1a7804b067e150c06d889701ae149c28f89b715ba2e2401b838b023a229ca5c86151782112408384e923a5036e1a7804b067e036c013929f01624b7c47589b70fb2147c5e08383006e2b745c481070b6e13a48ea40db869e0cfc3a58755179a2b740588bc1020e13fc06d801d0e7e474c27d850b2391036e1a7920b00e2465429e94ee81af0d3c3b340d3867e227a061c32f230d03061e2804a8163012c1d3834f067e154c0df83ff05220e1c199801d229e1fc41e240af869e066a04fc1670795026e80f814f229502561a7833f0049021600087a88107000c2e24081871a0204222879d071d020600087aa804f009c06987d9000600c2013c027027e1dac1e192010f2a02041e192010f2a0ef4017827901de016c90a40818166129c86b40278ed604fc013920d23f6039c16f4027827e1dac01391fb0106484400380810d9631fc3c881c717fe388c044862b049d020e22390430103036c070914d1062435a00fc00302cd006e06088028007000c04080af075200bc05986f303be0abc0c580eb011e43fc9d38258800702bc0c58081015e027c042801b055e03ac001833c8037007c041899d0035020e1af87c4803f02bc0c580dd010202bc01780070136165404f8085012a4f0444f8191003e1a149f7828f0dde50dc91981b10105007e04f8081015e02548bb889f01ba00bc003809b0b2a257c04283a9016a1eb4195849f07060e2c33683fd01620f5408e8025067a1bf437d831f04a2025c00f8091016e42d406b84752179025606e8081015e00bc003809b0b2a02544af809f010a0ea405a81490f2a57c411183bf02462194071832b070619b41fe80b107aa047458680c30679038e003814912be1a149f7817505761bac24c82531d220dba06ec0af006e025405a800702ea12643c49128812b02bc0c580af005e020404f8085016a001c06e80f106560e0c01b81f7012a026c2ca842b29260bec89a885f0932147c6fe409b816a001c045849b05a90216002809b01c60212078c175016a2e446568af9074a164a06ecc97013f03c404f8af901e2037404f87d115f503c600382bd000a118204fc09f01bb02bc003818b005e020424f8383006e229c39286730cda0a1419e84e50b2a1b7c37694cb0311027e0af80af000e08c42bc82bd0362062c04083a9005e02d40d3852702ea1264053845501ba18ac601809f02e22e8c27c819103be0c6483b40dd815e001c15e81a70a4e08c42bc818b029e05545c889b3195902be0c6833f000e0f3405780dc81cb021c3e290c081c701449248e3f0f550206040833f000e0f3407280e3000a037604580dc81cb086c071c18b010103661a584c7042502be002821a8103063406c8081015e026c05a810b0fa230bc34980e316b6147456e40e38b0e0e140c3817481b30204057809b000e0af464c852f195902be003802f019e0cac1fe81f701160522040c02f019e001c040832b06be00340fb8149278202bc06c809503c630bc84c90950d1a049c24340d9819e0364293864281b3149c0514081834e02040d380b50a4e078c6178b911c7a209440294c302e9024eb0880f7200a115c837406da07e05548cc4049809240f2000c051000a00040368339066e0f0c04982f3057a049408b83ca8127062c0b683c9000a024c02683cb0d9e00c4161815d29320ada049c1170a7a) (q (ReplayFast.packedGroup 6 0x74068818b019e571c00b817501f608d48a581af0fc603340828e3d286a0b9a016c01b0059007600b801d106a0abc00695c700690076157800d2b8e007401ac0b3005e0102016c00d0462001cae3808b039e0b2c03c853d09c605a4294401d803a006c0068017007e11a40c593d90462001c16581cf0e7e54a4209401d8036003400b803f055e0ea411880070316571c08980b30722104c3978441124a079c042826528f9003600e87ab001a001401a81130086045c25d811503560c740c583870e6251bc1e4849102ea00e401682af126e12f406780d104ca026c06688770ef20ae201ac01d0f521eac00b803500f2062c9ec962500a900d6006803500a6001400b818b26ee4df407d81ae806b003415780b30752014c002818b006a12041328084806b014c00e87a90f560ee42f5803500ab050c03c40358b52062c00682af0166014c002801705da227c0ba805500be00d202ac3a911d6098a029c01d28421ea43d5800d000a005c3d6838303160e2c1cd872900a64f04a7c95a70f4e0174031867f0c9a07fc006801d0f52508400b818b0f561ca402993c129f20e0c1cd95a70f4e01740319377000a0152031c01b07160cac3d683c70eba133c2ec829e80bb062c00b801d0f521eac394805326ee0e6c39d40558506018c0da405380f249949ec804b87e6040a00ec01b001a001400b8631003a012c029803f00ba10ecadf88b300ca0e0c01b838b07360f1c3268799062e25041de83a900a9019600e8017001a012c029818b106a08dc002817500ca03ec0e282c500ce054c84940658036003400e8017009605d4002803f00ba10ecadf818b106a08dc318822707520abc086947d00bf099403b405d80360034002801d002e012c029818b02ce08dc1e6806f2be5014e0c593768097006c00e800d000a062c03c8447087e53e41e684070082012c157937d00a500f615a89ae805b1a0401789b1051100760068043022605d4002811500ce0102006c017003a0034001802d0976062c98284530a5100b600b802d007a09b420284b905c100f6034818b2aa100b60458078801b00741c192fd001a00b4303860b0116060c26e817a805b006c01b871f079a0e2c062401d8f521eac00b818b003a04fca5281a9293a017403c401d802e062c3d487ab0116007403c805f293a1414081401da7b214344358102802f00743b087a9044e000c00b80c7011618f430686070c1600f41d0845f022e1f243c24017803600743b087a900ca04e400182270f4a062c1d381130c621ec4040823105d60bcc0d8854b005a059c00b8d390e8657dc10492df02ea0754074846b0235020600d801d0ec21ea40328113088e18c411387a508760e84adf81390f620c5c2ac80170e860f1c1c194470f0a572c78f87c901c9005e1c3828f025a005a032c0030a2a032421d845280732e4c3e98b8e803b00740018038803b062c00e80b30de60abc251946b04d601e201cc01b0316007401c82af0082020403c937d0116014c1e683c7088e07d2029c17500a6029c0d780bd163e1f4c0324081808601be0ba8067814e018657b87d315f5014e06e81748083014c0a58061008205444d74053a19205640ab8ff500c2010602091768073062c00e8053020a010c0d38681005e0a2401c806f0a7e208440a82e702e9010eae3804280a7006c0c5801d00f201ec0258383006e0f34ae3839b2b961ca4087944709220994045936b087a014c48c83a5259a3a3a029c061016e1c6431086b100a5018685881512151014e86a84fd2241012e0d38681005e0d5c03781272152055c864402f933a05d200ec3a700962c340408005053200740128053005e0abc03082650782019c04283830cfe1934a238262810b05d403bc681133a0d5c03787930255019e0e581cd047e04f43d881650619018600d802f003a0cd40408299000a2c341d395811a32076c04c859100c2157c0e58992805f00940408005009600bc033805580c62522017c081000a012c01280d10f0a0d043f18585066203340538167023e0994017828302ee18c41e380fa803b009400d83cd04620204002801d11be015403b89472601020600d801d074e081c1338053003208c4a40811080ab006c1e68299003a014c1f9817502360564049402f80361ea4189805303ea1ec426a830b0f560f040178687074e07cc0b68103066a4aac586809706d2098c25e88770d623b2a029c3a7044e1eac3d485eb061607cc081404b803a14e402a9370806700cc09381608083006c118808b2782111c0d9959a806703ec8a5401b869e012c2a180330992000c00d8041010a014c2968337016e045c197808901024c3489a81f481130d3c01980031939014e04a832f0112006c001834f0a8600cc26481a100960cfc96f841d0392014c0b68025113e0c6c1e180ba812b0cbc04480850096006c1d38003069e00cc19f8167012a14ac07487f710bd0256001834f00660cfc06780d10682028c0614089869e00cc0d094930c2a02142a184c90bca1be43a08f512972000c44b804b00360e9c19f854d065e05b434f8089257602b41a080a302ce030a044c0d7069e00cc0d080850a8613242f286f90e8252e419794930c2a05b4044854d0d3e3d4400188970096006c1d3833f0786034c18a80af11560d0405180aa81130214025801b074e000c1a78033034e) (ReplayFast.packedGroup 6 0x324055800f001a195c051806f00be0ddc01140a3801a195c02681a30146016e011827706ee223412f881d02d5013602d804c81731f8402f400f803e029425380cb02d6206440a880f10ce03b405c80cd10b6003c06140cd9b6601bc6d483d319a9003e1bb800e8197383403c8df707a633e2064c0c9168502ae0a3807100de00541cb8821102a017c909806281471f846d4409d97ea2fac5d183d315b9016e3f084708087062c1c18657008600540318071008f051402f4043870600dc2f2865703160e2c3d6832b0176011c02183a9076a02cc253809d288e02242dd864b03ce028c02d95f1005217b403588ab098e07aca8688db1351016e0f385bb0752098c09088c90786016c3588e9d221e17b40a8830721a9016e749910b0bda054418390d08087062c0f180cf00b6018402180b3094e429a023ce1316e22ff40a28dfc8087018402d818b03c6033c023815922f20f0c021916e808f062c06781e300c2016c7698383006e17941c587ad033e407c137916f077a0f0c101804706de02ac06282c081931f8403140c786da53f414d4023804611ea005c27504e200f2001c0030015006e00d8230818b006c06c40c38006113a060c003049d02f600182ee8177006c1e640b780060b3205ac003032501d600d8074812f006c04b40b180061c62057c00307b502b6001869c80b7000c02d40a580060692051c01b11d9028600d889a813f000c354409d8006043a04dc01b0139026600d9572812b000c4754093800628ba048c0031c510226001867e810f000c6dc4085800633da040c00316d901e60018e1e80ef000c5fd407380062f52038c00317fd01be0018dc280db000c620406b8036157a033c00319a501960018b4080c7000c5ba40618006034202fc00318fd017600d82ea80b3174c2f84055800600040f48ada80a7000c327869a80a3006c26393eb294e1442027c139231d013605a8f008097000c02c4049800621da023c32b03a5009e00080268087000c2284041800626c201fc0010ed500f60528c1880770cac2de4039865618e201ac003171d00ce0018af68063000c630402f80063252015c0b51c15007605a8cf0802f02d45b14015816a385a006c32b08f9002e2f28014800f001c065400587220e741f384350e7e070a000c18b001a0cdc19c8051000a059c00095c7002e14b40ba800b00c215bc053801d005600bc0a283650d8a32aa017cd8f0e72358a015c585115e204c40f936d2b62312200ecb8f1726029c2b7865d115e004e40c888b1dce2e1a005c129024e2dfa000c00d0672045c00b8337027e0144002801d0786013400081a702ea002c01881290d8a0532005c017034e003419c811700a20f0c026800500161ae436586c5009201b404385d12335002e28f8c94800300040068339022e005c19b813f00a2007419a83bb077e0f0c00287ad070600dc38f86570f3e00ac017800b00264d24b1282f102061844a45825d00660c9c1168c2c80670fdc0ec402f803653f42678096803b006c00b800d06720cdc9e0801d0f5a0cac1c1803707161c7c1e18657077653f4267802b012d0076017801d001a01440ba8017034e227ca7c8337027e001490e823501f600cc84a80a7019900be006801d10c6005c0d3800100a210f4223889f29f20ce408b8337027e0014181921d046a00bc86a90a90076188200ec017034e00040068051087a227ca7c8337027e0014035809101f600bc13c81908003006c0068051000a059c00b8339066e08c41e6818b022e069c09f809f00021e749198070802f00d400e800d0672005c08b8337031600e40ad948b0332155c2ac8101041e02cc48a851513521e6c01b802e8073006c00683bf0786062c01a801d0752005c028800506720cdc01c95bf007a145418b80ff27b256542ac825d026623ac459804a807b00e400683bf0786062c01a801d07520ce400b811700a2001419b879b0f3a175c01b8103106a20c49d1817f005e26a201cc00d077e0f0c0c58035003a0ea419c8017022e014400283370806100401e80390f36175c01b95f1106205d4174899d135100f641a8237260e097405081330d3500e600d800d00a2100c1df83c3031600d400e83a90672005c08b8005066e027c03988c70a2610ec21a88710aae156408089410f42083c0f28ddf0166013a01ac01d075200340288005066e062c1e19377113e192416981e70bae0974a118514803b062c25e80cf001a014400280d10672005c08b8337003a4ddc11b802d019a0cc40538ff102aa424a016d01f02aa44f200ec00d00a200140688339002e045c01a80cd0662029c01694f9013e006c00680510672005c08b800501a200d40668331014e00b405982cf03a20cdc00e85150a2207ec3cd879d0aae15641e183bf077624ac21b8847040a011a01ad14b029644f2016d0950296424a00ec00d00a200140688339002e045c21e809b0786013435c8876802f006c00680510462005c9f5840d0f3610d41ce40178036131c118834b001a0ce4028811309d6104c3cd80f4801b006c0068231000e007400b802d007e03440c580cf2b8e12e411b81130826110c3c2817501f603340e280a7037500b600d801d001a062c0678231000e571c0168035081a034421e843b00f206cc0ba80fb04d6026c06680a7007900d600695c7034e006c0068231000e))) (q (ReplayFast.packedGroup 6 0x445648035170a004c006865707062e4a009c0050ade0b9c0538012801700142648ad717e22efc0058be6804b001400087d900ed008e05780428043000400a801112be0f0c3ca8ebb1c8e0354741401f8f2a023200ec0050006004405780b6801f062c0074019802e229c00f4017800a0004008818b003900560018005002a004400b8001000a005400c80c5003b14bc5c440198006007401087030006001400c801d002200541c1838b00761cd4a4985b301120ed416880cf29f204d2010c011003a00fc37c801500420094112402180063d4200cc0030022007401f86f9003200847a882248043004400e8019007e005403494f122ba063a00cc0032ac2006200ec0050022005400e800f004206fc01183830cae009c56b8bf1177e01145f340278a4e0002011c005000602da010c01500490076045801d074210f415e401d8116005400e801f05e610f4124401f800a000c00a80b6803b000c0458011009e007434281bf02620044199838722ba26f48a7401d8006022c008838305e6179421e8515062e04c437d89bd0e82063c72d828e8033000c34282870716105200bc037016d00560c580108013131c1a5800907460bf417b809680130bfc17c8096800b001403d8022800b001400a800902e6017c0a280170cae1a1c00c80cf030a0e0c00e8040803305cc0c6800500be00540048019005606e4173401980020014010801f00be005c00a8009028a029c011807f00fa02fc268801908761104013909f213a149c2fe827d00b1009e002805f002e1a1c0b980e90091007e0008009017e05cc3ca8027003e45cc0c683c30292006c00480bf0056045489d402b800a0054084802e804f000400181730012033c3ca8005002a02f402f8831014e05148848657031a0f0c1df838325a602b41c083a51a25008e0028015001218ac02f40218a6a000200ec173011d006600a8009017e16242b780a70d862064412816f06863cba00bc015001202fc2c487f527ba0d0c37b8894802b001401940118022000c0a3401180621f74000400f8006015c013400d8fca0002004c1d7000b1f6400040038ee600060018001000a00240c5800d17ea2d9429f851f1042383440a88a71ac207bc6f6400d800a00241c18657031600040068add001e0ed45f58bb30ade029c149400f800200140c5800d013a01c2006c001001a2164640400d800a00241c186570002011c03140098012001400080428013000400480110029002600185852b62209440280bf00124f740ba40098002030400483850d120242004c0010182000cad88821102a11ec0ba40058002086c0008005001e00343f080090702028c66a4009801e0004004804c801f0004064400d914e0004002804d0fc235241be8009819a000400680091b5100160008063000a01e4453806e80170df4004c65700450006005800118ae0024005800f003200040018017003a00f403283810042008c3bb8086803b000c004800b001e005c000801d16ae4d5432b837100462ba200ec51f12222cf200bc00110ba005a00cc39b00022c940368d43014e0f4c65c885d001a195c02d40178a3e097a007c00b00023162005c7e1001e0024005885d000a00aa005c0b90fc2003c00e80a9001600241cd806d0732213400b400f81721f84004839b00da0dcc00780b300322d5c32b8023006500664ce806d065a045c058804a801f00241cd806d06e6000c42e800d0cae147c0118080800b147c001c0030fc2075c0028001076e003c1cd8003003200e41ef87e1065a045c059805f01622674025ce6f133a11542c3805115c202140f7856f10262064450888b009501462c3839904e2250c1ba808110ce20242b388890c8a012e269846c80731f840364019800a00041db800f017600641e38401001a19c41cd803911660b8caf7878301bd000e002800f07360004001806d00be07040258067001a195c02280648097000c0028001076e003c3d987f311f201941cd806d06f6017c054800107be021c2b381c108aa161c04980bb0032057c9b780231026198c40f88a1040213042628073010603e40294003800a003c00083b707be0e6c00186570d56003445c80b518ae19846668ae108c6161c028845502be4dbc2b584c129bd000e00280010096001400780bb003200041db87ad065601540068671078e00e405080830ab2000a02ac005000201ac6d183b7001e0f7c05d839b199a02a408b84ad01660152035c00500020edc0288559099613340358003831a001400083b7001e02ec00c83c708020e6c1ef800d0ce222cc3ae851502320db409b812f030212b4063800300c20a82035c005001e02ec00083b707be0e6c08b84ad016622e402ad0bd21760254a234051800a003c05d801900020edc1ef805110b2020c1e38053172e0f4c02a4053878e0e6c3d6832b0002058c0358117095a02cc4ce80532179020e200809a80a3000462b400f800a00260008082800b0014004800f002a02440318385031602dc1d28d1302e9010e0c580b680231f4c70d400f8fa632b2004c21b000b010c1db80ab0192003c45382bd0032001403780a50e4a1cd419587ad02c6131c035864b1236170caab80890142216c200800900220144a7e83170622108a052c00d0fc20332037c04d00de017c0368377014e0e64011884d0cae0034052400f809a) (q (ReplayFast.packedGroup 3 0xcd40048001000a001c04c8435061d00160088017001e131c009800908e6002c1e1815b04b9000600280010022062c006801500c20b4401687d9013d006600f8000801f002400780108013000400b80110012062c1e1895f003a149c01240098002000c0028011031600241c48017074e0f1415780cf00320084293802300490066001800500223c7c1c180428027006c00b4009802e0d2c008800907860174005c01103160014000800d0a4e14d401284130166246422084268013000400180190022062c00b834b001a004c1df895f0a4e002c1c881f90011004e001800500220e9c24e8042801b00440c58005020a) (ReplayFast.packedGroup 2 0x4400680090316004c00b800f08260e442f580030002469c11b840c8007000c00780170022062c0048835019e4d24af883a3005206dc03a40018006005c006800f0826004c00a80110002001c00283930031001e0018017001e131c00684130026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37351 : (runProg 6 (evenMask 217) (s37351,get4 s37351 0) p37351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h63 h64 h72 h76 h78 h80 h84 h102 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z6723,(R u1 Z3 1)⟩,⟨Z1124,Z4459,Z7351,Z1124⟩,⟨Z1799,Z5308,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z5808 u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3647,Z6854,(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4635 u103 103),Z7735,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1995,(R (R (R Z5387 u20 20) u84 84) u102 102),Z1995,Z1995⟩,⟨(R Z2784 u102 102),Z6056,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4126 u20 20) u78 78) u84 84),Z6976,(R u65 Z452 65)⟩,⟨Z1394,(R Z5091 u78 78),Z1394,Z1394⟩,⟨Z2209,Z5503,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6214,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4274 u20 20) u84 84),Z7141,(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R (R Z5672 u102 102) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u44 Z3060 44),Z6484,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z6746,(R u65 Z32 65)⟩,⟨Z1146,(R Z4519 u102 102),Z7501,Z1146⟩,⟨(R u44 Z1827 44),(R (R Z5330 u20 20) u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2649,Z5848,Z2649,Z2649⟩⟩,⟨⟨Z255,Z3733,Z6893,Z255⟩,⟨Z1315,Z4666,Z7835,Z1315⟩,⟨(R u8 Z2040 8),(R (R Z5406 u20 20) u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6090,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4159 u78 78) u103 103),Z7005,(R u12 Z513 12)⟩,⟨Z1413,(R Z5112 u78 78),Z1413,Z1413⟩,⟨(R u44 Z2247 44),Z5547,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2975,Z6276,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4302 u20 20) u84 84),Z7205,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5218,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),Z5713,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6536,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z6775,(R u65 Z65 65)⟩,⟨Z1177,(R Z4556 u102 102),Z7540,Z1177⟩,⟨Z1856,(R (R Z5348 u20 20) u84 84),Z1856,Z1856⟩,⟨(R Z2679 u84 84),Z5980,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z310 8),Z3811,Z6915,(R u8 Z310 8)⟩,⟨Z1343,Z4716,Z1343,Z1343⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨Z2853,Z6132,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),Z4195,Z7055,(R Z562 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5144 u78 78),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5598,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2996,Z6384,Z2996,Z2996⟩⟩,⟨⟨Z936,Z4343,Z7245,Z936⟩,⟨(R u80 Z1646 80),Z5244,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2518 113),Z5740,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),Z6588,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z6831,(R u1 Z102 1)⟩,⟨Z1199,(R Z4595 u102 102),Z7658,Z1199⟩,⟨Z1936,(R (R Z5369 u20 20) u84 84),Z1936,Z1936⟩,⟨Z2750,Z6016,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z365 8),Z3861,Z6950,(R u8 Z365 8)⟩,⟨Z1362,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1362,Z1362⟩,⟨Z2171,Z5471,Z2171,Z2171⟩,⟨Z2882,Z6180,Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,Z7093,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z5629 u103 103),Z2329,Z2329⟩,⟨Z3035,Z6444,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1076 93),Z4410,Z7311,(R u93 Z1076 93)⟩,⟨Z1735,Z5273,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5783,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6676,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z6729,(R u65 Z20 65)⟩,⟨Z1131,Z4474,Z7371,Z1131⟩,⟨(R Z1813 u103 103),(R (R Z5315 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R Z5817 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3672,Z6870,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R Z4642 u103 103),Z7743,Z1254⟩,⟨Z2000,(R (R (R Z5392 u20 20) u84 84) u103 103),Z2000,Z2000⟩,⟨(R u63 Z2795 63),Z6064,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4134 u78 78),Z6984,(R u12 Z472 12)⟩,⟨Z1401,(R Z5097 u78 78),Z1401,Z1401⟩,⟨Z2232,(R Z5512 u102 102),Z2232,Z2232⟩,⟨Z2947,Z6228,Z2947,Z2947⟩⟩,⟨⟨Z776,(R (R (R Z4280 u20 20) u84 84) u102 102),Z7150,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R Z5678 u102 102),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6496,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z6754,(R u1 Z37 1)⟩,⟨Z1151,Z4527,Z7506,Z1151⟩,⟨(R u44 Z1832 44),(R (R Z5334 u20 20) u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2653 u20 20),Z5869,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z263 8),Z3741,Z6901,(R u8 Z263 8)⟩,⟨Z1324,Z4677,Z1324,Z1324⟩,⟨(R u8 Z2045 8),(R (R Z5412 u20 20) u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,Z6102,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z522 12),(R Z4167 u78 78),Z7013,(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),(R (R Z5118 u78 78) u102 102),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2253 44),(R Z5553 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2983,Z6350,Z2983,Z2983⟩⟩,⟨⟨(R Z905 u20 20),Z4314,Z7210,(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5226 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z5722 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6548,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,Z6797,(R u65 Z69 65)⟩,⟨Z1181,Z4563,Z7544,Z1181⟩,⟨(R Z1865 u108 108),(R (R (R Z5355 u20 20) u84 84) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z5988,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3823,Z6921,(R Z347 u72 72)⟩,⟨Z1347,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5454,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2857 64),Z6140,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4203,Z7060,(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R (R Z5149 u78 78) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z5605,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3000 63),Z6408,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z962,Z4360,Z7257,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z5755 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6610,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z6839,(R u65 Z116 65)⟩,⟨(R u8 Z1204 8),(R Z4606 u102 102),Z7688,(R u8 Z1204 8)⟩,⟨Z1943,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1943,Z1943⟩,⟨Z2756,Z6024,Z2756,Z2756⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3876,Z6955,(R (R u8 Z374 8) u16 16)⟩,⟨Z1380,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1380,Z1380⟩,⟨Z2182,(R Z5476 u102 102),Z2182,Z2182⟩,⟨Z2889,Z6188,Z2889,Z2889⟩⟩,⟨⟨(R Z692 u16 16),Z4242,Z7107,(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5172 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5636,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3047 u127 127),Z6456,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u93 Z1088 93),Z4422,Z7320,(R u93 Z1088 93)⟩,⟨Z1754,(R Z5281 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R Z5791 u102 102) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u64 Z3277 64),Z6684,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z6735,(R u65 Z24 65)⟩,⟨Z1135,Z4487,Z7386,Z1135⟩,⟨Z1818,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z5824 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,Z6878,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z4652,Z7770,(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z5397 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u63 Z2804 63),Z6072,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z505,(R Z4146 u78 78),Z6990,Z505⟩,⟨Z1405,(R Z5102 u78 78),Z1405,Z1405⟩,⟨(R Z2237 u108 108),(R Z5524 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2959,Z6250,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4288 u20 20) u84 84),Z7176,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5205 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z5691,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6512,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z6761,(R u1 Z41 1)⟩,⟨Z1160,Z4538,Z7510,Z1160⟩,⟨(R u44 Z1836 44),(R (R Z5338 u20 20) u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2662,Z5958,Z2662,Z2662⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3767,Z6906,(R (R Z296 u72 72) u102 102)⟩,⟨Z1330,Z4687,Z1330,Z1330⟩,⟨(R u8 Z2050 8),(R Z5422 u102 102),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u64 Z2845 64),Z6116,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z554,(R Z4176 u78 78),Z7029,Z554⟩,⟨(R u12 Z1432 12),(R (R Z5129 u78 78) u102 102),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5560 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2987,Z6364,Z2987,Z2987⟩⟩,⟨⟨Z926,Z4327,Z7228,Z926⟩,⟨(R u93 Z1593 93),Z5231,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z5728 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6556,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6810,Z88⟩,⟨Z1187,Z4575,Z7635,Z1187⟩,⟨(R Z1869 u108 108),(R (R Z5360 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),Z5996,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3843,Z6926,(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R Z5062 u78 78),Z1353,Z1353⟩,⟨Z2136,Z5458,Z2136,Z2136⟩,⟨Z2867,Z6152,Z2867,Z2867⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4214,Z7083,(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1484 93),(R (R (R Z5157 u78 78) u102 102) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5612,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 Z3012 63),Z6418,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z983 u84 84),Z4370,Z7267,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5765 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6620,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z6844,(R u65 Z126 65)⟩,⟨(R u8 Z1215 8),(R Z4611 u102 102),Z7697,(R u8 Z1215 8)⟩,⟨Z1948,(R (R Z5378 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2769,Z6034,Z2769,Z2769⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3881,Z6961,(R (R u8 Z379 8) u16 16)⟩,⟨Z1384,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1384,Z1384⟩,⟨(R Z2186 u108 108),(R Z5484 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2893,Z6194,Z2893,Z2893⟩⟩,⟨⟨Z696,(R (R Z4254 u20 20) u84 84),Z7116,Z696⟩,⟨Z1500,(R Z5180 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z5660,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3051 u127 127),Z6464,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1101,(R Z4438 u103 103),Z7332,Z1101⟩,⟨Z1762,(R Z5286 u103 103),Z1762,Z1762⟩,⟨Z2574,(R Z5796 u102 102),Z2574,Z2574⟩,⟨(R u64 Z3284 64),Z6713,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,Z6739,(R u65 Z28 65)⟩,⟨Z1142,Z4502,Z7492,Z1142⟩,⟨Z1822,(R (R Z5323 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z5833 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3707,Z6889,Z244⟩,⟨(R u93 Z1293 93),Z4660,Z7805,(R u93 Z1293 93)⟩,⟨(R u8 Z2034 8),(R (R Z5401 u20 20) u84 84),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2820,Z6082,Z2820,Z2820⟩⟩,⟨⟨(R Z509 u76 76),(R Z4152 u78 78),Z6996,(R Z509 u76 76)⟩,⟨Z1409,(R (R Z5107 u78 78) u103 103),Z1409,Z1409⟩,⟨Z2241,Z5538,Z2241,Z2241⟩,⟨Z2969,Z6260,Z2969,Z2969⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4296 u20 20) u84 84),Z7183,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5212,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u80 Z2470 80),(R Z5708 u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3080,Z6520,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z6769,(R u1 Z45 1)⟩,⟨Z1170,Z4544,Z7516,Z1170⟩,⟨Z1848,(R (R (R Z5343 u20 20) u84 84) u102 102),Z1848,Z1848⟩,⟨Z2675,Z5966,Z2675,Z2675⟩⟩,⟨⟨Z300,Z3795,Z6911,Z300⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5432,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u64 Z2849 64),Z6124,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z558,(R Z4182 u78 78),Z7042,Z558⟩,⟨Z1452,(R (R Z5139 u78 78) u102 102),Z1452,Z1452⟩,⟨(R u45 Z2297 45),Z5566,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,Z6372,Z2991,Z2991⟩⟩,⟨⟨(R Z931 u84 84),(R Z4336 u102 102),Z7238,(R Z931 u84 84)⟩,⟨Z1637,Z5237,Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z5734,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3176,Z6580,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z6821,(R u1 Z92 1)⟩,⟨Z1195,Z4584,Z7644,Z1195⟩,⟨(R u109 Z1917 109),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2736,Z6008,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z357 8),Z3854,Z6946,(R u8 Z357 8)⟩,⟨Z1357,(R Z5068 u78 78),Z1357,Z1357⟩,⟨(R u44 Z2151 44),(R Z5464 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2873,Z6164,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4219 u102 102),Z7087,(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1488 93),(R (R Z5161 u78 78) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z5619 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3028,Z6432,Z3028,Z3028⟩⟩,⟨⟨Z988,(R Z4388 u102 102),Z7285,Z988⟩,⟨Z1723,(R Z5269 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5775,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6660,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z6850,(R u65 Z130 65)⟩,⟨Z1229,(R Z4616 u102 102),Z7709,Z1229⟩,⟨Z1987,(R (R (R Z5383 u20 20) u84 84) u102 102),Z1987,Z1987⟩,⟨Z2778,Z6048,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3888,Z6971,(R u65 Z440 65)⟩,⟨Z1390,(R (R (R Z5085 u20 20) u78 78) u84 84),Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z5491,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2921 113),Z6202,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4266 u20 20) u84 84),Z7124,(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z5667,Z2382,Z2382⟩,⟨(R u44 Z3055 44),Z6476,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z1114,Z4446,Z7339,Z1114⟩,⟨Z1786,Z5292,Z1786,Z1786⟩,⟨(R u49 Z2578 49),(R Z5800 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,Z6725,(R u1 Z6 1)⟩,⟨Z1125,Z4462,Z7356,Z1125⟩,⟨Z1800,Z5310,Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R Z5811 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3649,Z6857,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4636 u103 103),Z7737,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1996,(R (R (R Z5388 u20 20) u84 84) u102 102),Z1996,Z1996⟩,⟨(R Z2785 u102 102),Z6058,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z455,(R Z4130 u78 78),Z6977,Z455⟩,⟨Z1395,(R Z5092 u78 78),Z1395,Z1395⟩,⟨Z2215,Z5504,Z2215,Z2215⟩,⟨(R u113 Z2939 113),Z6216,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4276 u20 20) u84 84),Z7143,(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),(R (R Z5198 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5673 u102 102),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3061,Z6486,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z6748,(R u65 Z34 65)⟩,⟨Z1147,(R Z4523 u103 103),Z7502,Z1147⟩,⟨Z1828,(R (R (R Z5331 u20 20) u84 84) u102 102),Z1828,Z1828⟩,⟨(R Z2650 u20 20),Z5857,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z258 8),Z3735,Z6895,(R u8 Z258 8)⟩,⟨Z1316,Z4667,Z7840,Z1316⟩,⟨Z2042,(R (R Z5408 u20 20) u84 84),Z2042,Z2042⟩,⟨(R (R Z2838 u103 103) u127 127),Z6092,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4162 u78 78),Z7007,(R u12 Z516 12)⟩,⟨Z1414,(R Z5113 u78 78),Z1414,Z1414⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5549,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2976,Z6278,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4304 u20 20) u84 84),Z7206,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5219,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2492 49),(R (R Z5717 u102 102) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u128 128),Z6538,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6777,(R u65 Z66 65)⟩,⟨Z1178,(R Z4558 u103 103),Z7541,Z1178⟩,⟨Z1857,(R (R Z5352 u20 20) u84 84),Z1857,Z1857⟩,⟨(R Z2680 u84 84),Z5982,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z320,Z3813,Z6918,Z320⟩,⟨Z1344,Z4722,Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2854 64),Z6134,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4196,Z7056,(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5145 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z5599 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,Z6386,Z2997,Z2997⟩⟩,⟨⟨(R Z958 u20 20),Z4350,Z7248,(R Z958 u20 20)⟩,⟨(R u80 Z1649 80),Z5248,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z5747,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),Z6592,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z6833,(R u1 Z103 1)⟩,⟨Z1200,(R Z4599 u102 102),Z7661,Z1200⟩,⟨Z1937,(R (R Z5370 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2753,Z6018,Z2753,Z2753⟩⟩,⟨⟨(R u8 Z366 8),Z3866,Z6951,(R u8 Z366 8)⟩,⟨Z1368,(R (R (R Z5074 u20 20) u78 78) u84 84),Z1368,Z1368⟩,⟨Z2172,(R (R Z5473 u102 102) u103 103),Z2172,Z2172⟩,⟨Z2885,Z6182,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4234,Z7095,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z5630 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,Z6450,Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1077 93),Z4414,Z7312,(R u93 Z1077 93)⟩,⟨Z1736,Z5275,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6678,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z6731,(R u65 Z21 65)⟩,⟨Z1132,(R Z4478 u102 102),Z7373,Z1132⟩,⟨(R Z1814 u103 103),(R (R Z5316 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R Z5819 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3675,Z6872,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R Z4643 u103 103),Z7746,(R u29 Z1255 29)⟩,⟨Z2001,(R (R (R Z5393 u20 20) u84 84) u103 103),Z2001,Z2001⟩,⟨(R u63 Z2796 63),Z6066,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4139 u78 78),Z6986,(R u12 Z475 12)⟩,⟨Z1402,(R Z5098 u78 78),Z1402,Z1402⟩,⟨Z2233,Z5521,Z2233,Z2233⟩,⟨Z2952,Z6238,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4282 u20 20) u84 84) u103 103),Z7165,(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5681 u103 103),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u44 Z3066 44),Z6500,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z6756,(R u1 Z38 1)⟩,⟨Z1154,Z4530,Z7507,Z1154⟩,⟨(R u44 Z1833 44),(R (R Z5335 u20 20) u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2654 u20 20),Z5922,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z267,Z3756,Z6903,Z267⟩,⟨Z1327,Z4682,Z1327,Z1327⟩,⟨(R u8 Z2046 8),(R (R Z5413 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u64 Z2842 64),Z6106,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z531,(R Z4170 u78 78),Z7014,Z531⟩,⟨(R u12 Z1423 12),(R (R Z5119 u78 78) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5556 u102 102),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2984,Z6354,Z2984,Z2984⟩⟩,⟨⟨(R Z906 u20 20),Z4316,Z7212,(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5227 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z5723 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6550,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,Z6798,(R u65 Z70 65)⟩,⟨Z1183,Z4564,Z7553,Z1183⟩,⟨(R Z1866 u108 108),(R (R Z5357 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z5990,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3824,Z6922,(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R Z5058 u78 78),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z5455 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2858 64),Z6146,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4206,Z7064,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1474 29),(R Z5150 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z5608 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3005 63),Z6412,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z979,Z4362,Z7259,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5759 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3228 63),Z6612,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z6840,(R u65 Z117 65)⟩,⟨Z1205,(R Z4607 u102 102),Z7689,Z1205⟩,⟨Z1945,(R (R Z5375 u20 20) u84 84),Z1945,Z1945⟩,⟨Z2757,Z6030,Z2757,Z2757⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3878,Z6956,(R (R u8 Z375 8) u16 16)⟩,⟨Z1381,(R (R (R Z5078 u20 20) u78 78) u84 84),Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R Z5478 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2890 u128 128),Z6189,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4243,Z7109,(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5173 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z5639,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3048 u127 127),Z6458,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z1091,Z4426,Z7321,Z1091⟩,⟨(R Z1759 u102 102),(R Z5282 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z5792 u102 102) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u64 Z3279 64),Z6692,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z6736,(R u65 Z25 65)⟩,⟨Z1137,Z4490,Z7390,Z1137⟩,⟨Z1819,(R (R Z5320 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z5825 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z6884,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4654,Z7774,(R u93 Z1286 93)⟩,⟨Z2031,(R (R Z5398 u20 20) u84 84),Z2031,Z2031⟩,⟨(R u63 Z2807 63),Z6078,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4147 u78 78),Z6992,(R (R Z506 u76 76) u78 78)⟩,⟨Z1406,(R Z5103 u78 78),Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z5526,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2962,Z6252,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4292 u20 20) u84 84),Z7177,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1553,(R (R Z5206 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2435,Z5694,Z2435,Z2435⟩,⟨(R u64 Z3070 64),Z6514,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z6762,(R u1 Z42 1)⟩,⟨Z1161,Z4539,Z7512,Z1161⟩,⟨(R u44 Z1838 44),(R (R Z5340 u20 20) u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,Z5960,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3773,Z6907,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1332,Z4698,Z1332,Z1332⟩,⟨Z2051,(R Z5423 u103 103),Z2051,Z2051⟩,⟨Z2846,Z6118,Z2846,Z2846⟩⟩,⟨⟨Z555,(R Z4178 u78 78),Z7037,Z555⟩,⟨Z1440,(R (R Z5130 u78 78) u103 103),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5562 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2988,Z6366,Z2988,Z2988⟩⟩,⟨⟨Z927,Z4330,Z7230,Z927⟩,⟨Z1606,Z5232,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z5729 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,Z6560,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z6818,(R u1 Z89 1)⟩,⟨Z1190,Z4576,Z7637,Z1190⟩,⟨(R Z1870 u108 108),(R (R Z5361 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),Z5998,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3847,Z6927,(R Z352 u103 103)⟩,⟨Z1354,(R (R Z5064 u78 78) u102 102),Z1354,Z1354⟩,⟨(R u44 Z2138 44),Z5460,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2869,Z6154,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z579 12),Z4215,Z7084,(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R (R Z5158 u78 78) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5615,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3015,Z6420,Z3015,Z3015⟩⟩,⟨⟨(R Z984 u84 84),Z4374,Z7268,(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5766 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6624,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z6845,(R u65 Z127 65)⟩,⟨(R u8 Z1217 8),(R Z4612 u102 102),Z7703,(R u8 Z1217 8)⟩,⟨Z1950,(R (R Z5379 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2771,Z6036,Z2771,Z2771⟩⟩,⟨⟨Z406,Z3884,Z6962,Z406⟩,⟨Z1385,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1385,Z1385⟩,⟨Z2187,(R Z5485 u103 103),Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6196,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,(R (R Z4258 u20 20) u84 84),Z7120,Z724⟩,⟨(R u29 Z1501 29),(R Z5183 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z5663 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,Z6470,Z3052,Z3052⟩⟩,⟨⟨Z1107,(R Z4439 u103 103),Z7334,Z1107⟩,⟨(R Z1763 u102 102),(R Z5288 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2575,(R Z5797 u102 102),Z2575,Z2575⟩,⟨(R u64 Z3290 64),Z6714,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,Z6740,(R u65 Z29 65)⟩,⟨Z1143,Z4506,Z7493,Z1143⟩,⟨(R u44 Z1823 44),(R (R Z5324 u20 20) u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2626,(R Z5835 u103 103),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3719,Z6890,Z247⟩,⟨Z1304,Z4662,Z7806,Z1304⟩,⟨(R u8 Z2037 8),(R (R Z5403 u20 20) u84 84),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6084,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4155 u78 78) u102 102),Z7001,(R Z510 u78 78)⟩,⟨Z1410,(R Z5108 u78 78),Z1410,Z1410⟩,⟨(R u44 Z2243 44),(R Z5542 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2970,Z6264,Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4297 u20 20) u84 84),Z7184,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5213 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),(R Z5709 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3082,Z6524,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z6771,(R u65 Z62 65)⟩,⟨Z1172,Z4546,Z7523,Z1172⟩,⟨Z1850,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1850,Z1850⟩,⟨(R Z2676 u84 84),Z5968,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z303 8),Z3797,Z6912,(R u8 Z303 8)⟩,⟨Z1337,Z4710,Z1337,Z1337⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5433,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2850,Z6126,Z2850,Z2850⟩⟩,⟨⟨(R Z559 u76 76),(R Z4183 u78 78),Z7045,(R Z559 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5140 u78 78) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z5573,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,Z6378,Z2993,Z2993⟩⟩,⟨⟨(R Z932 u84 84),(R Z4338 u103 103),Z7240,(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5238 u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z5735,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3183 u61 61),Z6582,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,Z6823,(R u1 Z99 1)⟩,⟨Z1196,(R (R Z4591 u102 102) u103 103),Z7646,Z1196⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5366 u20 20) u84 84),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2742,Z6010,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z359 8),Z3855,Z6947,(R u8 Z359 8)⟩,⟨Z1358,(R Z5069 u78 78),Z1358,Z1358⟩,⟨Z2156,(R Z5465 u103 103),Z2156,Z2156⟩,⟨Z2876,Z6170,Z2876,Z2876⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4223 u103 103),Z7089,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5162 u78 78) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z5620 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,Z6434,Z3029,Z3029⟩⟩,⟨⟨Z1042,(R Z4392 u103 103),Z7308,Z1042⟩,⟨Z1730,Z5270,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z5776,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6664,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z6851,Z141⟩,⟨Z1231,(R Z4623 u103 103),Z7710,Z1231⟩,⟨Z1989,(R (R (R Z5384 u20 20) u84 84) u102 102),Z1989,Z1989⟩,⟨(R Z2781 u102 102),Z6050,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3935,Z6972,(R u65 Z441 65)⟩,⟨Z1391,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1391,Z1391⟩,⟨(R u44 Z2197 44),Z5492,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2927 113),Z6204,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4270 u20 20) u84 84),Z7126,(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z5668,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3057 64),Z6478,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1116,Z4450,Z7341,Z1116⟩,⟨Z1788,Z5299,Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R Z5803 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,Z6720,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z6726,(R u1 Z18 1)⟩,⟨Z1127,Z4463,Z7360,Z1127⟩,⟨Z1811,(R (R Z5313 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R Z5812 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3651,Z6858,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4639 u103 103),Z7739,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1998,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1998,Z1998⟩,⟨(R Z2786 u102 102),Z6060,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z459,(R Z4131 u78 78),Z6980,Z459⟩,⟨Z1396,(R (R Z5093 u78 78) u102 102),Z1396,Z1396⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨Z2942,Z6220,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4277 u20 20) u84 84) u102 102),Z7146,(R u80 Z758 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z5674 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u44 Z3062 44),Z6488,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z6752,Z35⟩,⟨Z1148,(R Z4524 u103 103),Z7503,Z1148⟩,⟨(R u44 Z1829 44),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2651 u20 20),Z5863,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z261 8),Z3738,Z6896,(R u8 Z261 8)⟩,⟨Z1321,Z4668,Z7844,Z1321⟩,⟨(R u8 Z2043 8),(R (R Z5409 u20 20) u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6094,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4163 u78 78),Z7010,(R u12 Z518 12)⟩,⟨(R u12 Z1416 12),(R Z5116 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5551 u102 102) u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2978,Z6284,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4306 u20 20) u84 84),Z7207,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5220,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2493 49),(R Z5718 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6540,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z6794,(R u65 Z67 65)⟩,⟨Z1179,(R Z4559 u103 103),Z7542,Z1179⟩,⟨Z1860,(R (R Z5353 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2681,Z5984,Z2681,Z2681⟩⟩,⟨⟨Z340,Z3816,Z6919,Z340⟩,⟨Z1345,Z4723,Z1345,Z1345⟩,⟨(R u45 Z2089 45),(R Z5445 u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2855 64),Z6136,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z564,Z4198,Z7057,Z564⟩,⟨(R u29 Z1469 29),(R Z5146 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5601,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,Z6402,Z2998,Z2998⟩⟩,⟨⟨(R Z959 u20 20),Z4356,Z7249,(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5249 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z5753 u102 102) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),Z6596,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z6834,(R u1 Z104 1)⟩,⟨Z1201,(R Z4602 u102 102),Z7676,Z1201⟩,⟨Z1940,(R (R Z5371 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2754,Z6020,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z369 8),Z3868,Z6953,(R u8 Z369 8)⟩,⟨Z1369,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1369,Z1369⟩,⟨Z2179,(R Z5474 u102 102),Z2179,Z2179⟩,⟨(R Z2887 u128 128),Z6184,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4239,Z7096,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5169 u78 78) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5632,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3045,Z6452,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1082 93),Z4415,Z7314,(R u93 Z1082 93)⟩,⟨Z1752,(R (R Z5277 u102 102) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z5789 u102 102) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u64 Z3275 64),Z6680,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z6732,(R u65 Z22 65)⟩,⟨Z1133,(R Z4479 u102 102),Z7375,Z1133⟩,⟨Z1815,(R (R Z5317 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z5820 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3679,Z6875,(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),(R Z4644 u103 103),Z7757,(R u29 Z1261 29)⟩,⟨Z2002,(R (R (R Z5394 u20 20) u84 84) u103 103),Z2002,Z2002⟩,⟨Z2797,Z6068,Z2797,Z2797⟩⟩,⟨⟨Z478,(R Z4142 u78 78),Z6987,Z478⟩,⟨Z1403,(R Z5099 u78 78),Z1403,Z1403⟩,⟨Z2235,Z5522,Z2235,Z2235⟩,⟨Z2953,Z6246,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7168,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z5683 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3067,Z6504,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z6758,(R u1 Z39 1)⟩,⟨Z1155,Z4531,Z7508,Z1155⟩,⟨Z1834,(R (R Z5336 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2659,Z5954,Z2659,Z2659⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3763,Z6904,(R (R Z294 u72 72) u78 78)⟩,⟨Z1328,Z4683,Z1328,Z1328⟩,⟨(R u8 Z2048 8),(R (R Z5415 u20 20) u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2843,Z6108,Z2843,Z2843⟩⟩,⟨⟨Z550,(R Z4174 u78 78),Z7022,Z550⟩,⟨(R u12 Z1425 12),(R Z5121 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5557 u102 102),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2985,Z6356,Z2985,Z2985⟩⟩,⟨⟨(R Z907 u20 20),Z4318,Z7216,(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),Z5228,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z5725 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6552,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z6801,(R u65 Z71 65)⟩,⟨Z1184,Z4567,Z7559,Z1184⟩,⟨Z1867,(R (R Z5358 u20 20) u84 84),Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z5992,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,Z6923,(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z5059 u78 78),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5456 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z573 12),Z4210,Z7066,(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R Z5151 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5610,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 Z3006 63),Z6414,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z980,Z4363,Z7263,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5762 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u63 Z3229 63),Z6614,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z6842,(R u65 Z118 65)⟩,⟨(R u8 Z1209 8),(R Z4608 u102 102),Z7692,(R u8 Z1209 8)⟩,⟨Z1946,(R (R Z5376 u20 20) u84 84),Z1946,Z1946⟩,⟨Z2762,Z6032,Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3879,Z6957,(R (R u8 Z377 8) u16 16)⟩,⟨Z1382,(R (R (R (R Z5079 u20 20) u78 78) u84 84) u102 102),Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R Z5479 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2891 u128 128),Z6190,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4246,Z7110,(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5174 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5653,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3049,Z6460,Z3049,Z3049⟩⟩,⟨⟨Z1095,Z4427,Z7328,Z1095⟩,⟨(R Z1760 u102 102),(R Z5283 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),(R (R Z5793 u102 102) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u64 Z3281 64),Z6696,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z6737,(R u65 Z26 65)⟩,⟨Z1138,Z4494,Z7393,Z1138⟩,⟨(R u44 Z1820 44),(R (R Z5321 u20 20) u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),(R Z5828 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,Z6885,(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z4656,Z7785,(R u93 Z1287 93)⟩,⟨Z2032,(R (R Z5399 u20 20) u84 84),Z2032,Z2032⟩,⟨Z2810,Z6080,Z2810,Z2810⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4150 u78 78),Z6993,(R (R Z507 u76 76) u78 78)⟩,⟨Z1407,(R Z5104 u78 78),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z5528,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2965,Z6254,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4294 u20 20) u84 84),Z7180,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5695,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6516,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z6767,(R u1 Z43 1)⟩,⟨Z1167,Z4540,Z7513,Z1167⟩,⟨Z1845,(R (R Z5341 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2668,Z5962,Z2668,Z2668⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3793,Z6908,(R (R Z298 u78 78) u102 102)⟩,⟨Z1333,Z4700,Z1333,Z1333⟩,⟨Z2073,Z5424,Z2073,Z2073⟩,⟨Z2847,Z6120,Z2847,Z2847⟩⟩,⟨⟨Z556,(R Z4179 u78 78),Z7039,Z556⟩,⟨Z1443,(R Z5132 u78 78),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5563 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2989,Z6368,Z2989,Z2989⟩⟩,⟨⟨Z928,Z4332,Z7232,Z928⟩,⟨(R u64 Z1624 64),Z5233,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),(R Z5730 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3169 64),Z6564,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z6819,(R u1 Z90 1)⟩,⟨Z1193,Z4579,Z7641,Z1193⟩,⟨(R u45 Z1873 45),(R (R Z5363 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6000,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),Z3848,Z6928,(R u8 Z354 8)⟩,⟨Z1355,(R (R Z5065 u78 78) u103 103),Z1355,Z1355⟩,⟨Z2144,Z5461,Z2144,Z2144⟩,⟨Z2870,Z6156,Z2870,Z2870⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4216,Z7085,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1486 93),(R (R Z5159 u78 78) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z5617 u102 102) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3018 63),Z6428,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z985 u84 84),Z4378,Z7270,(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z5770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6654,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z6846,(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),(R Z4614 u102 102),Z7706,(R u8 Z1221 8)⟩,⟨Z1983,(R (R Z5380 u20 20) u84 84),Z1983,Z1983⟩,⟨Z2773,Z6038,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z6965,(R u1 Z408 1)⟩,⟨Z1388,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R Z5486 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2901 49),Z6198,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4260 u20 20) u84 84),Z7122,(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5187 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z5664 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3053 64),Z6472,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1108,Z4442,Z7335,Z1108⟩,⟨Z1765,(R Z5289 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z5798 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,Z6715,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,Z6742,(R u65 Z30 65)⟩,⟨Z1144,Z4515,Z7495,Z1144⟩,⟨Z1825,(R (R Z5325 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2628,Z5840,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z250 8),Z3726,Z6891,(R u8 Z250 8)⟩,⟨Z1307,Z4663,Z7810,Z1307⟩,⟨Z2038,(R (R Z5404 u20 20) u84 84),Z2038,Z2038⟩,⟨(R Z2835 u127 127),Z6086,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4156 u78 78) u102 102),Z7003,(R (R Z511 u76 76) u78 78)⟩,⟨Z1411,(R Z5109 u78 78),Z1411,Z1411⟩,⟨(R u44 Z2244 44),(R Z5543 u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2972,Z6272,Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4298 u20 20) u84 84),Z7203,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5214 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5710,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3087,Z6528,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z6773,(R u65 Z63 65)⟩,⟨Z1173,Z4547,Z7531,Z1173⟩,⟨Z1851,(R (R Z5345 u20 20) u84 84),Z1851,Z1851⟩,⟨(R Z2677 u84 84),Z5974,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z308 8),Z3799,Z6913,(R u8 Z308 8)⟩,⟨Z1341,Z4714,Z1341,Z1341⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5434 u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2851 64),Z6128,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4190 u20 20) u84 84),Z7049,(R Z560 u76 76)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5141 u78 78),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z5581,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,Z6380,Z2994,Z2994⟩⟩,⟨⟨(R Z933 u84 84),(R Z4340 u103 103),Z7242,(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5239 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z5736,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3202,Z6584,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,Z6829,(R u1 Z100 1)⟩,⟨Z1197,(R (R Z4592 u102 102) u103 103),Z7652,Z1197⟩,⟨Z1930,(R (R Z5367 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2748,Z6012,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z360 8),Z3856,Z6948,(R u8 Z360 8)⟩,⟨Z1359,(R Z5070 u78 78),Z1359,Z1359⟩,⟨Z2161,Z5466,Z2161,Z2161⟩,⟨Z2878,Z6172,Z2878,Z2878⟩⟩,⟨⟨Z618,Z4226,Z7091,Z618⟩,⟨(R u93 Z1490 93),(R (R Z5163 u78 78) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z5625 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,Z6436,Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1044 29),Z4394,Z7309,(R u29 Z1044 29)⟩,⟨Z1733,Z5271,Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z5777,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6668,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3644,Z6852,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1236,(R Z4626 u103 103),Z7725,Z1236⟩,⟨Z1990,(R (R (R Z5385 u20 20) u84 84) u102 102),Z1990,Z1990⟩,⟨Z2782,Z6052,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u78 78),Z6973,(R u65 Z446 65)⟩,⟨Z1392,(R Z5088 u78 78),Z1392,Z1392⟩,⟨(R u44 Z2198 44),Z5495,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2928 113),Z6210,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R (R Z4272 u20 20) u84 84),Z7129,Z750⟩,⟨(R u29 Z1506 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5669,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6480,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z1119,Z4454,Z7344,Z1119⟩,⟨Z1789,Z5300,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z5804 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3325,Z6721,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z6727,(R u65 Z19 65)⟩,⟨Z1128,Z4470,Z7362,Z1128⟩,⟨(R Z1812 u103 103),(R (R Z5314 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R Z5814 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3671,Z6861,(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4640 u103 103),Z7742,(R (R Z1253 u72 72) u84 84)⟩,⟨Z1999,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1999,Z1999⟩,⟨Z2787,Z6062,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),(R Z4132 u78 78),Z6982,(R u12 Z471 12)⟩,⟨Z1400,(R Z5096 u78 78),Z1400,Z1400⟩,⟨Z2230,Z5511,Z2230,Z2230⟩,⟨Z2946,Z6224,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4278 u20 20) u84 84) u102 102),Z7148,(R u80 Z759 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5677 u102 102),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 Z3063 64),Z6494,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z6753,(R u1 Z36 1)⟩,⟨Z1149,Z4526,Z7504,Z1149⟩,⟨Z1830,(R (R Z5333 u20 20) u84 84),Z1830,Z1830⟩,⟨(R Z2652 u20 20),Z5864,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z262 8),Z3739,Z6897,(R u8 Z262 8)⟩,⟨Z1322,Z4676,Z7846,Z1322⟩,⟨Z2044,(R (R Z5410 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2840,Z6096,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z519 12),(R Z4166 u78 78),Z7012,(R u12 Z519 12)⟩,⟨Z1417,(R Z5117 u78 78),Z1417,Z1417⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5552 u102 102),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2979,Z6286,Z2979,Z2979⟩⟩,⟨⟨Z883,(R (R Z4308 u20 20) u84 84),Z7209,Z883⟩,⟨(R u93 Z1580 93),Z5225,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z5719 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),Z6546,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z6796,(R u65 Z68 65)⟩,⟨Z1180,(R Z4560 u103 103),Z7543,Z1180⟩,⟨Z1863,(R (R (R Z5354 u20 20) u84 84) u102 102),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z5986,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3821,Z6920,Z343⟩,⟨Z1346,Z4724,Z1346,Z1346⟩,⟨(R u109 Z2110 109),Z5452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z6138,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z567 12),Z4202,Z7059,(R u12 Z567 12)⟩,⟨(R u29 Z1470 29),(R (R Z5148 u78 78) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5602,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6404,Z2999,Z2999⟩⟩,⟨⟨(R Z960 u20 20),Z4358,Z7251,(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z5754 u102 102),Z2522,Z2522⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z6835,(R u65 Z115 65)⟩,⟨Z1203,(R Z4604 u102 102),Z7680,Z1203⟩,⟨Z1941,(R (R (R Z5373 u20 20) u84 84) u102 102),Z1941,Z1941⟩,⟨Z2755,Z6022,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z372 8),Z3875,Z6954,(R u8 Z372 8)⟩,⟨Z1375,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1375,Z1375⟩,⟨Z2180,(R Z5475 u102 102),Z2180,Z2180⟩,⟨(R Z2888 u128 128),Z6186,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4240,Z7103,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5633,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3046 u127 127),Z6454,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u93 Z1083 93),Z4416,Z7315,(R u93 Z1083 93)⟩,⟨Z1753,(R Z5279 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R (R Z5790 u102 102) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u64 Z3276 64),Z6682,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6734,(R u65 Z23 65)⟩,⟨Z1134,Z4486,Z7384,Z1134⟩,⟨(R Z1817 u103 103),(R (R (R Z5318 u20 20) u84 84) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R Z5821 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z6876,(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),Z4651,Z7761,(R u29 Z1267 29)⟩,⟨Z2003,(R (R (R Z5395 u20 20) u84 84) u103 103),Z2003,Z2003⟩,⟨(R u63 Z2801 63),Z6070,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z495,(R Z4143 u78 78),Z6988,Z495⟩,⟨Z1404,(R Z5100 u78 78),Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R Z5523 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2958,Z6248,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4286 u20 20) u84 84),Z7174,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R Z5685 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u44 Z3068 44),Z6510,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z6760,(R u1 Z40 1)⟩,⟨Z1158,Z4537,Z7509,Z1158⟩,⟨(R u44 Z1835 44),(R (R Z5337 u20 20) u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2660,Z5956,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3765,Z6905,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1329,Z4686,Z1329,Z1329⟩,⟨(R u8 Z2049 8),Z5418,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2844,Z6114,Z2844,Z2844⟩⟩,⟨⟨Z551,(R Z4175 u78 78),Z7028,Z551⟩,⟨(R u12 Z1429 12),(R Z5128 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5559 u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2986,Z6362,Z2986,Z2986⟩⟩,⟨⟨Z908,Z4322,Z7227,Z908⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z5726 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6554,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3564,Z6802,Z87⟩,⟨Z1186,Z4568,Z7625,Z1186⟩,⟨(R Z1868 u108 108),(R (R Z5359 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),Z5994,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3839,Z6924,(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,(R Z5061 u78 78),Z1350,Z1350⟩,⟨Z2133,Z5457,Z2133,Z2133⟩,⟨(R u64 Z2860 64),Z6150,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4211,Z7082,(R u44 (R u12 Z574 12) 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5155 u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z5611,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,Z6416,Z3009,Z3009⟩⟩,⟨⟨Z981,Z4364,Z7266,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5764 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6616,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z6843,(R u65 Z125 65)⟩,⟨(R u8 Z1211 8),(R Z4610 u102 102),Z7693,(R u8 Z1211 8)⟩,⟨Z1947,(R (R Z5377 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2764,Z6033,Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3880,Z6959,(R (R u8 Z378 8) u16 16)⟩,⟨Z1383,(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),Z1383,Z1383⟩,⟨(R Z2185 u108 108),(R Z5482 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2892 u128 128),Z6192,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4247,Z7114,(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5179 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5656,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3050 u127 127),Z6462,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1096,(R Z4434 u102 102),Z7330,Z1096⟩,⟨(R Z1761 u102 102),(R Z5285 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z5794 u102 102) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u64 Z3282 64),Z6704,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z6738,(R u65 Z27 65)⟩,⟨Z1140,Z4498,Z7489,Z1140⟩,⟨Z1821,(R (R Z5322 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z5832 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,Z6887,(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z4659,Z7789,(R u93 Z1292 93)⟩,⟨Z2033,(R (R Z5400 u20 20) u84 84),Z2033,Z2033⟩,⟨Z2817,Z6081,Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4151 u78 78),Z6995,(R (R Z508 u76 76) u78 78)⟩,⟨Z1408,(R (R Z5106 u78 78) u102 102),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z5532,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2967,Z6256,Z2967,Z2967⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4295 u20 20) u84 84),Z7182,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5211,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5702,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u44 Z3072 44),Z6518,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z6768,(R u1 Z44 1)⟩,⟨Z1169,Z4542,Z7514,Z1169⟩,⟨Z1847,(R (R Z5342 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2671,Z5964,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3794,Z6909,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1335,Z4702,Z1335,Z1335⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5427,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u64 Z2848 64),Z6122,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z557,(R Z4180 u78 78),Z7041,Z557⟩,⟨Z1446,(R Z5135 u78 78),Z1446,Z1446⟩,⟨(R u44 Z2263 44),(R Z5564 u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2990,Z6370,Z2990,Z2990⟩⟩,⟨⟨(R Z930 u84 84),(R Z4334 u102 102),Z7234,(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),Z5235,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z5733,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3173 64),Z6572,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z6820,(R u1 Z91 1)⟩,⟨Z1194,Z4583,Z7643,Z1194⟩,⟨(R u45 Z1885 45),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2734,Z6006,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z356 8),Z3850,Z6930,(R u8 Z356 8)⟩,⟨Z1356,(R Z5067 u78 78),Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z5462,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2872,Z6160,Z2872,Z2872⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4218 u102 102),Z7086,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1487 93),(R (R Z5160 u78 78) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z5618 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3023,Z6430,Z3023,Z3023⟩⟩,⟨⟨(R Z986 u84 84),(R Z4386 u102 102),Z7279,(R Z986 u84 84)⟩,⟨Z1712,(R Z5268 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z5772,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6656,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z6848,(R u65 Z129 65)⟩,⟨(R Z1223 u20 20),(R Z4615 u102 102),Z7707,(R Z1223 u20 20)⟩,⟨Z1984,(R (R (R (R Z5382 u20 20) u84 84) u102 102) u103 103),Z1984,Z1984⟩,⟨Z2775,Z6046,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z6966,(R u65 Z434 65)⟩,⟨Z1389,(R (R (R Z5084 u20 20) u78 78) u84 84),Z1389,Z1389⟩,⟨Z2189,Z5490,Z2189,Z2189⟩,⟨(R Z2916 u61 61),Z6200,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4262 u20 20) u84 84),Z7123,(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5188 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5666,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3054,Z6474,Z3054,Z3054⟩⟩,⟨⟨Z1111,Z4443,Z7337,Z1111⟩,⟨Z1770,(R Z5290 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2577 49),(R Z5799 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,Z6718,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,Z6744,(R u65 Z31 65)⟩,⟨Z1145,(R Z4518 u102 102),Z7496,Z1145⟩,⟨(R u44 Z1826 44),(R (R Z5329 u20 20) u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2639,Z5847,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z251 8),Z3729,Z6892,(R u8 Z251 8)⟩,⟨Z1309,Z4664,Z7813,Z1309⟩,⟨(R u8 Z2039 8),(R (R Z5405 u20 20) u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2836 u103 103),Z6088,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4158 u78 78) u103 103),Z7004,Z512⟩,⟨Z1412,(R Z5111 u78 78),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5545,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2973,Z6274,Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4300 u20 20) u84 84),Z7204,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5216,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),Z5711,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,Z6534,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z6774,(R u65 Z64 65)⟩,⟨Z1175,(R Z4555 u102 102),Z7533,Z1175⟩,⟨Z1854,(R (R Z5347 u20 20) u84 84),Z1854,Z1854⟩,⟨(R Z2678 u84 84),Z5978,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z309 8),Z3800,Z6914,(R u8 Z309 8)⟩,⟨Z1342,Z4715,Z1342,Z1342⟩,⟨(R (R Z2082 u72 72) u102 102),Z5440,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2852,Z6130,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u76 76),Z4194,Z7054,(R Z561 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5142 u78 78),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2306 45),Z5588,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,Z6382,Z2995,Z2995⟩⟩,⟨⟨Z934,Z4342,Z7244,Z934⟩,⟨(R u80 Z1644 80),Z5241,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2517 113),Z5739,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3205 u128 128),Z6586,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,Z6830,(R u1 Z101 1)⟩,⟨Z1198,(R Z4594 u102 102),Z7654,Z1198⟩,⟨Z1931,(R (R Z5368 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2749,Z6014,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z363 8),Z3857,Z6949,(R u8 Z363 8)⟩,⟨Z1360,(R Z5071 u78 78),Z1360,Z1360⟩,⟨Z2170,Z5469,Z2170,Z2170⟩,⟨Z2879,Z6178,Z2879,Z2879⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,Z7092,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5626 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z6440,Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1070 93),Z4402,Z7310,(R u93 Z1070 93)⟩,⟨Z1734,Z5272,Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z5779,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6674,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3645,Z6853,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1242,(R Z4627 u103 103),Z7733,Z1242⟩,⟨Z1994,(R (R (R Z5386 u20 20) u84 84) u102 102),Z1994,Z1994⟩,⟨(R Z2783 u102 102),Z6054,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4123 u78 78),Z6974,(R u65 Z447 65)⟩,⟨Z1393,(R Z5090 u78 78),Z1393,Z1393⟩,⟨(R u44 Z2199 44),Z5499,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4273 u20 20) u84 84),Z7137,(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5670,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3059 64),Z6482,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1122,Z4458,Z7345,Z1122⟩,⟨Z1791,Z5307,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R Z5807 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3326,Z6722,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37351 ok37351)
