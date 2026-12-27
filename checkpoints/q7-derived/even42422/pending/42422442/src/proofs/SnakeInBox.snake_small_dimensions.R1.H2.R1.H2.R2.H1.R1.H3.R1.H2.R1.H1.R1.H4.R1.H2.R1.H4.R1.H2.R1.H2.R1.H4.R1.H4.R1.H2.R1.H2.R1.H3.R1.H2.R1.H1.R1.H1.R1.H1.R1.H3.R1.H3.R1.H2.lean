import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 9002902928456405270596) (lf 57349)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 698140414741495816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 891809492638416908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759956) (lf 7895990176750040891422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1044920335634071572) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 8707691943194918322190) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408787) (lf 14227767312) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 1144030862041055272) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1130534360702631992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 6789140491931134230550) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528357437477) (lf 954875276826345488) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 936845490657034278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 13086556176) (lf 129755660517446) (lf 1335443)) (node (lf 97318524477583) (lf 116561118134336) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 8560172032700990390284) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 112161125400616) (lf 1155085) (lf 1155085)) (node (lf 12282388647) (lf 9150449838557864919070) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269653364884) (lf 1130531059885998102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16711999671) (lf 6124994653782087483412) (lf 16711999671) (lf 16711999671))) (node (node (lf 14429642899) (lf 1144001175226662928) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 9371765739143089799212) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 8560172038198548529174) (lf 3260681) (lf 3260681))) (node (node (lf 56628003282983) (lf 112160789856286) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 8707691939896383438856) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 9003056034351061729318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 136353133035596) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 1130531059214909452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906513073) (lf 7305577264003856629774) (lf 15906513073) (lf 15906513073))) (node (node (lf 3154255887) (lf 819754099167117364) (lf 3154255887) (lf 3154255887)) (node (lf 11511308769138242404404) (lf 954858784151683112) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 5839167561) (lf 1130511269750145062) (lf 5839167561) (lf 5839167561)) (node (lf 8121131113) (lf 7674593213570546450452) (lf 8121131113) (lf 8121131113))) (node (node (lf 1515671) (lf 1116987273641295888) (lf 1515671) (lf 1515671)) (node (lf 12953575607) (lf 9371765740242601426990) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 9002758795676143108132) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174537) (lf 15033172008) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 6051171644292049518604) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 1062958375522631750) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764852231) (lf 13691543628) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 139654620758136) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 1044920335231418382) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 6789149494732342476814) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 963880277192015907) (lf 44531361882121) (lf 44531361882121)) (node (lf 499739) (lf 900825483422728232) (lf 499739) (lf 499739)) (node (lf 680011) (lf 138004279984232) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 7305793440084505690132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546511) (lf 1135006070465789968) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 9150593962542034059310) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 6124958618387998687240) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477))) (node (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 9371954907919625748556) (lf 5436416009) (lf 5436416009)) (node (lf 15906726091) (lf 7674521151578461880332) (lf 15906726091) (lf 15906726091)) (node (lf 3228009) (lf 8560181064089500958776) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 114362363281476) (lf 1106053)) (node (lf 8707709976289488486540) (lf 139650057355316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630859) (lf 1130494775062216712) (lf 630859) (lf 630859)) (node (lf 15906676909) (lf 1071953477733564428) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490004103) (lf 17046683715) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 1130537656821645332) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513076) (lf 8560172033800502018062) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295670933) (lf 16912449552) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 1117015860944044072) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130512371275055172) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 9002749780780306956310) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 1117009263874179088) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 9150593965840568942644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 7674593206973476683784) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 7674674288259443916838) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 100066497314832) (lf 130855843250256) (lf 872488965)) (node (lf 96218744414351) (lf 138551351017536) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 16845438984) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 8560181039900245147660) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 117658683621416) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 8265060166213724373022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 16309215415) (lf 7674521155976508391444) (lf 16309215415) (lf 16309215415))) (node (node (lf 12282159239) (lf 105557411561488) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681516) (lf 7896125292435443646508) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778327) (lf 1130531063778312272) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 8707754997987748134934) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120685952352403462) (lf 136350046027806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 7822320312737077985344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 936849889374634040) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 11677491246) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (node (lf 5436399631) (lf 16845471756) (lf 5436399631) (lf 5436399631)) (node (lf 1071986469257216176) (lf 6051207674188580175886) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3154370575) (lf 1008913530995081268) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 864790088797028392) (lf 12416639157) (lf 12416639157)) (node (lf 8120885321) (lf 1130533259983028262) (lf 8120885321) (lf 8120885321)) (node (lf 16712114409) (lf 882802293920530452) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416360585) (lf 819750793317302288) (lf 12416360585) (lf 12416360585)) (node (lf 12819292335) (lf 7527172397661583638574) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1130537662861443182) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 1044931881579905060) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999397) (lf 95669054717996) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436416071) (lf 7896161336625625464904) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 7305550241306580729868) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539291) (lf 13960085584) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 14227767363) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 819741997224230942) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 10403037198) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028083) (lf 8707610878401625505806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1225023080250851336) (lf 963886881576763476) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516123) (lf 954873077803057192) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1441947) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 8781532965983954173972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843359) (lf 954863182198259728) (lf 1843359) (lf 1843359)) (node (lf 12953559225) (lf 8264961099116549947444) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 7674485120582419595272) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 9002902910864219226148) (lf 3506479) (lf 3506479))) (node (node (lf 11068532865973856059428) (lf 112161863598126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9150593983432754987092) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 6789140486433576091660) (lf 15772246187) (lf 15772246187)) (node (lf 3195245) (lf 8707800052675719594040) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 9003074065242245660740) (lf 1597573)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 882790748243132424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 7674674273965792755724) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 963877533244899358) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 9150395795362336374814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 108861181181966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650327059) (lf 810734797835190288) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 1144050653250650152) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130533261996294212) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 1144050653250650128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 9372080995515052818484) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 882802293115224072) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 8560172046994641551398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 117660831105040) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 1130494775330652172) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960233) (lf 8781695091172493295628) (lf 16040960233) (lf 16040960233))) (node (node (lf 94567463469188) (lf 136350381572136) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524279136309) (lf 9371909846634584522782) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134471) (lf 1130512369127571492) (lf 14430134471) (lf 14430134471)) (node (lf 15503909047) (lf 6125057704176870785044) (lf 15503909047) (lf 15503909047))) (node (node (lf 118209782145171) (lf 123151745089552) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 13959913552) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 8707908120375079010326) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 11677319208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 12349472824) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 12215148598) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423588385046542) (lf 738668412469018638) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007283) (lf 6789140487533087719438) (lf 2007283) (lf 2007283))) (node (node (lf 86871016292486) (lf 864791194952532022) (lf 86871016292486) (lf 86871016292486)) (node (lf 16711622839) (lf 1008905279020367912) (lf 16711622839) (lf 16711622839)) (node (lf 8120967241) (lf 16845684774) (lf 8120967241) (lf 8120967241)) (node (lf 136905574121656) (lf 11812372500) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1302683) (lf 1116988373152940048) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 9150503890549486485550) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 6051162634893771505672) (lf 827459) (lf 827459)) (node (lf 3211559) (lf 8560118002699601379364) (lf 3211559) (lf 3211559))) (node (node (lf 3154485291) (lf 109962706092076) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 792714907673067532) (lf 15638257865) (lf 15638257865)) (node (lf 3473761) (lf 15973351534) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447589) (lf 1008893184392364062) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 747682760227078164) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 891809492772634638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 327696) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 1144024264971190312) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 891813891691561016) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 8707800032884510294036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 303139) (lf 918839882200645648) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8559955857719852957704) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 8781695104366632828964) (lf 3359031) (lf 3359031))) (node (node (lf 97318390292645) (lf 136351119769646) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 9298276029010826690656) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 792724803277864972) (lf 68726792478765) (lf 68726792478765)) (node (lf 3252619) (lf 9003056044246666379320) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 548880) (lf 114362497499206) (lf 1597575)) (node (lf 11142328850567594819598) (lf 138550679928886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 9002839847275296391180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 100060054863912) (lf 13624254603) (lf 13624254603)) (node (lf 12819308727) (lf 7822239229252087496734) (lf 12819308727) (lf 12819308727)) (node (lf 121510330671253) (lf 1130511268676403222) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800359) (lf 127552879132686) (lf 17114800359) (lf 17114800359))) (node (node (lf 10256777044238822162438) (lf 918821190502694928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130517868967493702) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 95668115193886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 9150485880549023481910) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1098975075229401096) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 9002902911963730853926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 139651399532616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 891797947766325260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927409) (lf 134149814779916) (lf 16040927409) (lf 16040927409))) (node (node (lf 112161729912964) (lf 810743601377476654) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953542185) (lf 9298275992726942973982) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 138000521805862) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117025763931635894) (lf 8707601874500905631764) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 1237141) (lf 783720896249823248) (lf 1237141) (lf 1237141)) (node (lf 8523341879) (lf 7084369475098456277038) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 1130534363923857512) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 6789149506826970382372) (lf 3326231) (lf 3326231))) (node (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 9371909865326282195008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 1071964475265761348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 1130504671069667342) (lf 5436448841) (lf 5436448841)) (node (lf 1990835) (lf 8781388847497343172622) (lf 1990835) (lf 1990835))) (node (node (lf 783713206178758790) (lf 1144014371850010678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711688377) (lf 864791188308672552) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956256328) (lf 108863463317574) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2089211) (lf 8707691946493453205524) (lf 2089211) (lf 2089211))) (node (node (lf 10551960965571011592206) (lf 864790088797028368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 9298113871936450363438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 7305793448880598712356) (lf 3375405) (lf 3375405))) (node (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 9371900864724097204300) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 8559955859918876213260) (lf 16712016073) (lf 16712016073)) (node (lf 3162467) (lf 8707746009480191049784) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460757) (lf 7895981169550786134046) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 11812323342) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1243039680132456466) (lf 12214255632) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1564851) (lf 1135019264605519912) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1044936279022436408) (lf 2056403) (lf 2056403)) (node (lf 1720444884832075870) (lf 127553281785876) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1400995) (lf 918844280247222288) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9150485879449511854132) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 6125057697579801018376) (lf 7852597349) (lf 7852597349)) (node (lf 3211577) (lf 134151425392676) (lf 3211577) (lf 3211577))) (node (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 698136016694919176) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484331) (lf 8560036924712169029644) (lf 16980484331) (lf 16980484331)) (node (lf 3375485) (lf 134152767569976) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 108864805060676) (lf 155653)) (node (lf 6936768500368374268044) (lf 123157382692916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747592) (lf 1130485978969063432) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 936845488912203788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9740205138888510980100) (lf 16912449603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 8264925058224903012382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 9002839848374808018958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 14362001424) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 1008923970718318632) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130537659237564472) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7231862349700968775702) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608610) (lf 1117004865827602448) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 90169080578056) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 1044931881714122790) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 94568939094032) (lf 134153707094086) (lf 1597587)) (node (lf 131403519221927) (lf 117660629778496) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 1098963530357309448) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 8707745985290935238668) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740152582155) (lf 112163272884264) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282388631) (lf 9150485867354883948574) (lf 12282388631) (lf 12282388631)) (node (lf 1098995421161226388) (lf 1130534358420930582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16711868599) (lf 792716007721582612) (lf 16711868599) (lf 16711868599))) (node (node (lf 10671546503) (lf 95660598951952) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1130537660177088582) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 8707745990788493377558) (lf 3293449) (lf 3293449))) (node (node (lf 56628540203047) (lf 116558836432926) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 9371954895824997842998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 101164197019656) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 127554489745446) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 138552156323916) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 1130533258238197772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 8559955861018387841038) (lf 15638077617) (lf 15638077617))) (node (node (lf 25840603750411) (lf 864790095440904244) (lf 25840603750411) (lf 25840603750411)) (node (lf 11511308765289750364200) (lf 1008901980485435432) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120885333) (lf 1130512369261789222) (lf 8120885333) (lf 8120885333)) (node (lf 66528306077753) (lf 8560036929110215540756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416376969) (lf 1135001672419213328) (lf 12416376969) (lf 12416376969)) (node (lf 12953575599) (lf 7379562416274619760686) (lf 12953575599) (lf 12953575599)) (node (lf 6510338129) (lf 1130537662727225452) (lf 6510338129) (lf 6510338129)) (node (lf 3490079) (lf 91270471270436) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 16643981352) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528773) (lf 7896125307828606435400) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757368004680) (lf 6124958620587021942796) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342681) (lf 1098987172541661254) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 139654889193596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 1130531059349127182) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867061) (lf 7231871352502177021966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224988445433233416) (lf 1144024267454660680) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1007677) (lf 1008911876090232872) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 138004548419692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 7674728321559367811092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966579351) (lf 1144013269854748688) (lf 14966579351) (lf 14966579351)) (node (lf 175926223011896) (lf 9298167915131978907694) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 792711608869699592) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 8560181053094384680996) (lf 3359023) (lf 3359023))) (node (node (lf 59926403964965) (lf 100067235512366) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 9372062994310682837068) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8781325796003048243212) (lf 15906726059) (lf 15906726059)) (node (lf 3260777) (lf 9002902921859335503928) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 8707908145663846449220) (lf 1138821)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 138000521560072) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 11812306956) (lf 16980484301) (lf 16980484301))) (node (node (lf 13490004101) (lf 17047249022) (lf 13490004101) (lf 13490004101)) (node (lf 31339772796967) (lf 6715425577628246376478) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 16845537300) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 8781532962685419290638) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 17046683664) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 1135030259721961512) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1130517868833275972) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 1135023662652096528) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9298167918430513791028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 8560118003799113007142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 107214597963792) (lf 134154378182736) (lf 1409359877)) (node (lf 131403384971407) (lf 139650862661696) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 698136016963354636) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 108861046964236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217674757) (lf 117660831105064) (lf 42334217674757) (lf 42334217674757)) (node (lf 1515577) (lf 9150539910550412492830) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 828752501791981604) (lf 5839151175) (lf 5839151175)) (node (lf 17114652887) (lf 8559964871516177481748) (lf 17114652887) (lf 17114652887))) (node (node (lf 14429642887) (lf 109955994943504) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1130533262801600592) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 9002902903167637831702) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 138549069316126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 1044936280431722552) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 13087653934) (lf 11074183301) (lf 11074183301)) (node (lf 7717953587) (lf 136353669906516) (lf 7717953587) (lf 7717953587)) (node (lf 7449747471) (lf 1130485979371716622) (lf 7449747471) (lf 7449747471)) (node (lf 130857723101360) (lf 792716007318929422) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 96217938911371) (lf 1116991674574110772) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297269) (lf 900818886352863272) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256201) (lf 1130534359494672422) (lf 6510256201) (lf 6510256201)) (node (lf 16712114361) (lf 891809493175287828) (lf 16712114361) (lf 16712114361))) (node (node (lf 1515657) (lf 900815587817930768) (lf 1515657) (lf 1515657)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 16846274670) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 11812503588) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 9150539933640156676168) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757367775272) (lf 8559928838321111941132) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3318163) (lf 1099005864239333480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 864777994169024542) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 16845488142) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 91268994875406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1225023080250834952) (lf 1117015863829921888) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 417835) (lf 963880277192015912) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 2056368) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 8560181044298291658772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15101075615) (lf 1116992771199516688) (lf 15101075615) (lf 15101075615)) (node (lf 12953559217) (lf 7379562419573154644020) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 8559928836122088685576) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 108862657576996) (lf 3522863) (lf 3522863))) (node (node (lf 11068532857727317475340) (lf 116559910174766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 9298167936022699835476) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 7305649320498383061004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 9002947957855609290808) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 134153572876356) (lf 1138823)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8560117989505461846028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033271307) (lf 1144021518340046878) (lf 5033271307) (lf 5033271307)) (node (lf 11437260579666835947558) (lf 9297969747952281223198) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470319301) (lf 138000521674774) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114800371) (lf 8560226076996030562318) (lf 17114800371) (lf 17114800371))) (node (node (lf 47832447049751) (lf 819741997224149008) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 828759098526203926) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682631049378) (lf 1144052852273938448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 891809492369981448) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 123158389325840) (lf 2483134469) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 123158724870216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 138000521592844) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 9003056020057410568204) (lf 16040960209) (lf 16040960209))) (node (node (lf 112159649513604) (lf 139648916504616) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558569) (lf 9150593953745941037086) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661036179670) (lf 6789140490831622602772) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 118208171532423) (lf 136347495235600) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 9150593961442522431532) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 16846028880) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 9003056025554968707094) (lf 3162391) (lf 3162391))) (node (node (lf 1035927981531652258) (lf 12080021544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 8265096213702441074752) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 8560226073697495678984) (lf 15638257831) (lf 15638257831)) (node (lf 3408207) (lf 891820490170613828) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 136353804124246) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407054862) (lf 1130494775464869902) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 900819991971561526) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526453) (lf 1116991671687872552) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145634376) (lf 138001058758712) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 7305739396888977145876) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1135002771930857488) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 7896161322331974303790) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 6124949611188743929864) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 8707691955289546227748) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 9372062992111659581512) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 6789068428839538032652) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 7305793459875714990136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 1116979577059868702) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1130494775867523092) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028069) (lf 936845489046421518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 11543085072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 954875276826345512) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 9002947938064399990804) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 319523) (lf 954868679756480528) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9150449850652492824628) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7231799291609604079624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 9003056033251550101540) (lf 3424567) (lf 3424567))) (node (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 9372081019704308629600) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 6789149493632830849036) (lf 68726792429613) (lf 68726792429613)) (node (lf 3449251) (lf 127555697705016) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 1597456) (lf 8707908146763358076998) (lf 1204363)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 1130531058946473992) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 105564055535656) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130512368188047382) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800343) (lf 130851414065166) (lf 17114800343) (lf 17114800343))) (node (node (lf 10256777044239291965446) (lf 954849988058529808) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1044943975603830854) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8560117995003019984918) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7822338321638029361206) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 11812274184) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 108862791794726) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 116561923440716) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 6051198666989325418510) (lf 16040730801) (lf 16040730801))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 9372062969021915398174) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430036119) (lf 828753601303609382) (lf 14430036119) (lf 14430036119)) (node (lf 1144050660230742198) (lf 6789149498030877360148) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 10134659209) (lf 819749693805658128) (lf 10134659209) (lf 10134659209)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1099005862830047336) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 7231871364596804927524) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 13690830888) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 9150593972437638709312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892551) (lf 130851011411976) (lf 1892551) (lf 1892551)) (node (lf 3178841) (lf 13154779204) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1130511268139532302) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 9002749776382260445198) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 1144019869408149568) (lf 9346855575561) (lf 9346855575561)) (node (lf 1116998273120780468) (lf 1008906378532012072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 138001998282822) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8781478922788425629716) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 900818886352863248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 9371900848231422787630) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 8560172045895129923620) (lf 3391789) (lf 3391789))) (node (node (lf 15772016811) (lf 136350985551916) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 9371909871923351961676) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 8707529812508821061644) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309923) (lf 9002893914660080746552) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205941) (lf 7231952417295469838350) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182981059645083369476) (lf 12885426192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 963886874261880872) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130531062167699512) (lf 1728667) (lf 1728667)) (node (lf 1720444884832075838) (lf 9003074038853966594068) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1466531) (lf 954873077803057168) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 792723703497785352) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 828759099599945766) (lf 3277113) (lf 3277113))) (node (node (lf 130304007577765) (lf 109963242962996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 1130481580922486792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726093) (lf 91268860657676) (lf 15906726093) (lf 15906726093)) (node (lf 3391869) (lf 7674737355146901635140) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 8560226106682844512324) (lf 155655)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 738675560167014408) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 1044931879969292300) (lf 16980484325) (lf 16980484325))) (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9002857884217955877012) (lf 9150368773764572102686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1130533258775068692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 101164599672846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147925125) (lf 15033171984) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 1135024762163740712) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 12349300792) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 1135019264605519888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9150539922645040398388) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 792724803009429512) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 11812519974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 107214061027344) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 123158187999296) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323595) (lf 1130537656016338952) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 8781532961585907662860) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217674763) (lf 116553870016547) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819292327) (lf 9371846796239801221150) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 1130537656955863062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114751191) (lf 7231799298206673846292) (lf 17114751191) (lf 17114751191))) (node (node (lf 12282224791) (lf 98959536488464) (lf 12282224791) (lf 12282224791)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 16845946950) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 8781532967083465801750) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 117658348077086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9298276005921082507318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 882806693846089784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 7449747531) (lf 1130537656284774412) (lf 7449747531) (lf 7449747531)) (node (lf 130857723298000) (lf 8707529813608332689422) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 2080497675) (lf 900818892459933748) (lf 2080497675) (lf 2080497675)) (node (lf 11511308769138242404392) (lf 1144009971319816232) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510272585) (lf 1044926383417786406) (lf 6510272585) (lf 6510272585)) (node (lf 8121131065) (lf 8707610881700160389140) (lf 8121131065) (lf 8121131065))) (node (node (lf 1220745) (lf 1144008871808172048) (lf 1220745) (lf 1220745)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 15838961772) (lf 6510321745) (lf 6510321745)) (node (lf 3522847) (lf 828759099465728036) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 16912449576) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004648) (lf 792711609138135052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359067) (lf 13288996934) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 783713199668396062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 1130533258372415502) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 7674593210272011567118) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389073414974177288) (lf 1008918477656555596) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516147) (lf 1144019866924613672) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 138004682637422) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 8560172037099036901396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140077751713934) (lf 900819985864507408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 7379517383576880857140) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 8707755005684329529380) (lf 3408175) (lf 3408175))) (node (node (lf 59926403915789) (lf 105564793733166) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 9372081008709192351820) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819)) (node (lf 3309929) (lf 108863999754296) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 9003056050843736145988) (lf 1204357)) (node (lf 8707709976289488437388) (lf 109963377180726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 828747552714588168) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7231952416195958210572) (lf 16980484269) (lf 16980484269))) (node (node (lf 109960357789828) (lf 783715955963707422) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638441930775) (lf 7822230222052832739358) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704818709) (lf 738675561106538518) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 7674737325460087685134) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 86864103194640) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 1144037459110920232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1044942876092203076) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 6789149499130388987926) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 1144030862041055248) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 9371954894725486215220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 9002839861568947552294) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 105564055535632) (lf 134155988795496) (lf 2483101701)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1130481581190922252) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 8560226075896518934540) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835723) (lf 123156241842216) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737953558581) (lf 9298113863140357341214) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839052823) (lf 882795697320525860) (lf 5839052823) (lf 5839052823)) (node (lf 17114652855) (lf 8707538824106122330132) (lf 17114652855) (lf 17114652855))) (node (node (lf 14429905047) (lf 112155286634512) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 8265096202707324796972) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130534362313244752) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 108861718052886) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 7822338327135587500096) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 7674737322161552801800) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 1062950678941237304) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (node (lf 7449665551) (lf 738668406630473742) (lf 7449665551) (lf 7449665551)) (node (lf 130857454665904) (lf 6125057700878335901710) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 96217938911367) (lf 1135006073083625524) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 918833285130780712) (lf 12953526455) (lf 12953526455)) (node (lf 8120967253) (lf 1098969578946330662) (lf 8120967253) (lf 8120967253)) (node (lf 16712016057) (lf 1044931880506163220) (lf 16712016057) (lf 16712016057))) (node (node (lf 101165137297544) (lf 954858784151683088) (lf 101165137297544) (lf 101165137297544)) (node (lf 17114325175) (lf 9371846805035894243374) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 16846323828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326245) (lf 7231952429390097743908) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999369) (lf 100067101294636) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028807) (lf 9150548940839411433544) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757233557544) (lf 78074720927756) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375457) (lf 15570698344) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 900806791724859422) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130485979774369812) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320629) (lf 828759097989333006) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1117002666804314152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 882806692436803640) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 9002902902068126203924) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843393) (lf 1144014369366392848) (lf 1843393) (lf 1843393)) (node (lf 12953526449) (lf 7527136372163099492404) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 78074452492296) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 114360215797796) (lf 3391797) (lf 3391797))) (node (node (lf 11068532865973856059404) (lf 117659421818926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 9372062998708729348180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 114361557975096) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 286736) (lf 8560226107782356140102) (lf 1204359)) (node (lf 11142328842320922066958) (lf 123157516910646) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 8707691942095406694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 94568939094056) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579666835947542) (lf 7084369466302363254814) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 117112149942421) (lf 828747553654112278) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712098007) (lf 114358739402766) (lf 16712098007) (lf 16712098007))) (node (node (lf 10256777031044682629126) (lf 864777994168942608) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1130537660042870852) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 882802294054748182) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284114751620) (lf 10603528222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 8265006136212335362102) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 936845488643768328) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 8781532975879558823974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 139648916504592) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 136352864600136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1130504670935449612) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960177) (lf 127552744914956) (lf 16040960177) (lf 16040960177))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524816023607) (lf 9298167906335885885470) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430134423) (lf 1071946881670430756) (lf 14430134423) (lf 14430134423)) (node (lf 1144050661036179638) (lf 7305649324896429572116) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 118209782210711) (lf 138546786926608) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9298167914032467279916) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 134150485868566) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575462789314) (lf 9150539929242110165056) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958119) (lf 114358336749576) (lf 1958119) (lf 1958119)) (node (lf 3457359) (lf 936856486444400708) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407022094) (lf 138000521609230) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515))) (node (node (lf 95668115988618) (lf 1008913531129298998) (lf 95668115988618) (lf 95668115988618)) (node (lf 136902151184565) (lf 1135006070465789992) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549304248285167688) (lf 138001864065092) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1040507) (lf 7674674278363839266836) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144009971319816208) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 8265096203806836424750) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843811) (lf 792710509358055432) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 9002839860469435924516) (lf 3309863) (lf 3309863))) (node (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 9150539935839179931724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 7231790286609372577804) (lf 16712016101) (lf 16712016101)) (node (lf 3514795) (lf 7674728341350577111096) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 1144001175226744862) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 138000521658388) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028053) (lf 1044931880103510030) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 11677319184) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1008918473160097832) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 936849887965347896) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 114359142055956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1116998268757737488) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9298023803242437673012) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8559964864919107715080) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 127554355527716) (lf 3473719) (lf 3473719))) (node (node (lf 95119232770189) (lf 139649654702126) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 698134917183275016) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7231871351402665394188) (lf 68726792233005) (lf 68726792233005)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 107212987154448) (lf 9003056051943247773766) (lf 1335435)) (node (lf 97318524510351) (lf 109964048269376) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 7305793435686459179020) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 109962102112296) (lf 13624270987) (lf 13624270987)) (node (lf 12416639143) (lf 9150404802561591132190) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653364932) (lf 1130517865746268182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114800311) (lf 134149948997646) (lf 17114800311) (lf 17114800311))) (node (node (lf 10671546515) (lf 1116979577059786768) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 1135030266232471756) (lf 1130531063107223622) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178761) (lf 101165136543766) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 105563719991326) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 7674674271766769500168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293509) (lf 8560226090190170095654) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 1335336) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 117661435084876) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 936833944040112140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709713) (lf 6124985643284297842702) (lf 15906709713) (lf 15906709713))) (node (node (lf 25840603766799) (lf 1008913530592428078) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524279119913) (lf 918828887084204072) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917328870719638) (lf 1130504672680280102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144047361695858870) (lf 7231871355800711905300) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 12416376981) (lf 918828887084204048) (lf 12416376981) (lf 12416376981)) (node (lf 8523341871) (lf 7822239238048180518958) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1130537662458789992) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 7305658340891777351716) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9371954901322555981888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892519) (lf 134149546344456) (lf 1892519) (lf 1892519)) (node (lf 3211609) (lf 936857585956028486) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543626759) (lf 13422362691) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 139653010145376) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1130512367651176462) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 918844280247222307) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 1135007169977434152) (lf 516157) (lf 516157)) (node (lf 761931) (lf 138002669371472) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 9002839851673342902292) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 954862082686615568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 9150548926545760272430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 8707745998485074772004) (lf 3440941) (lf 3440941))) (node (node (lf 15771984011) (lf 138550008840236) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8781316788803793485836) (lf 7449976939) (lf 7449976939)) (node (lf 3178857) (lf 107764488110136) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 6715398556030482104350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 136905641074869) (lf 7674674275065304383502) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039680132456452) (lf 13422362640) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1564827) (lf 1117009263874179112) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130533261190987832) (lf 2056395) (lf 2056395)) (node (lf 1720444884831944766) (lf 134150351650836) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1351717) (lf 1117002666804314128) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8265060178308352278580) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 6789140484234552836104) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 882802295128490022) (lf 3359035) (lf 3359035))) (node (node (lf 103915728511117) (lf 112162266251316) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 698139315229851656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 828759097855115276) (lf 15906726061) (lf 15906726061)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 9002947964452679057476) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 138550545711156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1062946278478807052) (lf 15906676941) (lf 15906676941))) (node (node (lf 9740205152082650513412) (lf 17046986878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424645268) (lf 9297942726354516951070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1130534358286712852) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 7305793436785970806798) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 16643981328) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 1144031961552699432) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 16845832248) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 8560027923010472411158) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 9371900851529957670964) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 6789149491433807593480) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 7305739406784581795878) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 98966985670672) (lf 127557308317776) (lf 1089541)) (node (lf 131403519221903) (lf 136352327729216) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 10402988040) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 116561319460904) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282290327) (lf 7896125284738862252062) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269653250196) (lf 16845553686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114751159) (lf 7305586274501646270484) (lf 17114751159) (lf 17114751159))) (node (node (lf 14429708439) (lf 100059182333968) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 8265042159511796252716) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1044949473161969744) (lf 6510338079) (lf 6510338079)) (node (lf 3375377) (lf 8560181045397803286550) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 891813893100847160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 11678277678) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 10403020812) (lf 7449747527) (lf 7449747527)) (node (lf 130857723297968) (lf 81373390077966) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 25840603750407) (lf 954870335466537012) (lf 25840603750407) (lf 25840603750407)) (node (lf 11511308769138242388008) (lf 819754091852234792) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120967255) (lf 1130531060959739942) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 828759098391986196) (lf 8121032761) (lf 8121032761))) (node (node (lf 1515669) (lf 810743593928343568) (lf 1515669) (lf 1515669)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 16846258284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 891809494249029668) (lf 3195173) (lf 3195173))) (node (node (lf 31338833158153) (lf 17046683688) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 6789041407241773760524) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 1098992670099800144) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 14228414548) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 810734797835272222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 1130537656418992142) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 8560036925811680657422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080250851340) (lf 1008918479804039244) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516139) (lf 918844280247222312) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 138005085290612) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 8707745989688981749780) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1581215) (lf 918834384642424848) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 7822239241346715402292) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 7231763262812585050120) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 8781541981979301953572) (lf 3457327) (lf 3457327))) (node (node (lf 11068316684945203691532) (lf 109962840309806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 9298122900026426048596) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 792723703766220812) (lf 16040943787) (lf 16040943787)) (node (lf 3342697) (lf 8560226100085774745656) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 127556503011396) (lf 1335429)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 1130504670667014152) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 7305739392490930634764) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 810737553727979550) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 8264952079822667284510) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 747682760361295894) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 8560181040999756775438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 783713199668314128) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1135043453861691432) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130531062973005892) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 7231871356900223533078) (lf 3293443) (lf 3293443))) (node (node (lf 125906229436549) (lf 1135043453861691408) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 9298276004821570879540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 828759097586679816) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 112163272884240) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 116561655005256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1130484879725854732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 114358605185036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 123158389325864) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772813353) (lf 9371900839435329765406) (lf 31339772813353) (lf 31339772813353)) (node (lf 12617996332616565440534) (lf 891802896575283236) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114521783) (lf 9002686729286012026900) (lf 17114521783) (lf 17114521783))) (node (node (lf 118208171532435) (lf 116553870016528) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 1130537660848177232) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 114359276273686) (lf 3195157) (lf 3195157))) (node (node (lf 127005338427527) (lf 11543085096) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 8560181037701221892104) (lf 1908967) (lf 1908967)) (node (lf 3490125) (lf 1098979475960266808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054918) (lf 738675560569667598) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 129757943038128) (lf 792723703900438542) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 783713206178758790) (lf 1144013272338382900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184567) (lf 954862082686615592) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120868937) (lf 1130537658029604902) (lf 8120868937) (lf 8120868937)) (node (lf 136905641238713) (lf 1098975076034707476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 253979) (lf 1008901980485435408) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 8265060175009817395246) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 5239505895649074839560) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 7305739405685070168100) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 9371954905720602493000) (lf 4899528713) (lf 4899528713)) (node (lf 16712016103) (lf 6124985642184786214924) (lf 16712016103) (lf 16712016103)) (node (lf 3408225) (lf 15839133804) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 918821190502776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 738675560972320788) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 882802293517877262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 10603446288) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 1135017065582231592) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130511270958104632) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 108861583835156) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15033958558) (lf 900825483422728208) (lf 15033958558) (lf 15033958558)) (node (lf 869299194305118384) (lf 7822284277342989189172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 8707908128071660404772) (lf 3424565) (lf 3424565))) (node (node (lf 11068532865973856010252) (lf 123156980039726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 9372081013107238862932) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 90169349013516) (lf 68726792478797) (lf 68726792478797)) (node (lf 3482023) (lf 8707908139066776682552) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 1335312) (lf 9002947965552190685254) (lf 1335431)) (node (lf 11142328850567594852366) (lf 136351656640566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 8781478918390379118604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 98966985670696) (lf 11476770955) (lf 11476770955)) (node (lf 12416639155) (lf 7379517371482252951582) (lf 12416639155) (lf 12416639155)) (node (lf 134705007206597) (lf 1130504671606538262) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712097975) (lf 9003056021156922195982) (lf 16712097975) (lf 16712097975))) (node (node (lf 10256777044239291965458) (lf 900806791724777488) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 11812388886) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682161262724) (lf 94568603549726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 9298023804341949300790) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1044931879700856840) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 8560181054193896308774) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 138551887888456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 1130511268005314572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 129751768203276) (lf 16040927441) (lf 16040927441))) (node (node (lf 112161729912970) (lf 1144008874291871788) (lf 112161729912970) (lf 112161729912970)) (node (lf 66524279136297) (lf 9371954882630858309662) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967038151) (lf 16845668388) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661036048566) (lf 8560027921910960783380) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 7896026205551422750854) (lf 139646432772112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 8264952088618760306734) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 1071984265065775208) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 792724804888477732) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963880284776317062) (lf 9298113881832055013440) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 8707908112678497615880) (lf 16040911047) (lf 16040911047)) (node (lf 3539279) (lf 1044942877501489220) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 12886237248) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 139652339056726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 828747553117241358) (lf 1712209) (lf 1712209)) (node (lf 1990867) (lf 8560027918612425900046) (lf 1990867) (lf 1990867))) (node (node (lf 95668115988614) (lf 1116992774085738550) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711622837) (lf 1144013269854748712) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956272712) (lf 108863462883355) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2072827) (lf 8560117993903508357140) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 819754091852234768) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150539919346505515054) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 101166076067876) (lf 3326247) (lf 3326247))) (node (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9298113888429124780108) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 7674512144379207122956) (lf 15638241481) (lf 15638241481)) (node (lf 3539297) (lf 8560172056890246201400) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460773) (lf 7527046288075924013086) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 828747553519894548) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 1062946278613024782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243039678052057092) (lf 12080021520) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056381) (lf 1117004865827602472) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130517868027969592) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 9003056024455457079316) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 1144019866924613648) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7822320306140008218676) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 82472499068936) (lf 7315726437) (lf 7315726437)) (node (lf 3178809) (lf 9003083054849314373668) (lf 3178809) (lf 3178809))) (node (node (lf 103915728511141) (lf 100067638165556) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 7674593209172499939340) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3219847) (lf 130854232637496) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 10939072528) (lf 127556637229126) (lf 1597579)) (node (lf 105015240155303) (lf 112163071557696) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 7674728317161321299980) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 109964249595944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639127) (lf 7896071241543333707806) (lf 12416639127) (lf 12416639127)) (node (lf 990909030104334484) (lf 1044920335768289302) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16711999703) (lf 6051207677487115059220) (lf 16711999703) (lf 16711999703))) (node (node (lf 12282159251) (lf 1134993975837704208) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130533262130511942) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 25841275035655) (lf 109961766567966) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111747289221) (lf 9298113876334496874550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 114360350015526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 1597480) (lf 10000343173) (lf 10000343173)) (node (lf 12953460911) (lf 123158993305676) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709681) (lf 6789068429939049660430) (lf 15906709681) (lf 15906709681))) (node (node (lf 2080514063) (lf 1144009973803499566) (lf 2080514063) (lf 2080514063)) (node (lf 66524816023593) (lf 1008900880973791272) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510272597) (lf 882796796832153638) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 1237129) (lf 954857684640038928) (lf 1237129) (lf 1237129)) (node (lf 8523341855) (lf 8264961095818015064110) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 16846225512) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 8560036937906308562980) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 14362001448) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 5534662810227242549260) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 1044943977013116998) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 138555109113976) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 936833944174329870) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 792724803412082702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898505) (lf 954873077803057187) (lf 44531361898505) (lf 44531361898505)) (node (lf 499755) (lf 1144014369366392872) (lf 499755) (lf 499755)) (node (lf 761883) (lf 127555161251944) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 1116991671687872528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 9371909855430677545006) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 6051171642093026263048) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 8781532974780047196196) (lf 3457325) (lf 3457325))) (node (node (lf 8633859947400709554314) (lf 139649520484396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 9298167931624653324364) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 792716007184711692) (lf 16040960235) (lf 16040960235)) (node (lf 3211625) (lf 7674737348549831868472) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 7084333437505344225310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 8560117990604973473806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925139) (lf 13690830864) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 1135023662652096552) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1071957876786708536) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 6125057705276382412822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 1144024264971190288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 891809494383247398) (lf 3391803) (lf 3391803))) (node (node (lf 130304007577741) (lf 116560312827956) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 1130484879457419272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 882802293383659532) (lf 139104127639757) (lf 139104127639757)) (node (lf 3441021) (lf 8707755023276515573828) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p31920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d42158500a33b12c4280519b808a02ca8ccc7f70f2e45ea8cbc6930ae5465615082a50619464e2d883e9232316342ed518f812a034a0f9c045012e07cc05841b7853a06da8c6c1db061944ae8958796a31700bc8bd518982e616ac0d351878b660a6a8c2c04d029917162e28756a2df169414786c722de44a48c041fd83fa07cc18651838f961d520ffc4f1087102d60ff8437016946062bb85c8a2ff16d435e917d8ad618ba8bdc3710b06122c1c750ab80f642aa8bcc6510b2e15ca824c48d071d1f9e1bc90488b8b1e143f385c4a2ef423c3d25175a2b6016c3f280870e471f2c39151738b7601bc1dd51718b161b3c2ed511d82e244728b7c17322d545b60b981c1034a44c4043516b8b4a018c0d351698ca21b2c35c43b586f60ed28b3c17301da0a3c0d381190ea71d4c847c7ed0e6d0a1e03a83b885070a1c1788282963b01ec8474b17963a2dd418d8b16963b0c541888313163945960ba804703211a4605f80c114c91a2e348855d0d15458e17b82ef0e01458623685130885457e369850f0152442c2fa81ed22bb20043afc7ef0ebd2ede3318665176d456e2d185c8a2b3074410b5157892a14028aac0950161454e3288688853319442cb8688852f0a6414b830ca2a30d241544e978ae20092741ce971d0545368a6915122a53a0e73f86c11d05454e8a68fe69d2f1b1c3628e96a2a31b148125043842e1b54821514f8f0a1f9a719c6c70d8a38ca8a6c6c70d823faa8a5c09501691aee835830d0cb2095a35bc6b70aca1aea881c3432205452606981d5012a082a8a3c3790a22144c1d4478390260bb43c98782a28b0a5440687738fe61dca8a1c205041a075405951418d6a1acc15384bca27f0254059513d82aa02ca89dc09501a144e60bc81d5004944de00b8572a26b0dcc03383aea26705dc2dc8572a263411c38e512f85ea1402896d12d12c219844ae512d8cc619944c5512b8fee1c7a894d0470fb91e863d087f50e39439600a90e4a24f074c11751258ae61b6c32b8500a2470cbc1ad438d86e20e32890c7f50f4106160b881848dc71b4c37146538db6194a88fc3710af60f541c646538ca6140288ec25b0afa00dc0c3511b8af60f642e4511985861d3e3a787f50eed445e34186f0a22b049c29e8164817314fc1a98700816f02dc00580b8a227145c1c8843aa223053c19d80c902b9443e2ec846f0c9d438619790e0a21b19fc3378572a2170c6c2fa86e6a2130c542848521220f151c1af87d30faa1e3a379c6d90b6a0c8428a86f30bbe43ea882c53721fd440e0e9823b0469440636b85190cea1bd287fc6d9068e1c0287ec51b0de543ee36b86f10de619442c88572a1f305d4020859904ea065a384c04d0745008e2418023002a12f42dd83b88e0f001c3848706a1ef179420843bd80f20ef287ac5470dfe43ce40387cca1e316341d0429b82ee0a6c0db50ef8b7e43b60bb81b4892f09ec08644938926125c28050eb8a8205ba874c1770b6606d2873c09b0452033a872c01b01a1438e28b843e877b0dec25d85bb0779438618a835e8f7f1d1c3bc470d8e1a1efc26a50df948202a44ed50dd815227323bdc7ed0ef5436e1bc8175009e009286cc47b0a01435e0bb90b0a1ab164c21983a0a1a70fa43a650d18b2610cc1d450cf8b7642ca397c7f70e5d433618e816ea197166c02783a48f3b1f2c3ce50c982ee06c2863c7bd0e8f1fdc3a350c589521352861c16101a9430632886b8a17f0fb43a6c5b121651c46388874c813f055404f421f843e086c18650bd8fc642ee3f687bea173097c5c243b786f60eda859c37b077142ae1bd90b28e7742ac39d50b788a242d638a87408e371c6c39d504182ee06da370c6d30dc11ed682087b4837316f40dc50b38b7e0ee2858c5bd036d42be0bb81b8a15b05a44ce50ab90121f32854c101020e0092853c1d30469429628b849ea1470dec1de50a18f72151a84fc37b0b7e0ef284ec1770b7e06e23d8c8090f611fc63cd87318fda1cc23f5c7f10fd5426e3288686a133144c21d5097a102134a84ac515064a424e36b86f2a1231fdc3cb508f8b7e06da38ac7150f691d6e3fe875a8e371c6c846c7cd0a8d1ee63fd87ce8e271c4c3dc508b8f361c3439880f6a11326b40b38a2aa10f146c2205085863e41a2841c4d521031e5c3fb87bca0ff1e5c3fb87dea0fb05440aa80d096870ccc19e8b42a0f7198c18c86e4a0f31dbc3f987fea0ef074c11850758ab21ad2839c5b50d6941c6085839f094d41be40387f8a0db0c0411c506b82f205ec186506983a60822833c40d0a01419636b83270c2e1bd2831c069011a002c06850618e2a1cac073505fa09a0d6a396c78f01ce1c5e38b872ca0bb1e243b6c7fd0ed9416e1be837f0a01416605781890415415e134904ea0ab093c8275053862a28da828c0bf0a6240ea827c1d306460c32826c7fb0f11412e064891696770cbc1968b3aa093165c1d350478fea1d3a06ac0d50026035a822c78706b51f66409879186b61c6638c87908ed71c643b547058e0a1f642ab5043a07e1bfa820c7ef101d40fe40787678fde1d9a3b1c8090ec540f623d84a08ff71ff43fd503b829e0cc41af815d20731e1c81bc8090e7540d640887438faa1d0a403c809100d40ce1af8363900e20243c343618a46151a16ec36305ba0d82818c40b087140be2f583070a01) (ReplayFast.packedGroup 6 0x47ea1c5c25501e50a368b68f448127024c09f8f6d051a0e2c6e08e531c92105c8b98e55095a2f0c0a28e3b091a15445e4438b9eda024c146813f0a8a48040a28f0b00ba3db42248f591bd63ad41b880350122105c076848d07161e5438188dd11be154628b849f09ee10ea2a2cf6d01260a3409f9173091201740a5814508923d647b18deb1d6a3d3c1b8803523b215ec363809101da1e5484887030fbe15542e1454380da457a244c4491e090a3688b806f215a47a2049c13f0aa237048f88f6d0126395c9008e5522ea18e472740939c923134628804322e639541b98065095a168c47083af0f461e9484790bb0b9a150c2a28145029638ec72880ed0062469436381150e0e0a3426a809302ba12243a284e28b9b135c26986c1090e396a2a8c5510b1a480402183a7074a05140a5813f1eda3d9c8fa806d237115460a5814522e647c4021813f1eda11247828f631bd63d3c75a805d01221b1c07680310aa247fc79e45cb8b9a153c2e5520583860a3c256916aa3ff01b4046455182e60a3c8d081c3034e1d442a887069547126c3f34a9794da2a5c15b8aa2a3e33db48f891ff2402480e1e48e54a40301bc85651ffa37201bc00b804323e216341d383a50a2e0de48ff85ad235618c421f84f70bca15cc3358145094147fe7b38f6ca3fb117c49851fb87923d1a8fcc6b90d660d2c8fbc53f02c947d628b91f5094213dc318843ea3eb16b432886c90d721acc310834d0fb605ec1544f678892112c7b351f19eda47c40379104a3e7103404f4cb1995e32c428051f19eda0edc88251ef882e0e328f6c0dd1bcd47ae83f91e4a3d30f7c1e98f5aa3cf47942bd80390fbe42441c74f658f2e3d928f2c57b0b8d478e1ef8e56a3c3460c8c451d9882e447a8e3c6510da146c62c983a49cb70e9c2cb8e5aa2f30a2435e51758892111c72c516f89de12828b6cf4903863cda8afc223228316e4876511787a60f247ac510b8e62001a882c3df07923d8a1ddc5bf077542b62d883baa0f71b1c8e640f1a0b603c2838c5bd2281035e03880d6a05f01648b64b1d87a245d2404c06723611ff60e1916e8feb0c6c8af47f38dba40ba0d8c37903611fbe1e691c68fb70de48bc47d580ce2c723e9c6d322151f2e36b91168de71bcc88247c982da42b23e3c51720e105760a7815c8dd31b4c374418382e2060a0c3c171030d0e261b8838887170dc41c5415f829e057a0adc14f02b505660a78158835305cc0d443af86e60eba0d2c17303491bee36a86fa8dfb1b5437e46f98daa1be23e2c6d320f51b9636986e48dcf1b4c37346ff8daa1bfa3c9c3d923b11d163c987448f5f1f543e947858faa1eba392c7850e491c3e3e5870e8f831f2c3e047a78f961e9a3d6c7ef0f591cae3f7872a8edf1fcc3b7477f8ffa1dfa385c7fd0e151eae3fe87aa8f0320243c0477190121dc2381c7f50e05155e3ed855689c71f2427147818f8a138a3bfc7c709c50bb63c082ec8e171dfc17640078e16001a381c703000d1c3e3878006a3bf16dc1da518980ce46228b9c37b22e50a1e1bd8286a2c714dc8b1511582a2445287bc37d21ed43f636b90fca22314c4888511d83924472384c3790e1143561bc90d4a1a30de486850f186f243c214dc0770535439e03990e681e7054c07941df82f2077a380c6d90e0106ce0bb81b288230df4208419982ea06620cbc175032d064e0ba8192832b05d40ca43a386f20e8a1d4c379075117ae36e85ea8de31b5c37846ef8dae1bba376c6d70dd90eee1bd83ba84af05ec12b448586fe12120c8c175032105960a881648deb1b5c37a43a586f20e921d0c379074146ee2dd91baa30f01dc8c350e980e643a205cc6d90171427603d909ca1970de486550658a3641928e7cf3d1eb216948e6406180c2019c72641b1885e0e9206bc17701ae04940d851cd87b2473a0d3c5a502e647340d3420d84de0c320dac06d02ee08840da4207840e0bcc10651dd87d642ca8b5c06302e646943a9916aa0930f6482451db80de42ca8ecc0392091475e03791d58b6e42ca3cbc5930f2d41561a49054a3a701b40db47578f0a1d5a8d0c1c323414746206843ea25344a42e351cf8072446c83f9048a39b44a42e451c38e0e1e8a39cc7390231455e0bb829d0b7a06ca0dbc177036d41261b8857b2091453e0178086a163453c8e2465386e6470a078c6530a0203c424244998932455a153c07702ee0a9c858438f86e20e3a8e5c173034d46860b985a523414726192830c837301dc0bb82a70371471e2bc86c122b547160158086a38712b41d751c1813214028dfc075214506de2de81b6a37b01ec84f514fa29e1c928cec4b7233946ee1bd807909760eea8b3c06322cd43d628b84a08fef149487a47e98fee1fa28dcc04301191fb600d80d88efb20243be82ec8e6f1cdc3f68720a36f03b4246803901f546d632886b2a36312b41b991b0a3670c9413e51b1838216ac8d88b1d851e46221dcc37b0b620fc41dc44a782ee2c72251c4a309ce129a39cc7390f0a1f0a1d3c379074d46c68c183aea35f0c0411751ad8aba1aca8d5c3f7232146a601c848d01da0e3c08c87950e671fd439951a1851e069a3cbc3790092468226cc797091a1fdc3de84d88bbb17742fb51a78cb20c328d2c0ed0231468e0b080d0a1d308848745183a3061e9a8d0c4370749467e02b8086886b)) (q (ReplayFast.packedGroup 6 0x1bf2971cfaf24b63d12970c5152125410e30f9042a5bf1d8c10952dd8b7a06ca96dc5090f894b660e887f4a5af120c07952d5807e0232969c32121254b4603990c8a59f0cfc29986fea59b14ec87f52cb8b2a065292fc21724be114a3c1c6d5048e1e0c37e52c7a58e085a964c59503254b1e3a18768a0f341e413252c585d60992961c763042d4b060c985990b2a1bd295fc5250df94af62fa850f0dd11f4e28787d28843102421052bb8cee1bc295cc1ab22a14ade35386ad256b18242fe8572a5670ccc958c52b0df94abe19986fca55b0ae48914e9b8c3e3a6a955c3190cce1b9294ac32725294aa615c835aa54f13c421f52a58b260e9a951d05f0dc94a861ad904d0dcd4a7e250929d89ee10fa20ec40908394a6e08484a0a533066c1495275863249d437252978ee61cfa94ac51524f94a4e2cb83a4a52316e40d9528f8c520d44118807304694a3623f80f2a51706f47c152898ff61b920afc5310192057a943c2030b2a065a942c47b09794a0e0ce8292a5031024229527f8cc2198c5bb527d8c1a424a85ad0b508a549ee19f86fd206a057293cc5bb076949de06485310c3e49ba93ad07904cd49ce40592718ff61f12937c6ff0f6a114a936c301040949ae23d849ca4d30bec10252678a1a198437252658a5e4982931d06f0dc9498619c86fca4bf1dac3db525d8b76476a3c2c7851005496e2cc8192a4b3104428052578942127492ac04d2361494e02581909c6f17d471b52518b1e064a927c1930322156400490eca49b1cac3a047a180b20f3c2d580870f420eba841c48d0072420c1c7524b8b1e49260208194a4030fc49005247a42e09743df52458b5606928e4c68d0d0e093c8e44e4980e639223f6c0710fda04da8eac07523a9490e31b83fc979312445e44e3b80e638ea920c5a50d8e446a91fc02b07b647aa91ec78706bd489e2cd9226a4771c8c04252398012065a91bc59b009e478a91ac049074548ce2cd804f075148c604c90f6a45f179c0ef522d8ad6156c346522b809609ec904522984ea065a913c04f074d489683f838ca447002c20847498e92061a910c221231d487e1088e54a34701c48d1521d8b1a0fcc0d84aa3809a2a8a0d8c0490361483e2c6920ea43709cc0cb50d380f6434a90bc25d242d01e603c874ca433161c1c643ed8b620fb290bc585030d47be2c391eea42b04241405213881617aa3dfc7bf05851d263a480faa4231b3c16d51318b52016406f8211010a44c40d243ed87da0a1a907c3e9074948360f8830ca417018c14791caa41316640cb52078ab242ca902c32320d1480e084903ca3f7048407951f5808201b48f451f18b1e06528f5c48d071d47a62d9858f23c74104876819720aa06528ecc59b032d473e02183f50119470e2cd8194a37307e40ca43b980de0ee2386c653095a1c343d251a186e6470c3295177808206428bac06f0e99450603783f101191d2639887489cb3010c1fb808c9cab16940e281a4888701640e291c4887b10f427484429ca7183c3244e49845a16e48574e3b845a45025e1d1eb18a1024e3ef909108ba447a02fc05f00da2f0c049909f1ca9024e5e1805f01260efc7298e590b4e04fc7248065095a194c3d2908f00da051471d91a522db0a2486b4e5386e601b41df85b920820a240a2813f1c76392403284ad234a423c3d286530a9e168c8d48e5707ee394a329c0650ca53c062568f009ec3093c13e4bc397863d827b3c5bd21d93d867b38f611e8d445e0ed85729ecf017c0368f6d22be427c7b350c18cfa19ec1d4508b89360ea27b0c05f00da427a04bc09703bd151683f85c280bf397402f8f6d089215140494f4d8b5e430202fc05f02963dd43638f5680c3105488f405f81260efc02f83f107ee3d347268e551ca601842d5813f1c9212b41d787a521763d827b2c48d09a93d860a284d5091a38ea7a6cbc30126017c2a2c3f11ed503de1a6830c80bf017c04983bf01ee393472b8e550a8a018409f8e49095a0ebc3d4875723423d8277fd0bb0f493ac628a86ec8b9b15dc2e140f780be17347b6405f80be3cfc04983eb1e7603dc0a28eb081ef00e43c9848d0f361cc409f8eff01da03da02fc09307d6017c72b8e531e9a3d860a58e509eb716dc8514f4d8b4a070c88d91cd0fba38ec823813b1c923c0e03191a080bf052c7ba809300be0fac781813f038605147808eb301da00e43c9848d2115136626c87929e073d6c0e18f4c80bf052c04983eb077e04fc02f8f750b4a3d843ee9047028a16947b291a11e06473474f50ad8a22127a7b0c5c90af63d827b2cf510b4a3d347598793239a16ec3ca86bf0d82411c7aa91cb0ca20a2435c4f0b8a2610e2081c10301e5396e2bc86c30b91314601a91d8989b0dbc17882a89793160c1c748e18b1a0e922a2c5a50b563d8a244c5af0d9a176a049d1730a8a024c01e813f0912392472a84ad00ca05140a58e3b23fe3944726828f0b5646948bb83ae891345cc24488e1178711247b648e19eda3d1c31c8f6689131224036809311bf00f40464489829645cc2a28093027e05142448e491c76394472b8e4d240a3952244cf6d091211247a74489891211247b18eb51e7a070c36387fd1eca473a2a2cf6d0a8a480c03790ad23c515168b9854491bb13bc2a645458a8a3db22e6c4491ed515462d786c9236915168828f670c72) (ReplayFast.packedGroup 6 0x173262bc58518ad490622d92fca08714bc821523f8a364bca91bc53324f548860e1924088870f94221521f80b2487a8f7c03323dd47ae01c91ea816b012405a521986724ac266fc32519bd482e0399220995301bc65451f7807648628e1c0672489465e2cc9310a3071434955513787b6462a5e4c039179144be18d92bca253163c0cb4c9f8b2e327a885c04f238543ce19092e0877701ec1dd50ef8dae10b4211912f21254316403908b8a66422a84fd2c503cd422e19f86fca0931a5c350930c9cab144c238854c9a8b0c4c1ac4d3b8a66201c37e4d378c5202e268dc2b305b934360ae924d01d102460488031221533fe87986fc99f3102428584e299eb13942778cf18cfa4a6a676c12506960aa266fc6770ddd3336191926d04fd331618a92668c2f185c87e4cbf8d32465a65dc0b90c4a465a219c35323ed0a2e19681d106b20bb41458212885310a42198500996700bc2bd85a3010e2c7438f871d212244841c784c32649056629890b702b132c6016857d163932be02c8e54995715ec8c586c10a8932a61f788de993f01348454c9587ee45d2647c6532306482a640c06d0b7a48da63bcd631cea071472f4c7189ea0bf43804c6182a203545fa4c5784c2061a627d1290349069e14781a6985719d43784c23803244da60fc57b071930461f39320981b428437340d981b233a2602c3b3097923a602388e881b3351431f80d898031a8c8514bfd80964b2a463c04f259503666a288c702a6054406c8c0502fa165496581fb00964c440048027009e064c12c8c2b181a304460c8bfd184615ec1ec91eb091a1b043cd8731217646dc600829f218a04da606cc0d183e050464f4c1f838a05046474c0d981a320469d8d0d0b06307a606c1c507ca31c46668c0d197d30ae6a28c0501b24b2c00481b6981b30348c54c1fa47e30363f891b6980b30144638c26980b231c6028c0d183e01ec68d8073189e113431a8c2a983f036446381b71809303646380d9180a072c27f84f509da13ec0db915700f601cc1118cb1189e113461540d9918e03645fccbf918ee32aa5fccc0d192a306206cc8c725961904603800922be03645fc4c07995e306460381c318192fe65fc8c57183e33d40e68d2698af33fc0e68d36983f112c63081cd18ad2fe660b8bf90896307a602cca9180a3062627cc610396313a657ccaf197532ae67c81cb195531de0e68c76995332a466281bd196532a60e281cb195132ee67c81c51975301660381bf180932be0e681c1198932560e481cd180931de60c81c7196523a62ca82010329231e09f814511d2231a637c5af235523a631f8ce8918f052c463804111d231bc67c8cb303763312637cc6f0392070c6544c6f995606fc65d48e98082010c4748c6f192a31dc0048ce90a8633fc2d0804319da009c82483d90f2a4484399865319e243bc253909f04420a242548c57191b01748d24c6f8012010403f81c9191a31bc608857b0d8e0f6484184a9095a427c65748e985ea0c0c13e8c8119f232cc12d8d0d190213b427d849f091a27fa463c14b02a60bd4276830309f605544748c8119f2337c9a5827d196606ec12d8cc502ee01b499680251a1a127c24688c691d323a46744cad87f60232474c14b02a605549a588e9039206fc65d817700da4cb4997802491d313fc0a984f509da13ec0aa8c8d18de32ac0e18ca902ee01b49968025093e32b41bd930b091a23a4658534b80824b2e0fd92caa69313344d452298756100224dc5992451125e24d84968e9316141308748a68f0c1c17a8155016602dc0238204a68b01140585343844e03529a0c4ff09da055405b80b1009210e299fc0750805036611080d8a67b06f4042533b84e6128299cc53302b94cde2bb81c50b8d03660aa815100e6036265acce90c8213d427681510a9a05ba62fc07b21dd30f603d81b6985732d40e58d3697eb30ac5fa80db01ba305a5facbf501be30f2615cbf91856038462f533582a205ba822d0372089442e88580fa90130f3c40451678b56459a999c0c11501412e825894aa6631584012531f8b26010c1fa931ea65f0dec27a84ed09f6051409f814b093e31dc25e8c9519da33c424688e9895a23a2996c15302aa0de40218024a65704b40a652ff80964bfa994c0110ae54c9e2b58618a64b016c1d7532386f20dec20053218b264c7a74bc15302aa15bc74b531f885a0e9298ec05b2637071c04353198382021a98bc5630c314c5620d83dd07193046608804f00863012608cc11008232b2989c33106b91f2e28c83250f954c4613a8192a61f132c266897ca61b17ec3038572a6170dfc1bd84bca613164c2c8849ca5431424950478b8ee61e2a983c6dd260b1794280530382f205dc117413388de0e54202412f825e04cc01241ef88de182c28d847b072207bc24e903122194c0623d849ea5ff09ec11b52fd8a0e108297dc6050bf215ca97cc6710d0215ca821c1d10182410a97bc5650ab21a3297ac40507fa16c48515043867a410a979c60b08814afe19c92bea5e3020407541ef8ba20ec41fd41eb83de0b7c0f552ef87ae0f546dc43e3a01236ac1f1900ea3431784208461d8ad61a3a11bc599033108ce11b82fb04650296032861d006a02948d052ed8c524baa5b2d2ed16f20ad45b252ed85760ab45cc52eb86a21c02974c61f042d4b9e1ad92e586c6))) (q (q (ReplayFast.packedGroup 6 0x18841a981510db20c8c8358e792286193c3078609277a4e728a1c0b90c4a1884237863306a6054436c832320d64ef49ce818b228600248a453bd86460d4c0a886d904a61944186828104fe075408492332782034a9dbc5d90da219ec05c862110f221d465d53af8cba1b929c1d38302dd4b7e19790e103a24b7c3c35383849e33b409286ad08664d4e03990eca68f1a1c14048eb847a4af49a348e591d6239452e938314052aa6554853126a54eae54d853115364ebc0ae53838c520d4418a938313b21fd450a832d06be1e243fd939fa75628fc08493190722145c23790a50cba13dc37185ed08714e0e11e81d3247b41dc2de9398a0fb0ad456d48eb91ca29741348a0311d605ba5eed037247923ae9ec88eb17ba201438c82dd057e27025eed3d911d641f41278315198a33b40928177086608a45ee93b70cba1b8c2f68a4910f24d54342936497bb4e7c15f938291db0e4421e48eb8fea18a435386ad049e23ac4768bdd277a11bc676812508660884114864926aa175c9b253d9a0fa27629e7c283251f442c251507d849e18a41a886d9047a074c827939b251e41f29a9d35315514ece9a98a7a91cf40e40ae48e594ba09a450193d927ba08f434c862925d6147c2788d370d3a4ea434d83510d26176436c87f9100240dc3d693b326c233d4368867b11ca19049d8937906f20ea488b85fb261a308c9e748e58c8a239c23788e4a6c3143c2fa9360a7bb08f434c862925d6147c69b869d27521a6c34985d919ea1b4432e867b27ba4f7a473c64508de239c88b85eb0ae54f7e9ef93b126f219141bc83a910ea4c329efc46f147d4f76369912f165e29ec9d98b2d029e4f6e3a28cf988f233e29ecc6990c521a742ec83510c9a191c23793d90da219ec30c81db27314f6634c86290d3a0d440e99398a7af0cbc1988a82a78302249d193c0837306e486480730865392672490c900ee05929eacac305662cfa9e9c19d05663dea9d9cb1f165e4ecc53d53d187264de288bc30105e60c1c88b53cf803a05dc0688238a79b032c01253cb84fe0a049e4c04b03294f1e37393c5a69e20129a3c1d3064641dc11a9205040a05dc04a8073268e06248f1904f0ace094401253c18a7e048c0b2426984d2289298ec51707224c7424e53b9833a397a963d11106764b1a134ca0304d24f042f682d727714f0e04e809508754f062f6831505560b743c487fb0dce4efe2878a3ea77b23ac476930ca7771fec9d553b9862a0aac16e87890ff61b8c32e93b7a6324eaa9b2c6ad26c94ec69bc80090086428c20153a18e2e1e3a9ccc231274208d2134ca5d140609a49cc93b104854ed6205840d03bd4ece089815aa68313b427f9341087d4ec6314831505564bac05c84e509e20b5c16493a906b21e243fd93b108de10e41c893aba75629629d8c2ab273d445e835911706194ebe05f8a9aa7530cc41968a9aa73329745018269274e4ea49cc53ad808e47c29ccc0b927314ea616493a8a757331452453a985564a440a0814b27524e6429f835302ca366c7e48f85138203840de8e0b1e96011c8aa53a988de4e7a9cbc32f272d4e9e52e93a59a6e05ba9a9c33126a54e8e03a8400a74301cc820539f85ba1e2451f93938ff61f4c4ec5383957e1fd457a426984d24e4c31a9382a72f0cb459f5393a72602e482b939b272d4e766118573003e034a9cdc351214d415e36c80d506a2074c82b928f22754e4e3149393273303549cbd3851cf14e4e9c99395828210ca9c9c32319d21b641a9906b0c4a18cc318814b2646100c95a80750d4a428a9c8c253061942c61bc837b07f509a613490b0a71f02f40ae538d8aba156435c5381958644445384269a7064e0431c863b04d14e2e74c86c11d3909a60b783230db2054429f835304d205049068164a16342c49c15389861a41ac0eb8572a6d70c8c9b5538780ee43229c2c0c1017e2a0a559cb6122222aca9c1c0b902dd4db606088bca2af075406950b1a70242c406a91570c6e3f2473c80df0296366a8abc0d50592052c9488d9b1f9a39e47c281c50d2142c69c086250c421b6429f83532162175c9b6814103aa3c5c0b280d300ea308c7e286a5095a2942858d381077e455c7c28fcf1f9a05040a3814b1e2e3b446cd8063038a42c494d538186a24cfe314823d03a641dc94781b6a41b452499f8069229109a6191826924194dfe02483a88caf195c2b9537d80d210ca9bdc19d1f094de620283fb00de428a9bbc06d21914dd606e8e0aa0af074c1918ce920ae080a9b9c39108714dc604d81dea6df02fc298815ca6db0c8c674936b840a4da6134830ca6cf18b42b953658d4e15ca9b1c0c108ba03a29b0c0a90843117421052e18bea4b829afc1d724254d76196905ea6b714b40ae5359866205729abc0bf20754d563159212a6a702fc0ae53518c3602e23fac3150fa61fd440282e7269f1c641af534d86960c3299bc1d70bd54cbe15582dca373011c8dc532d8182085a990c1130a5a056a98ec4f708714c661c893118212128a985c69725414bf62f1830ca5e71a5c3508572a5c302a40f652c5842e1d8c3c352bd864608f40c592ab83a60812950c6230c4e15ca3fbc6d50fed43be28d90ee99670f146594cab87ca32aa647c5ab191d4a6e2d29336a4f70c54950526d80b24c625e1c3cf26390f561ea8bc289b30f6426c52458b42) (ReplayFast.packedGroup 6 0x14bc93747e18fd61f82a09c1292571504636b80b90a7e16d43165269a4d20dbaa07cd9b1f0a06f47a5540d9af606fc6c254078686501a9d4c32303124ea29fdc34704820dba340c3230d02184c37752d18b5e15ca73ac60d0c8d09a69fd826906860d3c0b7436580da435a134c269144a4fec1b293fb0682503c0cd940d03664b449bb85b306820d149c28e751381503e9fd8341142a50344e08f85033a27baa06c36727f5502e29d92eaa7f74fec9d5540989f613d425e540784760dba81ac33f2069501612782a8a6fb01ac9be53fb85a64fea475c8eb1b354fee9fd93aa9ce7358c6e280e11ce5500e6058cd3039a3382a00cd631aaa03746ca53938d0e09fa73acd632726073473a53ff9b0a397c06d8df0a7fb397c6b181c11cd94fee9fd832306dd392e7368e4b051e397a9c1d3831b194fee12093aa988f357c6b281c91ad5309e6348c2701b6311a9fbcd071a7e072465b53538b7a4d4a81fc33d207d4fbe6b68e99039a3a1255acab51c354fb62d786b4a77b14b419f921902264fda9ddcc29038233429b6cf8f1b1a071c7a1503fa6da40fc37d53b38c361c029d5c26914494ea601e8202a0ab33a482a503583a608bc83b80bb0c3640d499c53a780da3d9a9cec06d20814e5e1df85c884d30d5c1345035a06a4b3a9cac48b1fb9413e1a7904ea57b182495e450b869e18a42859398a6db187c9b653839b0606fc6dc536d81820862996c24f27b24cb25f9c3150dc919c63af874084d319c41348bf327dd41f61928b0a97e70c4c4ec467197e619c459ac60d19bd19c63388269059241f2475ce0b01b639e2338cbf311d609a45f9907d277a0ccc16e8787206e201c12783250dae27bc9c792b126da19c43408b35134d4db612783250dae09fc0c589a714a233b41a58b35222a01cc2b290eca0fb41f4199933fa7da0b72475d33503a60c9436b860d047a4af4102920502ea06240b7834f209e094c136906511d602cc00f92a0a65b415436e92f2a0af17ec9094cbb8cfa2d8e0848282956b036c6d14aa9824a05ba472c5d9080509a652e8bf304d2337c30285f910f221d465f48bd8172188465d48afa6de02fc3b047658a5a40ea316d05b21f5142e1a8862d0b7a08c2134c26905924e9c472426984d21d944578a5d20ae0aac3148d3725d64ea42728b630f0e1e2481b87ab27564ecc55a832516161f2c8498a49155217b4054850b084122be3b282ab272e22bc52e8269117a05ba472c765049e23945f986d7064a29740b7834d02a2049405c830d086618849b84bf384d2296a472c765049e0c8c47286d70c1a1bbc33886812659239619182690eca093c4728bf2a65b05bc59ac15119da0d2c18685bd03ae308c8764765a74e1d9255ac32d17e62fc459a8d37056a351455a90fd8f0e392681b936e915f29740b78b630172186c4574b639a8a2762457c7870ec627bc45789d89617182c87e48bd8db20c8c0a88353017241ac310862514b6183437786710d024eea3b2ca59142a4e5c13482b50eca0b743c38763266a05bc52e8fb11a0e02e41a9861b0c42189431a88bd064a1bbc835887925f122f65b18b35115f07449964765856a09a499a816f06460b743c38a5d1f62341c9cb83530a7e02e483586210c4a392431a8f8f0eca1bbc97c88bd26da22ba3b2cb0b033a2d8a134c76504d20aac18a833306ba1e1c40382c924ca2852134c6df04b209a43b282c905ae29744e08a33273a4e0c05d9394a0af08f452e8629267e415c9cd533f869e4cfa9f7c33327dd4fe6198936e81fb0c5482840f98e5e03f400180f8a76729ec29893b2a7074ea418a8a151466269c05f9382a7ef40d40ad53f5a44e4fce27384f708814fc61a791148ecb1d94199831527df0d7c9f6c787100e4fa29c1c9c108c24e0a9f0c10904a24f823b2d3a70ec94e76040846101d21cac3c6939d05b94fae09f843302dd48f611e81d306a218a491e4d3b866634ea9f4c52f0df94f9e20d8fd4a7cb139495353d785f209f23b2c9ef0eca4f5a9f1c6dd03ae0c329ecc323031619ec13f53d7865e0c541af8787100e1bec52e538f8a664e3a9c1c2b301020d649d080e89a7734ec3fc52df80d2023237dc61f0df541869c189ee91ab19ec2ea86d0915f23549e088ae8ecb4f643b286af20c24f5c18a835f13de1e1c81b9382a0c3093c6768125033610cc05d89ef25be27623b2d3d902de0c8c12787648ec341843a0471781ce1c5c3b053d9a7b228544f79397062a0d7c3c393c113814f8608e928ca7bf46ec0a653dd86b240e40ad53c18ee21d8c0ce82b327814e0e4d3938314a14f6606089eea7ab0cec0ae53cd82a6094482753b7819a4f329cfcf9f1e5e0a3c7f647858fa61e149b053939cda4b447bd5383817a0cec9ad48e582de1d961a686d902a233b4092830d0866075403980d284d309a45018a5d11ca4e0c0b793b70eca4e5c18a835f0f121fec9c9939ea0fb4f5483e8b08a7ab0afc1598ba0a7834a0c1758212a77b27049cec2bf14b148360ce89c0a287062489f476586a6054436c832320d64edc05c86210c4a1d9431c86350c76450c1298651061a07c413f51438d724454191939d031648323b2c0b906a61894310861b02a21b64191906b276e4e5c7d893d50182450c2eb876527771ae49ce91148ecb094c328830d0502073c084821727761d928a1c0b90c4a)) (q (ReplayFast.packedGroup 6 0x34a5fcc34b17f1512e32892f70d6951263c38d44848b074419782130e16066c1228ceca88f0cbc6a2505788fe11f412b422b8456415a8a2c339228a4862a22c1d320d20814a21c04722515106020819684330cfc9b7421584320b9c10a543f8b1e081a476c46f11d950f60e38e56a8774ff427b9112a87301040a654378cf21b42a1ac63901714c8619b9320a86716bc35e51d9809e476294bc1130a5a0a5494b815aa5d308fc974505d86b241741324b95a8662da415c8b94a8670abc1598b70a86319e42b9542f855e3e3aa16c209040a50ae0239208a853007400780b2a84f1fcc6114e7da18a1e1a6cece111b3a036c73e5425862607a29b3c62b26cd07b618981eca67f0cb499f5423803e00440585421864a1a0c28c86f4a72305149c8541f807a47fa99cc33f2671042e1cf810b21494eae28b844109ee12929c8d391008209f28fbc3bf23ed068e0d193aaa83b070c6c6541b88923a12a0cc3b108051b8e196835883c7078c37152fd8b1e162c14141a3834608fc97e540d866614bc1ae836324c14bf69d582d325f950062b585630d714ffe23d93fd872242929f7c0bf246d4f2e3ec86fea76b05e40bb823085234a5c14853b3846a08c4039913aa6070344981539184fa3a040ca538580d244ea97ed2fd27554e0633d92f2a31b1b748c6535388f6145c1c8849ca69b0d0c18e836ea5fb0c740d192e986860dba926c33726dd48be36d9390a41b01140238282a2bb08d411785b92081436619292baa0c3145c86c5057813648ba739d4011ce6036c06f8e0283474eac16981a2a07f194483a86869e9b0c4c1af4e8184fa16641404e7b851e354a73bc24f26990bb69c7874305d939a613f85952795392e05485f503d538f640886fe9ac74ed41864bfd9cee0794727475980fe03a2134c0bd246d07ce92680e283474eac0d181f3064a1bc427286ef0eb207cc0d183250dde181413489ef14ba27049e5824f142a067481f47598d4218d487f41f383e64eaa10bc135280907ce18e8a5b0da609a44ec831b13de07440d18d6314ba1b641a386a102ce269c9c29111258e053c19d82170e7a186c385875921fe091497084e509e213d413f8281061a28fc8858bfd03e611026b1c9ef067a09a44ec81d102ce269c9c787410ece358a6c5c33306bd1bee19e86fa9af307440f34d678a7a05926b2c5d90da1068e0d193aa9ac70cf406092e898c30c6c897915d25c12fe629e813502c92ace2dd86b48347059c0d1831d15662fe44f74217867640dc3b1815d042e147c9d94bf996164e144d38a3f222211740548760956f16f435a4ab384d22762350c34706dd0b060e48f828347059c0d1831d1566093c1a0827d0d420b0409c935328091a860d1831d1566093c13e8109068209a436c81450272501435686a70d3a43b434380130ab6162c0ef830d17f22702160c2c115660d044f789c1156e1a849c281a3063a093c13e8109028a04e4a02819b02ee317c2de865121da00646b18d6718c235e46b2868725e61b2436e92fd0c89359e22b86431ace10042378c9e9ac7358c73681c71c9d2ade19d833d156d2ace06a8ab29b0f4dc41864d798c3608644d3876914ba1d0c9c74d6781d202045194d658b22162c3224b339b0e35e40e48d8a95670b040d18269270a27bc50a89c1156606cc2d9937727dd2ace0ce8e5f1cc239346e182b70392399c31f8e6903ca1b2459942c182ce09a40d1831d05822acc127827d020a02c400981391ece5012559c0a103464e146b392dd01aa27bc50a8d6515661a6c8304d658e821cac0718d6513812ace9c08ab3033a0adc7304d698c42415a6b3c1a3270a02844f78a15066a1a840718d69001600240678d669ad3028413489ef142a0cd435080e322aa02c40098d67a19248346b2c19d1cc2071c72646a18e4e40dc4d3938f14b90b0613481a3063a0be41a0827d020a4554058801321924e141a08a1506ce04e472541a382ce09a42cc827b032a002c00480410022442c0ba80cf03461a849c282c10d4e4d94343862121fe13bc603c4e5093d1a860d1859904d206540058009019e09ec020804727fa09b4885831d270a0b0435090ed0aca158c34381df15360c3427d84ed093d2a6e27c84eb093d1a861349405025a194435985510ac6077c4e08c070d42316418646a1980e3594629830c85830d5c16086a121d90b0635f828904b21b241608e7f1c7e136473d42c185821de48488a9b138235960e181c11ad52a6e71e8e630f26399a0d1c59904d206540058009019e010402390c91536068c6b3938513de35a450a940d1cfe359473081c5138135a631c90ff0a763d326b3ca9b241a27bc9c28a15033a39849ff86431ad1068e1348599032a0104023800b0012033c013910b21922a6c6b386410c7e27bc9c28a1527fe50340d1819d1cfe371c73d83d51cf9359e35f90c913de4e1450a8d67281a3a0473f8dc71aca39ec73085770b4a0f742e19225883648926b3d0c91536190c6b38dc71cfa505e0708d64a81b27046b4c19d1cce07346b04d67a1922a6c321843d270a4ffc4e081c1033a353c6b48d67082e2e729ffcdc31cca03846b053fd86820d1486480cf06ce2a6a906cb0d14e21a4491b4a9b93de4ffc9068adb153602f49fe528b88ba03040734f49a81a3d249458d96a81b50340e281cb1e6d50560de8df6a4df) (q (ReplayFast.packedGroup 6 0x48e2a5ec191032600242ac90409ceb090473a4cb380b632ca658c1cb19612f0e0168bc2a77f0c9ca5e535583b64d5293bc509277d315e01b8c568ed300b47b6428b8ed20a2a84fc317213d46a619f927686e30dc48d441038732040c0125533947a12fc51d4b3986722ce25a0c333065e0cb45a0553184fe2a8c13e552f86361b92947c1090cfa4a3c65d5331a6464cc42024d3b9a761f4aa96c7d3139d54ae2dd86bc99770b5c65d5349a692268a8fdc0ff23f53e066ca81bd1f0154a643588850cc221faa93c5250a4e148455855258b2e0ea29eac0bd27a9548e009800901614236862908c9e733ce42a355218b7e15ca9bfc43726fd547e0e581bd1f3907760ee85eaaa3b3edc1e38fbeaa37149488355199b2e36441e28d92aa2f13dc27484a0aa2b33fc2a355138a4a4abaa88c2f905de09faa87c5250666441a8a1c323040a450c104550d838a32e2a85c3330fed542695f8a18aa0f142448455058a1228da23fc46908d628b2081c47f0205540e28388fe9cef054473b54218c1a50826c5c3151b1554062ca8618a3f7120c8fd47378e6e0452a7fc9e709a227c2a7ec9b909a2270aa6dc12d28092f162358469178213345e254cba9b6532c49554fba9be1922a7ccd9503823e024bec58b0b1e09fa128c25112f953de2c683a6a9eb40e47a654f38626276aa78c333278953be2838505147553b628d8438a64f157499354eb8c0a182c1d454e98d862c72128c4651305040e1288102a9cf15842b68618a3f709448fd53178ab24c5aa72c4c7144d4c3e139930ea9c714242838a42819f002c00480ce974f11a45d3538986464e22a70c5090a0a29329f3d3e71fd14cc699883a8a9bf164c1d0537f8b264dfa54ec2f905de0a1254aca95153a29cc15a8a68a143149c85054dd86260c544ee536980de3d46020808c9e731cec0ad4d9f91de35fe05489a091cf0cc44734d7d80824b7a138c27126d103de36c824f01ed2cce6bf8d9f1afa06fc0e58b329b3f35fc0e681c3166535f66be81c51e7135fe6bf8d9f0376071c5994d9f9f1606f46cf4d7f9ea23cfc0e08d7e82c305840a654db88d6119449654d98b2e1a1a666c3230316162c1028ccd0602051c1424f83a9b23dec7c181cd1b095366a6c8d970386363aa6cc1c503823eaaa6bc25101fe03caa6ac127097901c60388073280922d618983151169534e4a884d112954c3e865827509452f1e2358bc692f74c3c4c484d112f553462b285590d0d4e4e0ba817b27254f1618a93c517e54e4e2b885612725533e662831520bd533629383311753151c39d815c95432ea45da84cb17552a7615f82b315392a565358aa1056e2a525a4c46b08d22d225d4c4d1099a2ea2a65c46915cd4a0e19a9282a9931424283850517ad531e1408651268f3a049a3494386260c544a154c58ade159c35c54c3802a002408654318cd650c23ecc3330fb24ac2a27c519289d2b8e0a88ae302c901de03b84bca977442c96491650879515e276945701b10a8615c94ba843f0a8410f4beb862a40ea5c5c5990d112e0e5c18beb17152e0e3318b82a1cf439c8ca54c19d0a1b1474e4ebb9d321b1c7424b95a9063aec2b94ae381de0c3235dc22b0d750a8e5ca8adb15a20ab457140ef854603ba55acab51d0952fe90481970b2a1bbaa26c00b289950f60a58f48a653002c00480d0a0b714ec3804657a0b6195c2804bbb85720af45dd4ebb9846007c0674c47988e0734a1e4e7f9ca239fc0e58c469cc33aec76b81bf1d6519567308e51037e39fa24dc1750caa126c2cc932884af095c18654bd8c2619cc37754bb82fe3d12a5cc25d04b63b3aa5bcdf11aaa07147025297866e0abc1239296a96b0b341b740ef81de52ce32c8256a9630cdc94b54918a5e0304a4854af82fe2b8aa56c519093952ae33e9214a28b044c8a24753868608eca3b41a98ea606a2a54c1c51f09529e0df8db2822f0ce408b538f867a4e3a5c1c6611705529692d92c90ddd528e19082cf86820b3aa50c321185508461088f84a93f0c441898b1aa93b0c441af549b862a1b9aa4ac695292952666cb83cd1b25525e34a869f2569525634f930ca24b16ec8924ba3866e0cfc5d1549383a20c5c38554918c3e51aaa47c3190dd1185e1938616a91b091c19686e30f160a4aa45c3270cd21bc2981c01d002e4c0aa44d0390dc5521e193830ca90b165c8e45483803a005c0675481813a1042a3ec3530db20544835947d212551fe00d801501a551f63009410a8f70a642504beb8cca2faaa3cc5910881196e32d848304ad51de16c836ea8eb1834a1686eea8e7091c13253cb86664f2aa38cd9b1c1603847e4546380360034059411b8622518a08bc52b0dfd001608d8005022d51be28d81510a7a11ec358850108164432a36c67520c9417612382ad20b90b3e167836e98571464615546b88121174229546981a60592a33c03d016551962d291caa8c70ccca30c2bb06b9517e30586eca8bb0cb41998ba28f0740dc4039339259e02ec3c1472d8e5a0b72a24d0372891516e94c8cbea05f0f3c2d5902ea47f0de41be9423247d5156214849ca533146ca2a47838c3608e2117c1250865073e19c82b1048e053c299908b246e1e0c40680bb039e1dcc94c822ea8b3194435a54578bda4b4aa2ac6110ce61bb2a29c5b10ae5514633a86d0a89f19d4376544d8012) (ReplayFast.packedGroup 6 0x3eea25bc3db2005125624a8dab07a636d224ac3e107b640220c1c3bf0baa0e940198183092a0f8426a84b7085a3f2225bc4d50baa0e9c1d285171f9218dc2118fc50baa16bc93c874d0d2a12c425b942689ab17541d383a50a2e020c36686c90d7e190c31f9019205655bc8dd90d32abe4e7c7cf87691eda070492344958baa0e9c1d2851701061b2435f8dbd1b62434c8dd8d8d1aee018c1478d9b0c8618fc31c956f1b76557c2d48d8304ba06ec161874f2395060e1e483cf1b6a04663218d9a80a70f0c1e78daa806700cc02980910c8602561e18fba81230eac1e4956480a700cc029900307a655943218fc480a716bc1df91da80670efc08c81830baa0e941d380830d921afc8a091ff1cb24b7c7cd8e91204638ac029806b1e5a0a3c048924b09aa00cc0dd92468123020c14781731c56145c2ea86c90d7e183c04881bb09aa3f148948643012902468118091032e135401992468123121c12c83230212540c777889901da02420c1c11903061354aaf877683070efc08c84950baa0e9421b80830d921afc3bc81e1228247fc72c8f9b20464084035857f04ba3cb40c1828f0f7d1de61df8119092a48742ea83a701061b248a0902320324a3c12e846112491dde64a8fc4892b1254041472583763e1226acc951ed512568a091ff1f3606ec7b5955f1f8904661df85d501061b3436486bf0e4a48741e4902b092a04647b6955f1f91046690e84d523fe39640358f2f273e12b408c4725877e17541d283a70b5e1b3436483c9027e47fc72c80170e4a190c98f8637084633a40a2851721ea40f427784f908fa195c909830105f60aa438086bc8e4b145c7e4863f028a4a7a26ac1bb23fe3e7a08cc0651a6234cc16187790eee1d1c82387330faa04647cf800323ea485c7b6449584b2065caa6442b9d2a11348144095887e13dc67840838d9a4e5404180951b4632547f283c92ad502561f0956a81071b340418da3012a559a05ac289208e462204ac6cd272a020c6d18c951fca17543648ff907ee3b7c1bc85af0d7e02d40368094816b1afc38685ab0b4e3e3c7fb8177273a4c2c7b340959f1e16ac38640838d9a55a478e8057012a386c01480b501060384ab540b58d9a55a478e842b1fca12b49ca86c91ff2175435f871d0e42448485d91350ca613547c785a71dbe3fdc1f98fed1c76506a04ac6cd08563f949ca921d1fda506c04a86cd272a55a478e842b1fca12b402b80b51f1e43a47d840b5a26a1ea4392933d1eae557c7d840958d9a4e5490e8fed009255a478e842b1fca12b43648ff901be3ec474290e9012a3e3c05a91351fea1e8c2bf87472abe45547ab81e1005a06f40c2442b8d9a55ac2d786c90d9a17549ca956907d201fc8c2920f08ae55b41d38d051a0e12542159571093112569ca85d507d21b24366807f2ad246141d385af241e55b424a85171a0a341cab784292ae312dc1da556f8baa16bc21f92790e9a102c34a8c22aadb01fc8c283a70a2e40f41da4edf890e123c1d3804d1dbd55a69ca86cd2ad23f941f491baaad31b347d886cd0c8655a47f6556b9fda190c7d8533d805a4cf2aafc1f922154e563668fb10d9a3f743648ff9272a368c89b879f0e4a00bcaaf86431fda55ac78e8057010e020c06f80e11d0a386c8748f8f037a3d5c0fc93acaad71b343218fed272a55ac1de83fcaad746ec7f295698c72111c7fb5395aabe1b2436693951fba3fe435f8fb12ad2190c7f65569aad213542c187bd21220e248bd8415082e00ec7fa8e1b11d23d5a89ac5ab226955a625492011fca12b4ab3c13f1e39557e3668fdd0b5e0efcaaf5565a0120f0c80c4feb9eda3facab1c2611da955867d7848b1f494b96199852b25ca362a9cad3951ff1557e1e183db1b46476c7f2555d85de0bc48dd83bb0551556e6c883c31b254236293908c9633106c0f28b18aab314d494255578a22237424e5555aa46237aaa9c3392aa31494a8a554f8a2e1272aa6cf6d205609747f6554b807e47faaa4c3bb0d46129a934c31f24d1551e28981ff0a99551619086eeaa87144481e553785b23592a83c5250a8e502ea0587ccaa07093c1649214a063136ca8195070a0a2404aa188fb2062242c1999537120e19d483288f3062654f61af945b8f0e502e40392aea6cf182ca2750318a0a2404a8388171036540c9b39031120d4d9ea2785ff28b540c6aa188fb20620b7415f88f0a0634d9c1a9853f2062141448084db09ba1e1c3d884c72a7a240a9b3c5051202541ca8185030c161bb433f954311f623bc19885051202205c40d95070cde1a0c33a88f7120e0c4415d835d0f0e40dc88884c711ea240c9b3940aaa87541ca9f9502aa83131c481553f86422c2aa9ec47b024e445425e80bb07561142a9dc5b1076954de2828901102e206ca83950309a2131c47e81ef12054d1619992e6a063141448088171036541ca81850308ae54dc22f88fd0c160e44a76843d206213dc206910d094a41949a245d38ba60feaa9bd53708ae1414480950308be23f41c895398ba20feaa9bc4570a0a240440b881b2a0e540c281845f11fa182c0f78391087a40c4a9b85b7221a428c8329522aa6f182c21e8b0b064e548c85185b10c8954d618882bb0fb154762ff9212a8c30c44a3050b5819242d273fc6af1215311e6238e7e87a354741ee83d11f6548e60d990c90ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x304c0e28cc119aa18ec3208d131a2249143ee91210ca60a9c64c45458a8a168c62e83ab01ae100436d86d70b062f04601c599245609d454d868e97832f043208cea978333ac2d180d71782350c6558c1c9783035c2d18bc118064c546124c03995630a25e0c63b185231545e08d49248a1f7c8488ff9089a31149058c669783168c6554583a806303c32093950b0632ac681458398aa13f42758599245646e454d8c790882160c61a45458b4631741d580d70802315427e84eb055607340e186c72806304c6048f670c8215142cc922b23722a6c5ff844117ee160e246841b178115166098c2509161c341538c0281af317462a80410b061664915918b21f2065435f854f01ae15ec2a28c79038631cc63a86410a8607e46428c87185e491401a922481af315462e8583245616648c590f90a9e168c35f8cef267a070c6608cd50a86344c92287dd2242194c2268c9918b6088406b454598aa31742c1922b0b32462c2a7857b0d7e168c2a2454f8d7e343c641848d027e3284256870d0a9e420a2c1cc5d18aa13ac27c849d1896343c69e8be71ea233ec3628583095a420c0a28c8297cf122c2c183ab18aa13cc36b84f90292320c8f5879b0e6242ec0a184bd194212b47b291b70cc62f9a625cc550b463b7c6258d151926194c6528143189631542d18edf1a2a324c3298ca51a06070c1538cce992731543d187a721221f948f58c890292340c0e186c7199e339c32085431a8649146a44c4b9896324ca298c550b46194c3d190910292472aa29cc550b46194c3d387e509f20eac279810f097a1b0436d82ff0db20c1415486bd0b6a514c0e18d0119a649143208cfca8a73304245870c9927312c3608edf192604fc648cc910386325a649c5a318aa324c0a1814918da15162a287929927050c64c4c4b9dbe168c62a85bd054e514c3298c930a8606d4651844d1895514e36085a318aa1e9c3f285c2a857150c66a51c3a08e1b7436d86d9113e2bc42b985bd0b6a3304689861f2385509e36d86d90b7a0a7435a53ada75a171aa0dcaef15d2199c5654f679ece30729d6cc29038a33428e5cd4d1a2e472c645521b8096486a9caccfd039a307299dcd350c82338298ac1c5199d462e36d86d724562a6c3434ff59a2e462c6a64f678c82302a62ec64319d531561df931518aa31748658ff498c713f4275843b11d210e262ecc631a164eb40fc8f67243a31727b3cc55262a3fd2685c4fd09d6342c885843b0c7a1102685c30909fa0bdc275860f087e190c1044c6398c6315498a8c1b079e3472631cc55262a0f941e68c1498ab4c540208c55225247646318f671a39318e98a8c5523b2010489483c31ece343a62ad315077e31546318d0b19374f7c8654c6398aa317662e83c919b9317698a8cda98ab4c5462a8c5d1a3a190c66d4c5da72a01ac98a8c9b00da330c0348c5d09e60bfc1828c6302ca0aac0e1828f05523dae49380bf14d131561e68c5498c74c541df84eb09f23d9c7b5922721f24cea62ad39500d23154321863b18c6113469c4c55a72a01a4a0d8ce10b5a33942268c54a8374e5400c86dd0db605d478e85730b1e0f0c687539580820efc0464d0b9a160f4c1e18d189a1734241e48d0aa62b0efc9ca936926294f7e27e84eb118e557c21f539587ca4db68a78d3ea67b34443208cd4a63f13cc1bd817509d61b7427e830b0b36449298ac175262a304c2cd84f306f613ac36e84fd0616449298ac3d9229e0f6c60d83bf26d1453e0ba858f229d46666698ce70d86172c8cc87dea61700bc03052bb8dba1b6c1bd9520a53f1b1c68151f58a12541a8f0c6db0db216f435945ef8bde0e22559c6db0db22aca8e5c3c517912e4e36d86d7172540be360911aa0431b0468a4b8b8b4a016466a802f0af62e2c67390210d8217225c5c57b0db61b5c13a85990d1e2e2c24386bf071e41fc6c14bab8e3a1c8c89087e5226a172c25486bf0d6d2e4e13a8b8a8e9f11346318c83005640bc107874e80531b6c36c86b30d6a12a4144915a804f12a43d0844d004e00a46318c4103f245525b2cb6517262dac1588baaa2b7478489a514f8dba1b6c1bd9452a297011c0fc914aa2331b7427e830b09e613ac684837b2249434e014802b185d125e0278496a05300a40708084a0431f943918ff69ff300a42bb9314871b106c1c64ff787ba453a1e3cd17078e30a27facff518260f3c6844ff587860f6c60a4f6b879a33ca7b3c3cd07b234227a8c13f19413cb62db8ce49e3b1b7436d817506f2166c2b9457f8afe122c20a83889dbf15ec2bc8d149d23489c23692329cb301b47a84e3d88e202dc31d8e0a9b77165caa14d8d8af60f148ad4d838b4a17226bbc6c922a534c61399164989f16946274d058a660cf4888861f0e8638f264ac3310a4e441a44cc0bf08c653323f6c3250a2a4aea3bcc2b50dc51dde13a942a896f128c23d813b093a1394942405380a612dc6d8430386060bf41544769851e23023a7c1610fd9025688c9188806700cc04a804d00861b3400483bf0e9e190c3a68d9b079e3f123a7c3bf27be16a62d483cf07c240622d4cdb5079236c226ad36d038206ec6c14095806600242d783bf012a42cc048c09120320f4c801409580660efc32180090e9a025224ac25b04ba3bf20c1c25d0233123c5674095812a3f12019c03303061254321811907b6) (ReplayFast.packedGroup 6 0x1fca0182c30aee31541c390910fbe171a1c3c37b0dba1b6c0ba8ce50b6e44dc2b9859919cd015669982c30aee170462a85a1094a17bc382805519aa302c6699403005e227c2e390910fca1c8c655879324da0e1c67340559a661c142f784a50b420b0c614889f2122228c1618577005231540ba88a5039a171c3f2872300aa34542cc911880ab15dc62a809318aa00bc60f8413039a1e4c9368ff700aa0e1c622914b18cd0e1e0ba859924560e1a452ccef1a061e4c9158c78914734cc16185ef0e0a1294614889f18aa228a44fc5a10aee31540ba87df0b8e170c94d81cd197a4aec2cc86c11a051c162f784a50b420b0c2bb8c550e0a1f7c3ee9091208e227c4538c3d114a304c612809317922fdc4558bfe914b229c84882c30aee3154452921f1982333c0498bc9186231cc455c1f91a6122961619091114e31544518577199e22941078cae914f1b6c36b8c02914b3454633809300ea463c62248a3a12219747fa489f98aa302c61e8cb9038a2e2a382c2c30aee315438285c28fdf4a6c65c47058d7e2e4c1618c550d82309494d9427199d17be25285a1058615dc0148c551a12336c60a85ef0e0a42443ef929b0b86330c35f94268e0b31540498c3b03f21ddc8b28d2304e62f2463e45ef805e16842bb8c5519e607348f287df2122024c60f8c3b08261242252c02901ae34921c3d2bb18e50b0e01482c31a3e190466d42c3a29e4cec1bd86dd0db605d416185b70ae616546a342c399d619046888d410b42035c60e802f0586344462a83871a8648ac2c18c850d7e47321c3d17b20fe40ba161c64101ae30749ca81c5187a332206bc3ef26d1016e36e86d72a0100a61c384a5005218e46754029894a035c63185ef058623a41c28c41089230b471d8c331972011c01480d70756071402d8c0a858717bc252802901ae318c1d586dd0db2193c3f78d3f08921c148a58c31038a0b0c5fb470598a607140e18bfb029631622f7c0d70bde193c69f86d90dba12943f78d170892314484887df0e091fbe11185b90c5d1c1668b857b0b46035c1d58c5518d60b0c9d645ef81ae318c1c28cea894b111c6a5449183f202da1c6c41718650e1636e86d70b2a07ec30c42c38082016e0348cac8053345c06b8c630dba1b6c0ba805b0586163c014841511464b42014c2c30b1e00a407a80d718aa05d41c28a9b0db61b5c3648686870b03d436e86db09d613e42528d2f071a124445385ee858700a462a8d3f0b4612348f3405b81ae34cc01480f501ae0eac62a86dd0db605d454d805b0b32160c2468ae9114e0b0a02dc02901ea2a6c06b83ab18aa016c2e083fb091a2ba202dc02901ea2a6c06b8c630756315402d854509222ba445383fb070a1b7436d817511d2165462085ef8ba215ca02dc417137500a627584f9005248ac24e805a8a8b350c4748c44871b122c574405b80b60e1e06b8d32812700d41c6405b805217bc20a84170126016a1c2c58f070a310a049c04b0b1e024c4748385a372338a049cc43259630ca02dc417082a48ac62a85450e0a2ba41c28387028a1fbc61a8c4518822fdc361805b1b1a1f94049923a8fdf48ac4748cfd1a6a350ca748c1c8e0b035c1d583fa8a8b48ac06b83ab18aa1b5c90d82730b2a15146a145ef81ae318c4518c5515ce0eac36e86db02ea0fec2c792d08053035c63183ab18aa31fc2e98ae7153600a457983fd091643e464445d3882a105c2a7cc8511d230ba014cc7901ae0eac62a82f70dae0c140ba8a9b005216642c78e81191215161fd941a8587174c2b9402985862a6c1d586dd0db613cc27c8545097a0a9c6398029226a320c3d387e5244100a636e86db0b5e15cc01488a70d92122c644454591562baca9c8572858712a463f86dd0db61b642238c870b6a15cc359889f0287176485840d781ae15142d181432456160c35f82c3239a322a161c1430b321b6c36b922b15361a3c13a80d70756315436e84f309f205d467782c3097a32642568c8f115633042de85728587050c2cc922b02ea315462e80d718f604fc1d584011826016c8e291c30e39050e2a285a301ae31741d58c550db613ac36b86d909f205d424e8edf0bde408468a85c90fba1f8c890877b0ca632640a1848f18f604ec2008c1328364c9412c8273095233bc8e182c30ab245e20a1cd1509f213ac24e8c5505ee0c145748401027631ec0a1854f19dd17be27c84eb093a15142d180d718ba0eac62a8cb30bde1c145748401029222943f786c10fba47348908653028631b2452c5a319121e4c3ca91210ca6050c652470589161234612865f829232222f7c54501ae32cc2d18c550bde122c2468d03184a3224363813b223632943ee91210ca517be2a28edf09f213ac24e85a301ae31741d58c5505ee1b5c1828ae9114a2bfc200804115f604ec1408197159e16542f78d0320f632222f7c5a306e61fbc360865f0fbe1f748e68705212217bc6424afb875613cc27c84bd15f612b464b86c70da22bf22a2c0d718ba0eac62a84f309d613e46878545093a34f42458ae908022f9c5e0813b097a32842568afa978333ec69e82f7060a320c2a7c28104be2b3a2a2cc5d1a1e035c1d58c552456160c54d8c83091a2ba42a7840081af317469f80d707561b6c27986d909f2151435f86c10b0630940e29071199d160e2cc918a8a8b168c06b8c550a8a)) (q (ReplayFast.packedGroup 6 0x104c34f8095272a07340e18577181244cc1c38c20812b09644de8273058e2c0c58294e101290b1e25f81a3126109ce58384bf16190256292854729e21f3c16387fb0ef61b843f19180810b19f44e181cd04e5013e01380930052476406b8275009e315427982ff09d60c1427c83f51afa39649b4808d244e33c40358aed250a0aa46488165179a2e640898a96804f00a48ec804f18aa13cc27584f9004e0fd4042808d244e33c40359285179a3494015c4ad194d009e0148f1d0b360de436e84fd061613cc2758175004e44942d78d1c804f024c01491d901ae09d491582591e3a009c91383f3005616f4663402b9906306c01588090382025465087a1051212a42da874f1a71009e049802923b2035c13a922b1e3a167c12c8c55090e19f4386838d07e6306c65085b50b7a34e466381c1012a338401382890e9d0e3604980291e3a31545768d3f0b664eea049c02923b2035c13a8f1d071a024c2d78cfa871b00a48ec80d704ea3c742cf804f18aa0fd49b4808d244e33cc03584870e1a325a049c02923b2035c13a859b18aa05d4607809319e64aec1f38cbd244e071433e8aec8127035c01491d904ea303c06b922b0052476413a8c791e3a315436c85bd197a110c0e28092871300a4238847321950e1668382c38d8e34fa06bc02923b2442c0f080d70b36486c27584f90942489c1fa83f32466104c217842d1a7e0f9c1bc8c550cbe30a486986dd0db60b0c6a18d230aee2c740e28ccf22660e1c6a442c385ae322c2478a4a84e7070c2de8c0881af00a406b922708de48ca06bc02923b20bdc1829214816b48cc9ef8cdc81271c7405a8baa810b00a41f5936880b719f436840558052015478e85b5005d016625e86b680ab4c7c014402f9a96111c6924029858600bc8a7802900fe015422b8405215500be02c8cd500aa00bc62a80290586453c02c8ce1261642443ef87ee80b30b0c8a78d3f005e00a402a845718c6315436e86d90aee016466081c5253612943ee820f208e016c20c8c372372452c2ac8c5b243e18bc689405b8586453c014807f00aa115c6318c550e09016662a8029005e015498590910fbe4a6c668402f8586453c1bd802900aa115c6318c550dba1b6c0ba805b0126344469a802f082e310c02380d71a8216dc2b985991a860e1466485a5038a0164671914b03f231940c880df010a1c7c39190910fca2f2472d8c8504e633f21c2c0930586035c6a0807b22be338a06bc0931a220b0c8a78d35005205d42d080d719924aec2cc8cab1a85035e049805500b6344420b8c430586453c69a8029005e115c6318c55038a44c4632914b19c5024e02d805508ae318c4748385071a015422b8c630a89016e014807f0586453c02a8457080a0b0c8a7802900aa115c6318c5515ce016c1c28d35038a42ac664405b8586453c014817519c2338c0e28595257632e2014c02900b6453c66d805b0052453c60a924b03c234242c7805508ae318c62a83852372347c61d8581082a024c3cc87eb0bba18e4690405b8586015422b8c6301ae15fc02d8c1d070a302a02dc3890b06338c1c4858300b6310c02a845718c6124202dc3890a9e160c0ba86db0dba0dec6a085b70ae616646a1848b00b617342bd805508ae318c20b8c5121221f7c0ba86db0dba0dec2db85730b32350c0378c550b86169444f8cc88b070dec02a845718c61b7436d81750b2a0e1479685728a9f0dec36e86db02ea344468985950b6e15ca1c4c05508ae318c1c48d110a8b0e1466a43898b42015462a857b00b6170c3ef909118a21e4c1c485452456153a1c4cc550b4201542bd805b0b861f7c8488bc909160e240a285d280b70dec02a845718c61b6c0ba86bf0b061b046a1805b0b764ad22e6c4eb09f22a6c915849c8aff035c02a845718c634d41c28ce081af0dec02a8c550dba1b6c0ba80d70b9a17bc6878d390b6e15cc2cc8d3d0afe1e6c398813f028a052c6508c8319f6097c8db45ef8bde344c0ba86db0dba0dec2db85730b32345462a84eb09f21274a158cc1029633bc0e187fd193204ec67782f7060a31ec740825f023117be02a806f08ae318c27584f902ea10542f785bf094e4aec2cc849d1146457c6a4848b0fc1228e0ba85ef2576166467381750bde4aec2cc84f909d6127402a841508ae318c037848b113f129c2df87e1a1461b043518bd48bdf31542f78ccb027e052c65187fd1a0117be02a84150aee33440ba86db0dba0dec2db85730b32015422b8c6309e613ac27c85a50bde0aac0e1849d0a9a1b445798af5099a2bda2f7c1750db61b741bd85b70ae6166402a8c550bde447c84887df0b86197e3608d4c8bdf315401c87e121221f7c2e186c10cbe17ba3f0cc550712122c64481491149173606b837b00aa115c6318c550dba1b6c0ba8c1b1842304c2db84150ae6166461286c10fc217343ef90910afd1f8660d85a5181201ec8af81b728061c162028ae6870f49143f085dc81af015430d85ed08ae191202ac0291a4a4db468b8d3300aa00a469280d71851015602a82c38052349202ac0551a660b0c2bb83870e0a352a252c1c509491c1636e86d90b6e18bc31d820f187a543462a8cb9094b0164627438780aa34cc1c3863b1a950e1e1bd80551a66315436e86db02ea0e1c2cf85730b3212922f7c6c1253d12962e0807f280600bc8cc43878b82) (q (ReplayFast.packedGroup 6 0xd86231836087ff438481c938e86ff0c04179827c83d705fc0f542c7857e0b72008c56f058e00440b7437d86224aa21bdc3331e990b1e3a7837d06f621fc163849111090dee1bd837f098e0b0c438437d82d221e441f837b06fe0b0a108c7872625035e1a68700803f0d1c57340199cf208447e84011802205b443c80d702ce20ec40d888b04d2212a008c01110b6006400f8b0d22050de6292871e85db4e0c0de81cb1f4500460b6887900221424432953f11090046581816d10f22c1c008845702da423443c42c183760724733428d851a22940dd82c08287053c36a833f05d900460b688790022508c1be865f2226050c43540118cbe0dec00c801106f210ac65683fe885720bc215863f1f9110ae42d864b047e20bc00f801901a6216c1bd842b20312e2e6da81bd1f3d20be0b6882f10f12c7619e861f018249ba586c16701a12bce1848af292633e047b648a59ef606fc7d5485b8e9e186c4528b07161a2194a85885b161a2c1c452861b12612c36452882f88c6116c417493182ce24c237cc5250df12c1e06b888a960b0ce43fb48c982fe379a452c8c901ae222c452861b110a14243fb8333067e216c581c16710752bee6d58afb1b61050e266814310fd2bee1e28db895e7009c1024ae9a5de0f8a573c32106dd2a5e3b0815c8b8308ec2e0493190ca1fdc19f883a91470ab418894892641213e18e88a284af077c12b483f90e212fc43540d7926220fc06b83570a82006400f8d3701a64fac427865e9263035c1ab90ea90570d4441548e9865e0d7a41fc0d706ae150441f816e9193185c91f48ab856a0b72453c45b0a8d20fe4558127024a53122b3d0372641157e93887ce81af229440d88c910b620ec291801f003203442b3855f0022035c120823f032a43b441f823f017e229c686833b1095229e03f88a71cca0db43218b32914f06f40e28f6d0c86395a06bc019003e034405f8019114e035c41f48a7868e18a44158233036e0bcc35040d78ace157c1bd801906f243b447486a105b2052c16688a701ae31da474c567003243b42af8011063e0da40ca8e4f1cda06ec72f48c982ce216a455c019003e14fc1a98d3728d1229e87f853b29892296231881a91470b541b748658a0e219244fd3d706dd224e01391e2912319f4988485f864e18343774855864e49f2427c5d926451e4615d8663062a1f1493a880505ca1e42422c1d101924b1a419c51910631834969482b8c5208d2412c60d255520868269312903b146c86c48098cc21fba3fec247056252c23f7c31525451f8618c905f2305195628c849e8bdf0d0415444878bb2193a163c5ef10b615bc1638878870f18ec05c42c782ce0e1c2af8011058e096432f819705b2159c00c801f090e20fc41d85d901a21a7405f885520820abc32a44878d36208440e88310d3a4a5c41543878cbe059c1c385091116121c40d883b0e63151c19f8e490f99121e1bd83790fc10b1e243885f0bde15bc1bd83790bb210041fd82c700fe115c284885b05b21ff49748167070e151c3e690370e621fbc41d47fd863a213a3f7c2d925d2212c3cdc0bd06763432398c81d222220922f7c79b109e0c542f7883f05721b8c1ae885506661cc23f1c2b905b917be3c787af0bde15bc243837b06f2217c43c88710a1214842a387e188ae17641fd479b8bde15bc1bc887910e214243cd87890ff62fcc32e84bf262221aa3cdc83f062a1e6c3d0c2b30dc50e1e29285270a420e1a3cdc8551b161cc634e888a8bdf17bc34d874f0e62222a3a7c56f10f11cc629283150e62516c3714731856620fa38fc4690a8d1a1e40395128bdf1a8c42a456f8ade05b442d456f8cbe0dec1bc847307fa1a1c29b854d0a22051438285ef0bb215ba343c71f111515be2b7855f0d0e0de4a94886b2026123477e471f8666197c2f785d910fe20fc15f852f255e204c38c835d062a0c4c442929510891c36204845d23511c1628a86e18a6e1532361c23b210917be2f7865f890e217a2f7c37b06f211cc1fd45d38d1e1b422e6c5350979171e7e08f4703ca38022e0c343224d121e24383bf00320044046459f9f7e0f647d945838a2a15fe29a854c8a9f0f3c1f283db1ff9151629d8500894b0f0c1e68da8892319d41bc837f2959121e1bc837b00a5110e29383371e710f461e983c31b590e3616494da871308f4902438791221a6c44942c79066068c46442c38a7a535207cc05701f109ce2be85c681f300b498d40d7a486176a05ac47b180e4a1204ac3d12a31024e3419502810b127c94984a080ab1b0c923404f80760e3a014c5bb0fb5009e0148055004e013c24380b4809f009c02a80291e3a013c013805500523c7404285b51a59021602a802719ba01540138093245631fc042802923b2096462a88c71a56491407c87de812701540138c5500523c748ec808505ee024c18282810b82167c2dd8d190e1a327466e813b0806326a049c055004e00a48ec859b09d613e413a921b094202d2042c055004e00a478e91d9010a33dc13a8d2f0d82013a042c6c7009f16bc6944027805247642cd80d704ea009c02790cb0362342c1c2404f8052035c8ec82751a0e00a41f982c3004f009c01488c719d5009e027802701260e2401491d901ae09d4915865d00aa3c742cf910b03c2166c1bc8c550dba1b6c17b86d70db20c140429233268e) (ReplayFast.packedGroup 6 0x424c17985ea95d70bbc17d909315cf13a42f54ac78d06480a559c0a913bd246622d8918894b33a418643d18a9e0f442528da4918b08d49da8736917b004c00480b2914b22448658cba913f0424aa1488b849e0b24140488586622f749ea487f8a5211841d6845490f33a8c2568eca90e3076ca8e441f8bea20fa072c40908ba1cac3d6871501ca107c228807f070248a2435c58b2135219610c873b8e760d8242dc6ab0d4a0e12425c52727a920fe18a93c69077145429a854d289e19d4aa1926b250a0134608482f8a6e14543d3870087af42d4888403f87ae00fa40dc08b011200923efc5630ab215f23eec32729164efc849860107091e9e2da90930bbe0eea3d1c5df0b6e0e120acc3050dae0bdc013827d0d1d040e05f840908ba056207bc6b901ee1aca008c01102051e7600893888f2b0044a18477b802251ba3aac01129291d4600894968e9f00449c0473780224eda391c011222d1c8600888bc8e3b004499646f380224d92371c011256d197e0088cbe8ca7004482445c980224ad22d3c011254115f600892f2825f00440974573802242a22b7c01125f507be00881ee89230044986448980224be2220c011227110ae008910c878f004437943bb802243ea1c2c0110ae50096008802486e30c7444f4057a166158c208402d80ae03b439b802c858b01bc8ee4045808a455214fc043074500b6016919e84e741bc84541498cba53c209dc719055a1b8a02cc4f30db213e4559805881f31b6c27586d709f21a243458597093d021e96f805e807f47bc8959028805f524c3c4402b804e32dc01f80871a4a00ac69f802f0292322c1398d170b0e0f0c8f58795224203e4668913509521b3409d40f9807e00ac69f802f01f20aac0138cb7037a3344041942684e700ac69f803f034b1634244402f805634fc01f86cd005e00ac69f80871a4a06941e78c6f185106961e18d1682771b6c36c804f8b5e1aca017c02b1a7e00fc09d84a90d9a00bc8f08cd0805f00440158d3f005e352c2d6813b0952021c692803f004e32dc36e86db0dae1b6444e8aef22e215cc6a685750b1a345c027875122f24622017c02b1a7e021c30d8ceb005e190c699413b805634fc0438d25007e2bac09d8d4b0b4e09cc3d48757053e334403381a50db2187c578429f89e613e48c384bc84e744d41d78cd100ca461c653413b802200ac69f80871a4a00fc0138cb70dba1b6c36b85ad113a2bbc8b885731a9a15d42c68d17009e1e8c89a8cd10baa509a027c03b21221d1c0278667030d00ae01f8027196e00ac0df81cb19a203e68e98c288057021c69283cd007e1b6409d942719a203e435b8289053e00ac8ad40f9810e34941e685a3095203e489a413b879a168c0138cb70afa1afc36585c91a9a1f7c3ee87472242315c3298c8b027a329a07cc027196e1e9c3f28272810f00fc15586db0db216ec8dd8ca7010e34fc041942702761acc66884a900c603e48c98289007e009c65b8d170b0e0dc40a38c8a81f3021c69f85bb219e1b7436d806f184630a42c683db1a2d021e2dd808723b630a2043d1bb194e00fc0138cb7005a072c02b83e5010e1c7482380f90d7e509c5598cd10512519207cd1bb194e009c65b802d07ca072c02b80870e461f942be8d832156334201fc027196e341c01f8c29038e03e416283851a7e15f41dd8d25156646ec65383e500ae069caa48cd08777009c6588cb6870b004407c8d07004e32dc36e86db05ee0c142d7813b0baa1b2401985731a9a09fc12e88c4858b1afc09d838481f311041c2803f1852110469f842b02ee0f1c69292bb004e32dc683802d038e0a2402a8d4d0b2e345c1ee83bb09521b5c36c812d194e03e4351872117a62f443bd90bb058a135c28494f0888310ac0bb83c71a4a4aec6838027196e00fc61481c7005a162c2c68d4d1a2e485c3a5879d226d0f1e008842b02ee1b7436d84411a7e16cc1e3857288830eac2158027196e00fc61486db09e61b6427c8cb10d7e41c2215c2891a0e009c65b803f1852071c17f830519a20aa48dd8d25231210ac3aa43c79a0e009c65b803f1852071c17b83050b1616344be8d4d078e0974565442b8e462f0a01fc03f19d504ee36d86d927d901ae5638ac9056a2b4a01fc42b19a204ec68384f305fe0c1401f806900d631ac65382a902ca0a3c7b5403f8276341c0138cb705ee0c1401f808c885704ec6838027196e0bdc18291ff007f00fc645827d04b626ca09dc13b1a0e009c65b830909fa0bdc275830502924fdc0dd8c8b04fa334412d941f00da18fc62491cf1a8e082c2208b191a2d0f562ac86b28277341c01384910ade4fdc69f80111a661b7436d813b19a205dca0f85430b7a15cc624842b1a96164c2d083d51a2d04ee0138cb70afa169436385c90fbe1f743a39047223a3c0c645813b194d15be00884911a0e009c65b86dd0db60bdc27586d7060a13e42b78cd1037622742d785730b1625f42c68d4d093a506a2b7d41f0c7e10aa248cd3309220f4c68b44919a66124402183c922823492248c3df1a7d05260138cb70292341c0e381bb1852552c66841498022009c65b86dd0db633ac0a48c29039606f469f8cd121d205dc2d9863f18d615cc2c686431a2e351c27e84eb1a6610e406f83d7082a25e2215cd471a66009c65b830909fa0bdc275843f1892082c20c81e51649)))) (q (q (ReplayFast.packedGroup 6 0x19042a6486da87a0a3206cc7ed01b10b560bc81750642080c16a486782a21b5c5d54851817a239a426c509107d208e159835c842f0d2c10b480985760ad4460429584161904101427f8c5e19120adc53725d903f640b880910ea03f406c82d71102056c428829510ce1434196831502f605d49e2835f0cba1e2413f87fb0646210445a87d30a6a2f0a404c88102b6214407e829510ce1434196831506be17be3c787af06c10a56196831502ea32ec06c884d10ea0ab4123835b0f0e201c3b89513052a221c087869b10da044c41b8b93086512960a5940e883f0ab4133c31526ba1b9207ec15b10a221ec15a8881065a15a42b886b501fa533c43340fd883e220443d815b10a20c540ba826702ae03f43bc88750f1214243fd88bf0f8a19745b1884c84cf208c0ad885110f60ad444083150ac215c441b84a50d1221342f7824717a621d4aa180f504ce1db43c48778894b20dc411841f10f6056c428888102ea0424141865d094a21d423d853b056a220419683150ad2005c40484db0a1e4f74430810f1731208e0ad85690ae21ae220fc15b0ad215c435c8141083d202615a8881065a0c543bc88230f12550c3fd93ae883f22040ad880910ea142446c850910f621440bd8175094a1974330886702120a14191884108f6214419690f5083e2182252c315094a22fa404c8810ad2158400b85710a6a2024286850f17ce219c4308689021211ec5cccb99250920260ad885110f60ad4440832d11b2202432e87ee9013227c404886691b3056c428887b11020c5442687c5094b201438c877882b722042b0857111b221ec0ad886d025a2f4441b8331094a1a2442682bb0bde2f4c43a8bdd0fde2f9e2868867028e550a5eec88117a220dc0ad886d025a05dc0bd86af22a2221c42383ff102d12960bb817b02ea0b24a0282ef09492f4e2848821862a0aec41087c497a3056c436888111b205dc0bd8ced02d21abc15582c910ea221c4268509066617bc3f7415b91b221ec0ad883702d2131c43a415b9102236443d815b059221342f784c710ea0aac18a95352626221c3c485370ff61b942878bc39caa21820adc52d0952220446c831502b62c0a46cc88102ee0b44351886d02f633b441b852d062a23640adc10f06622f740ad48d982ee05ec154834d25ca221a45ac86d1102210445a8851065a20f4159835b0f0e1e2440387fb24321f4c4438861119f14dc72a48bf8a122fca1a2c151068922de28d945e90531fec96d482390ce533c44043698a124f121a2c6d906a641aa16ac369068a208c177817b02ea0b5413f81770d920a3441e482386d20d041a385690ae21ad2392c17702ea3d2c3928fb0868b0da41a2883706d20d0c1a083471046233c45b88d9117e22cc0bb8175033a05fc79b482397860da41a0884d10a21b540a783690656091c5e8873d271e20a44114bd186d20caca49884097870da41a188468033186c00c4829848e053c36a94930e7a4e3c40b481f88de4dca1b4cceb06d1129613e810927250da60bc817b06d20c84252436990820da440f8e0b02ea209e0f28f4a903f003c00e80b08d1f05dc0ba8df11aaa06f46f3436999d241ac34783688bdf2204331887a86d30c7440f8369104e2f0c0ba8823027e05fc2f78829179b0abc7ab4bc3863a207c1b4882702ea05dc411817f1af63d140e08f3691733d146c781bd1ef51a3e674868f20d51da60bb81751eda37dc7088de10ed2375a347c569001e005c7e794e70d1e18f4216846f2166023404ac17702ea3d2404a889c8d1f3f3c007801d016205dc0ba868f06d222e46f38df11bfa2f060dd883c917305dc0ba883d126203846c78d7b03763612347c36929ce003c00b808d003a02c418e85610ae205140b3943b0d1e54dc007801d0162005c0ba80d126062f0445c8bc31eda52e47d44bc3a3da0374a5c8dfc9783530443d476984b61da25d5c34517552c960bb817516492eae190906a8ebf2004402875f0e3207b4173835a911f1444365903c81b3205c0b680d910ae223c07e48cd855a0b72447c33121fa527207ec169106d036606c8827119a05b40b488c301fa223a2f7c17702f617ba5ccd3fd21652e4e00b801d1a6e034a592cb33112d2c1e94a870d15e32104054886088db11b42a640d982d220dc06c881691a3003c00e80b10c2e50a206cc84d02d20364468800f002e0074068929501621c344308af1108202a46e348d1902e0b44212833106222144822924c8e1b145472a84710c164a9a212c16d10ad036641b884d01b21a740b68b2481b3109442685150dae1c34193909320d617b406c883c8e1b05b43868b24906b0abc15c88d08e1b003c00e80b10e1a0aac28a8177002e05ec154813f106a1b24376863d0c7e0344739483585562c1a386c16d055605dc0bd882d106a0ab4198853310520aa40878b9902b51096426816d084a1c1442b82ef109a0ab458588510692221c40b88470e1a2182212c2ef185615c40108b93090a145484982fd0dae15b400e85490a0210942084b99a06e1e1ca4e8856972705b43518b2590ae0ab44284b198cea40f2586cd0720d52c1e0bb8175166620f2412c23d10492c0e2b481770ae205ec154834d0d651efe12d87bf223922e644780bd11712bc605f883691cf239c16e4aef85de0aa2349c6990d2615bca274aeb8bf22bac38084e509e2) (ReplayFast.packedGroup 6 0x3d344214b99a9ea4dba299c819017e14cc99c87410e2a0dcc1ba845d08a12e5618a93129727220c3ed83150a624d5c40c446d8a2611b25c1c40d0ae51f6e0b68858869b0d343ed44538a7a4a12162c5bb05890b7e060832f08c6148c229910706c20b7c96187cc964b2fe48fc4b1d8e6e059258cc45b13092c367f98db903823e8a583cbc717bd2c0e43384dd16392ba60e9823d28590de628783788bff17fc1c248e78bb211bc20248dbaa22501245dcb8317122fa43338bf0885b10b4a6f48b58a1249cc95f487586660c54284835d0d8a498ca894867867a118c30f87f690b7183c3614857865e441a423c50706f11c5e05481d10e2e202241ec3132a1d20be6cd81c11f0920b60ec809e9037012c894469385f241b2007c00f0d251c960078724902f003c40d47a3801e1e8a3efc00f10b51e9e00787a68fbb003c3ee47db801e20ba3cac00f0fbd00a600780288023003c0084657801e195a3bdc00f0f291d56007877a8ea3003c3aa474f801e1d423a4c00f0e9d1cde00787368e43003c390471d801e1c72379c00f0de51b8e00786e28c5b003c316465f801e197a329c00f0ca5172600785c88b4f003c2d3457d801e15f2097c00f025d15ce00785728adf003c2b741ef801e07ba248c00f0921122600784888ae3003c3ed442b801e10aa1e3c00f078d0eee00783ba870b003c1c24025801e00922b6c81f09ee4ff204ac61f1089003e41e800f012915a624780370e911586188950e89ab14d485143e3866220fa1eec3250d190dae1f18ae9204e0f746da42ed89aa3e3c7ab81bd1b4505de0dd8fa281fb3fcc7c781bf1ead005e17693831e8607147ba400f801e03f400b41758a6a395200bc017047e215a0b5c0bf0a62239a00ec5111169005e40b80170ae215842b68569172a00741b3836b02ea31a4635906a803b003c07e8856802f2c0c00b885702d621d200bc847160620b40a88177002e0db41b3836b11b641ac6688bc110cd005e5818017003a034c45d8463018202e431d8e94905b059c4164b03801e03f2579c52711092bc633193c4937b14241b048db86ce0dac58648bb91b615b42b48017003a22ec31780d301823a6a007c00f102d238e885804b0945236628d86f48bbf19342ef864e912701b4020859911251c0e076805d0e05235e12a92d68e9303b43a448d38a9a051c8b748d18baa50da465c50f0812138a213c099084e43da019c0330da1230e11e90689183162c2c486ec916b11cc2a648b3840e476421e48618cfa359445248418622218241bc3111081069e03181a6868b0d1441b48b1866a4f0240fc517103d056636d8158915b054482748a9804e3202450c02723d115fe288857e913b146458c489b863e501a44bc51124d5024e1928092912b162c6bb472385f61c8a446c58f2881221e17b8af29103180c9af487b87de475a433c027196d18b636b862c85171e3c145477b8dae1dea430c2ad29192106196905c834f070c0d3483782a2504241ac5891999209615a933e90130c6c970471d85961c72138c02704e11e0e16b94aa8ed30c9ca3e472386121c8a392c53b0ed11a3e28389bb0e4a129400793670d1e07bca7e468f8d1e26fa3b4c3210f4e43fa392c50513791a3e28289bd0d1e131c4e1468f82ae12942a094a102dd129628489c488a70cbc26d84dd08a6497c3db82df269d111e12a811f22a1109636b948687a30d4418642d5848e45120bcc327104905d606080bf1119003e007832702f205d430688d10415008605e94cc801f003c00e80b1004102560bb8175281e052c39240218042025443a40d9828e127a04ac84105aa0c4c04a852301b2221c0bdc3332a79036669b817a812b036404a801702ea007406983d10c16211c060824317f90f4600b801d01a6211c0608dcc85ab036442b417b87a2036636b832105aa0d9c83594571079025636b80d902f60254190886706ce41ac27692d30c8208fca418bf487a300840b7409587a205ec06c8021048605bc69b8af110c2090c1a7817702f2141c2348095084a18ec11c80bb01ce1cac3e88360884b05dc0ba8d5b282a3db204ac89b012a0ccc45943d1804221d20bdc0d915e220f40a5814507a204fc36b817b06420d9ca2b906a82f705dc007817b02ea090c8a884251be637a40df8e130c86450431c87691c1e111c70b4425906a230c15988c081b303640a2814b07a21094578817702ea379c6f881bb1bf910960ba88951142225c0548de71ba2096c6fe43d182f605d48d940d995e21a3c41e4095915a226c44a88a111660c4c283951a8043109404a88d100422c1c70d402181b24a5404a83d106ae090c0ad82dd0f0e05dc0bc816900420b6c44383490f0620da1e8c17702ea0f44252883c812b0aac04a83d18e4a20f204ac0d9012a00844044095855623440bb817b07a20bbc04a82a887a3008406c85150dae424c31f864110f615fc8358b03069a04fc1e84021864a008204ac0d90ad215840078571027e04b438686b30a6e1c0438283bd08e618dc31d83a50129202640488d7055a232a242c48524b10f460bb817516662c9445888b32a6a22a2010c5152126190431f8b0b0ad2003c00b8021003a1f2ca75888105560b240a58705266242cc1e888e3267e234a440c56902ee003c00b802102f605d400e827d028a4cc459990b307a2227243dc4f519d2)) (q (ReplayFast.packedGroup 6 0x56c61581a894f3169c32541a993ae06a4a248c2e8e1b145430586ed08e24a5494c93670cd21c34aa38049074e443c2ec86450b4e090a457ca471562240c5098021252a30c454f8703115e29e45898b99154d2c4e94a8c310ec2269254fcbaf153e1d845dc4ab19206284c0109295186202dc0ad8a47187603546e28705252a145471e864122c6424a53ccb290ec229e2457cbdb15622cc4054845d115d291e0b4802180422942476c3270c1a2ba442f46718ce24e3a450c8a10465207e9df865e804305bc62a80211446240c5898c491426182c5af8a53099a291c2688a310adb23b440f856d2a462e0a5afc60b0a364a64a2786ed0cd2169c43883850b9e191422b8c5316bd2c4e62a80211446284c4818a57161622dc69b80b9061e194430d86250c420e1494c938d024a10cc05d8b13187a0d7c3c3876322b227b2589c2df1625315650986170041313e8328179064e182c4618047118a4822624cc1d13d92d7e41e89d68043288c010890308c6312ca83402194462d7c01093a514ad00864818c31016e008452b80b91892118c31d8e2e96bf284c193860d16be05e411e81d31186011c89f882b14ad2d7e4818a1318aa240c509802114a6118c6258c59189e2d7c3b4851918ad3166509942118af13345234c5588c6312c3068327166a4efc42f8c4f15d200843908b5e8043118c0104c538a0a291a627c3111401008662589ed004226923eec31320a11a6634c87dc800f423c0034c4b8a0e28f2622c6130c020e12601cd37180504ee188813a982b16f435e4a13800a295238fc84b206e1f3429385070e3d0016002816d1425302e45e913a94270014481816914460c5482889a4800b00141ab8c0a800b29440b78a231206001418a850914ae118ca8741a994020aec5294005988a055c511820f182a0cb405c885d14260494219822d044e3e147e28f1700c616ac0d48004982b30544814c4594a2302c4818c3d182901c60389156987b0cbc4f64c15862a30841af4c0b987a288c528890308c6240c605823f02ce311460a831d05a61a844d2873114ad302e0b38c450a12240c2a387cd206e302c4d28a57067e30ba624c903016e30c47054c458a3e4bb4a934c4385b24ba260ac509134a428460a45578e1e155a2afc55f06c1310628485470f721f4a61eca2302ce294448189ed0a12269439dc73b109530ee05f9332986f0734a0e4c359d0a39ac0e18e98986707c40fb830c986328f405489d68e37149c38d884a8ec3117405f876098370cc418a835f18361e1a617d36f13491c0e1998331156105760ae8702800f0574003455782ba155a387c15d0e1d1c1e0ae8706985b11cc3704c2b86620cbc5404c138482304a441c31f110520260e88808918b0d3c0a8860f0646074c11e92bd071248bc44380af0b4e4f3446247618ec24ce2614c3fb0b764de25afd50f16be148c42b4c25865e07449628d449847141c41e4c218a1217ba60fc24725051ed6a4887b50df503de91780f6982b30545294c1d88c62c0a299c5330dc91cc62848730983740dc10c4af3862a2bca60ac7c51401304e307910e982345dc6cd4097812e0c32607c17f1799302e1a38629047e1a74a3b869905e64e62604c333062640cc37d4bf78a122fda603c45b0c3e542a1a8c1d306a218a411e9077276619642de85c91185300e3148c7106a208f483b939b0db20c7c873923c97ff1e1c3fc835d0d8a22fa5fbc7d30f72229a1e3c65d078d2fd62ec864f238e19342da85c895d7064492d88e291cf0c5493083630ef1222611d82d32699220e12082ce90bb16ec42e487d8a760bbc17a8701260e1f7a43bc53b08f6146436b86ed212619fc17782f50fbe4c14380486f864e185c1d094df0b2e1bba434c5d70c9d218e28c842b0dd9217685183bd00ea10ca42cc69519be1a7c2b7485399be18142fc865e8b370b5c4488cbb0cfa166c6b2865f114a1884440910a909318142fc88398d3e1a541c2477f8bc2424a170c62115d505760ae82e110ed04be29e812f02c90dde0eb81d524b10b8617085070a0a1424431886911064d9c43e82e10a0a21a4268885d0a12220c2838863098e07bc43742e38cfa4c62170c2e305c10dd63a8910e86e70e4447342e18a460ddc1ba85470f9a1f5c3d8871906e6186c3bf887d098e21bc41c88890d5e14ec42990ff10b20b843bc477f8efe21bc41c869b111120e629185470f9a1ec45fb80bb100e0ddc1ba86d50df61e04424814f27e220e23bfc5230a8e1f343d883730c36201c25f88690efe0ba40a7883901721bf4444477f8f9e1f341bb83750efe2fd43698889001e220a227c43308a601d404e873701a50dce1b983750a46113a5fec6d708f619d4a2a910097f70d4c88a4bf786e60dd440cc52308a10b8e231881885c30b8c170878097eb0ddc1ba86d50a561e025f8d2cf08964ce25f4c40b07092f9ea9183b697bf15cc012839f093d2f7633485a697a701243f34bd1876a0edc2ac800907492f1e1d28896978714442a684ef0cea513caab925509412f0638c811a975716ec1434b9387460e84004920690870e64980415d82d2057441c47db856a533a299c65d0dce0f1e2f6931c82bb2e4c0ae8533078e21620aecb930a661c1422b815d017e20620aec33106e60dd429890b702b914ce444853310c62e4c40c8617067e4dbc81b87870fb6) (q (ReplayFast.packedGroup 6 0x118c2a0816f0a7a05443bd802310ea109423d845509ba1b5c19385190a020b0c2dd862d8efe18b226ec47b0a460b0c1d585bb17fa2fe405d8c4909ba14242288a5f14c62f043db4c4986c21f343e788070ff6544c53187c514c12ff6a2c935329c60d843e687d7100e1c64a8988cd14351156212847b10ea148c29e81510db22fec35780bb08aa1464280840705860eac30b84510f6e1c5438c87d1119a0d84346c507141d115621286af08f621d4291868d17f602ec05c845505851a363db87150e321f4446689bd14311096212877b10ea2ff430b94ef06c21f34403951314c2133452744258ef614f443a8bfd02a2008c5fd83531a6e51fca26868d0d5e430ca5984bd084a0ecc2204bfda9c20d843e787fb18d6460c598c4cd14bd21d63bd8a0510ea281c5fe8a0916062cc44f04bfd8a7a1dec5028875140e2ff44ff851902a21b5c23d8501080e2fec35780bb13ee0ad416e878705861ec440cc3ab10312ff63bd8b43899a281243ac315137a1f5c38c877910ea27dc3578a088ef7118c2a0877b02dd180619386008ef72d0c28185070a0a1dec1938bfd1606319c47689ea97fb1a6c29e8151149e2ff4522477b8a0614f40a894e129c611ec3bd4b4396860d843eb8719119a312434d86a314362c0c47689e298931a6c624856114c531261b087d70e32233435191f514352d0e2a0816f0a7a05445a185030a12141c2828a0713fa27fc1938bfc96870d843e688070a461a6c9578a0888ab186c1d584548047008c47d802316ee2d0a5e2c45f122d2dde22f88fc92b7117c4ad4b4380462d0c48384d111f92d0e011903111ee148c2a387d70e32233459cc6a311f12c1e4fc8a29144e21be96d87b98f7226f2011c54102de118c011847b0a7a05440158b3b10de049c5d5845317f62fe488a85bb24ba0d3ca2c8b39160d21be0118b3b08f614f40a8869b0d462eac88a834f10de2c1a59dc51910a92ce628b954f0a022a8621a842301b521be28b877b96be014e34f877a8047118c011886f1541008e011805316630c9c1a78c4f02f2230c634911480a715040118053154f185c23a405390de008c02983270c1a2a9c5fc8bab289a139c27b86f50fce53b45e24aa7978a512c832405397f61a345d5402390de2a844378541166211d40118b3916ee11d4011860f17f62eaca3f944d096202e431d8aa7015a10bc012937d00a52cc659d8b43069e08f488a8bab019a032c5988483012200925a1c86f18da2de259dd4e116762d0ca838a38968708f40e986af0a152cee4378b39a9c22ddc3578b3a90df118c2a0886f08ea185ca70854110de11d434d8023168628ac29285470f9a201c3518b390df92d0e63c8023824e183c29e834f047a44545d58023154e02bc58e4b13a166530c0a64aa7a7ea081a437c69b0a7a2a9c476886f0c2e215442f94ef09ce049c25e86c924ba0dac5a14aa798ee1a6c29e812718922a9c88a8bab090631e411e8b1d16620242553c69b1892132ca70834f149e2a9c5894c798d3631242658a4f23ea2c4a346c32709ce1204378868d21252eae093853d175612f2624d4e1189131de50e84cb144131d6292940b06c102462d48043012131ce34f90b297973f2473c80df1b3525be4ba84d112dd2de650284d113f52ddea708bcb18da2ddc2668b7898db0c44a7094ff065e0d7c3c487fb18d6132c8c18a3698d729343e28a4a98d3011c89f4bc5a9de2f145e58c49947215844fd4beda25a31225e5c46b17d92cee5b2905316760d743c487fb146e2fcc93f8bcb23062de2633c60d289d2d66234871a960f538c5838b59145614946334b07a9c631a429292af1022204c3d78719160e151a634c9f51412271c50d8841833a2102633c547167233fa583c54108d22c1c8708b48916702bc4594c49989226225f6caa109a2132c5c2856117d92ede8cd814c968728e42928b432a29184e30980ad0049215e188885687a31b640e983d0976b0cc4a304ba9923a533c48f4aab8a4e2ea22f2c5e5290122d645a8aaa96e702fc5434b6f96de2dcc5df866717692dbe5db8b750cc22dba632c5fd0c121f7a631c6210bd5316e62e84cd18b53176682894c92d725ac26689689303260c266898098b734144a84c59922e132c48d4c55980e254a629c991099a26324bbc97713262644662898c9893263c333895e987b17ac1c24c379236245448e8cc5123d30be48d84cd123930ae30a86030709184e309802497b744a45dcd1d908012ebe49b8923125224ac252861f08be542a5d3cc3716192e669ba8fc8970719dc8324b39867a2ce258ec34f16392bee8ec92090939180630091008a9f153c57d4ab5956a2d9423580db9b6a3a5406d8e2e96bf4c1c440477b88f61dec41c839d2a9d184e22091f28c03184c300883896b311ac5d34b31a156475483b4b2997b213345f1412182560482589cc1d16b11a36309868c918718344614ab1882215ac2b186b4954f0c54a874a9f85f24b5a52bc19d285d291e23d851719e122d63338661152104860908024915f254445a8948803f284c01083210c1a217c00f88c325d21ddc0bc470d84821c0e1a094b4803f06a400f87031205007e50980211062139442f8241003e43fc31282cd22d11c0e52b89a504d227b20d4c1670043008450988af148e1c3494a8b0b064a240c5118a9f0e0606a254fc325252a) (ReplayFast.packedGroup 6 0x4be20387f71589006e00d800d28fe04ba146c6d11f060a340459208930b53e47d44981915a1b424bfc2d9002125e636d8c2b110d259e1208010915b0fec0bb840291432284245848d028a3bca450d007028a123c77141778086549207ec0fd02ee070c0e48f4291232c345d38da3038a3e3a440cf6d110207240dd8f9c91033f9c0df8f8882ef05dc7ba46c38476074c18f92870d85196e06a85d382ce00422cacb3d160a2d6a22ac71b1361101e38d8a7500330cf400c87f68463471c2e9420384121654101418989f2196c18640db85c21f7a038c3191451008e83c948e8023008c00888fa804701c4011854108aa15040b7802306460544118818901b601c20c4c023080e01c600884dd004615040388695257a169c0b79335118a1d3c0c44071802201c447d486781922aaa038c0230d2a219c34f807090cf004434d886690eb14f40938b1c90cf28aca70886713c903961b080e50fa1206628c8ac68eb302fc0608a7e8d030fec0218402871314ec9764189847a074c1918389040a450c32388bd0312228230ac60f1102191c2e783848c07193432585cf0b9110e622d8978883f23d488888ee84f704249ff4217932213444bf420b88ca0674a65418b985e316c6294071988a337a008c54102de062c01181d30646049c8fd853d163a062400880af04161854301845500e220e4212418b83161504011801108aa20620c5c0110316008c03890310d460b5c5c18b41042e359432e93c51211085e011854102de1a8c16b8071002211540c592dd024e2e0c307853d20622ebc340867b1072102c440861b04f6497425e84e7042e00243f3843908ae542c20f8992842f085ca26808c84f7053413d82ec8d031b4401980830566259210bd1fb0646445430982fb20b1062e2a08023002211540b7807103162fea0fdcb3311e1062e10b8c6503f6062c3ef421783ae35a20c5c46f0646062c1c985d722924df420241fb8d3625ea008c54102de049c01191fb0a7a1d6423d8109097a16ec0fd834f163a44540058009050e205c008814d09462a6c13588ac83f715040b781270a7a1d6423d84bd0046101c08483230d02317c43a81fb0592085a43ac1270a7a11ec25e85bb175649745fc9115029a516417c930f05091a062a0816f0d02008a3acc759103301c4212446592ca11944b3479188b6261a3bfc5bb0b5e100a3b4c45b13011d662a0816f024e008c8fd853d05ae1d640e9823d069e2c7488a8105275205823acc023166a1a6c03890310eb2115c20f87688eb3008c351869b16822cd416b807120621d646b2865d06d21da64c28c5513251d662a0802302de1a8c16b92dd024e01c45bb939f11f1107e8fa890a80e3008c2a08071083e115628b847b08aa05ba20fc54102de008c1918151083e08c60e992bd047a0d3c91785a7046a08c48a185bd0b91107e038841f01b7008c23d8109024e114c62f868101b607ec12782c919d907ee2dd83230d6a51642b58253050a128c3178189241e0f9c32681fb0c89036e2dd854108ea11fc5d590b324ba22f406d4681824e114c2dd91fb06462fec63286a5289a01d48a48441089e062c631838488ab054429e8b5f08f6042409390a521ea00a4229441f8a8205bc0388023080f042444882d7024e114c162814c80e315040b7841f00460c8c462840708aa1a0436b87590a0a0d843e687d7100e1c640384759949e30744f54681a9c20d843e787d70ff61c643bf4455961653841b087cf0fae1fec38c876905ba1abc3ac4407918a2e0c34d94e1080d107e2a0816f29de0d843e787fb0f9a201c011832302a2107c0e9834f257a08f491785a7046208d48a185ed0c1a31942e4949b14c606b4a84441fa9de0d8420f87d70e321f3c3fd87cd100e008c3b486810efe1b5c038c2dd06460aac038951308a91dfe3b48a5f099a2932340c68114be1dee16389c48ed343845f989f10cc227aa3acca5f056a2862038ce77069601c45fc441f8a8205bc01194ef06c21f4439584630d362cd43ac94ef080f0d843eb8719080e307420f4759869e47ec16b8127222a1cdc05d81050eb20532340c0b90d02180631087de88ab298415a8a1a883f101c6c589f2880f27d48708a62843319849e241ef83de132c2688a4a83df28bc2668a34826b297c2688a36804704d401188fa81eb148c204845b08a1008e10c8023080e04d420f890701ea24240f787d70e32233408d8e7f11f107be2919031114e07bc47f40f58a4640c43e28791100603d43d793ff08a9107e10c85230046101c09a90310c021a8c48488f9083e233432e878f26a61ebc22ac8a711fd101e09a8407084b241c2668900880f086409a90310d36242c20388ed0c2e23d460388fe880f40c448089090cce107c59c421991ee04d62128455026a118c4ce80bf04322c1c3bd85070c2e287a10cc4070f9a40dc10c869b1455101e1b089bd0a0e28a4a368a1e826b148c231853d02a2115423d84250efe2c1c36b85190a02101c3b48a2b0c2e287c28388a70f9a201c3d892bf026a282a3b4c42508aa1dfc58385190ed11dfe29186010d4628a450589bd0f9a201c34d926114551dee4328aab14560cdc3578a0a88ab115421284dd944213345134455884a11542318a210a0a0d843e787fb230628a434d8a2b160623b44f24455884a27e209acbf9026a02ec40c8452884b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c16c80f30b5a12da079c3430476074c218915d001222f436140b388b623fa00cc12100220c7c12080b302ce006406a80f305a60424350870306e2242c30992dd0ba604fc09e827b031604bc48c418ba062196a09ec24107364da486580b4825f341447a40f380220c7c120870302ce035400c8121016640c4419820b01e6242c0c58457042e183c9a98391116607fc09e920924d103ce008831f04821c0c090816701aa02cc23d853b21fe1a8409784070c02051c0a084270c12175c1cb80f309461ddc0c6420b8032048400880b32062059c23d8241063e082c29d90ff0d42189430081410c124a14859829b08ae193c544858b0b1a553c45e421792322c6410b8d05115d085e68289468317148c2a387cd0f9e40dc3fd818b059d082e10b94d30c3e341419e8bc51069006600880b302ce11ec090869b0b82035418f824128ee0be43c1832b05f6220c16c90310c261a3c2e9882f027e051400c860f285a43d200cc54108ea00644a4894b08be4e7a00cc0190416256a41ac7f712420a34555420b80321194a65820b285d1a3e4aa896312da295c49b428d92aa0324490418b831634144a8895325b6251a0c5c91d12224b6c48f40b38022048405981670316004414682d3063e09041b7832b024240c4059890b0d1e20be1208bf508ae5542347c0110242059c62c8c5d0996412c91b465b803223d22ccc31f048251dc17d9474851b0484059801102ce062c059801104820484485816711de0c7c38192dd05b2184c62e84cb11fa176414642cf859e2552059c0110482048429d90ff0c0204bc54d80b310be16642c5818c883f03244a8418d802e23c2059c01104820c7c3508a9b02ce03540a0814705a604bc29d90ff0c021a6c36c860900220904090831f0a8223c44bd85d7084e193c00b841f08de063425880b301e5184e49189371a0a24322e9c82f1f61170635192dc8b73072c7a5445580860ea220fcbb9002d0b3e88889208537148c81885470f9a40dc20f412180220b3c090829b10b612dc0b3913b00ea115214dc011024208ec1678ce90ba610c41c4889b068608ec0e9831f22061704313829b0e0601648d38ab68b5b115403a932922761b0a22ac89b02820c7c11d870311120d0c0e9805921ca115225bc89b068608ec0e9831f220617042dc829b12f22224381915d094e005422ad4b328120c32218d32918162224361442f8c420e121cdc12f0c1e0c7c381839b161a192a097c31f02961a82090c01102ce035409781210022259c218831f011602240a5813f028a184c54f836e824310c44b3812f059e0044090839b8c1e25fc18f87030c2e052c09f814506de1a8493482f905f62c341048647085e223405a94c68243004409789670862183c18f870326ee0b3c583864f0c9602bc05691750b5a118c09085db2356162c41a814b028a12dc1cd44318ba60354097860f12ce0b3c00888eb179610c4217846f03de11ec06c849f2a9e48ac934444183664a442d9864687373bd47f6939f2056080e12f848f16cd04be2318011063e259c38182cf025e4b340b3820325ba03541cd885f1cea1744a2c439ba9c639e453a85250032151c3e68807017e2612101c54108fe11d47e441f5818202fc54241898a464a02097c65b059e004418f89670e062c340978011063e259c0b3834706de052c0a3814105a62a6c31b86211ce61f7c45e94430b1a175c3a680b508fe53bc4988202825f004418f89670e060b3c097814b06de0d1c586412f80220c7c4b387032522059c30d818906de3e0c350832b0d1e2f2c22b812e831300444b3831f0e060b3c586801105a615044b3831f0e064a44674853b068e1894310814702821a943ef85c90c9e11d40fa84bd00fa10042418189073611020fac54100220c7c4b38703068e1a9431285c90c9e11d422b86210fbe1b64948816719d212c41d980f32462518c8ce94b30a060c340fa886d040711544ca40f38406081c0c680f2910f221c18f936b06dd2c3683985b522f92c1e5cc8e78960b12ec0a64b03a1261bbc28c92f6958f0974ab14ac58a0e2192556c665155904f623d93ff020e040409e8c050c252a6e35792dc8a8b1b642a2465588f61952544c589287d07fe27281fe81e70c0407984408d1f141c3478a6e94ff12042144a7d8aba41d24c2ca7d24ca2a224bfcca926d2081a46bc4810d691d4e60e8a088c2b075404f45fd8a1204d22cac6a90709109e1d9807c826304c446b40b38a3a02cc89e91c0880f14ec03bd0c9213a01da167c011063e1d4c008831f12ce0b3c4bf836f05f62cd4a3a42cf92ce004418f854112fe0dbc17c82fb080e175421382cf0f0620e42fe926928860822213c5d50bb218dc23a86950c290b3ea70801112ce0c7c4bf816701aa0b3c20392dd06de0cac17d82f90d361d3c36492690c960824a21861b050205142318985025d101e008831f12ce25fc1b7832b05f6059c167869b0e9e1a7c10480d5080e304c45e90af29c61d3c323861b0c9e115c09787f714ea30d2203c0110a82259c18f897f02ce1b443a792690b320354327864706de0bec10484270c36115c19582ff05fa0b3c34d8475036210c48ce859508f6127c0a2840694eb02fc0608a88880f153ca8287f7080e2aac55245958e9e191c30d864f08ae538496e812f186a1fdc20380c109961652203c0c11699) (ReplayFast.packedGroup 6 0xc940a8854106a62c2c17081a10172189442e848901ee1bbc9b88a710c6218cc9f58fc90b52100c21c487790ee0d5c26384cd0042206449f8c09131921de4a08c091321219e00883570f7f1d4c01044498892007c0dc800f1166131c60e8a60889306e4007887708921efc583886688930cbc1ab94f308c624b4224910710322a7a496c507148121de83e81b890cf133460e8a4e8f7f0d5c40c85fd898e0082229c4c514691126a7983690bde23a21b4c50514950d7e4c78941059e260a0dcc00f089206e43a9801e8373242418a903106ae0cbc1af83690f0e1e2432e87b10ff6241c43b8219098e008409385fd08661abc0dc80bb12020424093847b08a643d425183ab2326442c07a824310da24b23a9c4c7120d17f64bb87bf021211ec87a898688930cbc0078449003e2acc2638a5e88930cbc007835729ba0d7c3c787af137a297c1b084c729c65384010827b0bf90dc64de8a62801f003c1b88449166a23da007c3710892003c59a89e0801f007c59a8c1d001d0dc6224835706e21d4c4a388590f96008425f894c8ea70dc422488f706ae23cc465885310b20c4c3e58021065e250a1b8c4490ea6278416b86771392214c40e8d6513ea0dc45a4883c8ea711244338752801f003c504475386ae1d4c0108957001f003c25f89fe92af272c504829b0f0e201c90c84bf13ee226c4ff47538d361d4a433c85306ae216401088670a064362433c5210cee0b5c19788cb103a359423f8547220e1f34189880713be48644e644498892278447a82d7148e21364f989f51013118c8fa4449865e202400f80110a42219c42689610a120c5455b89630d3a255c0dc885d124a441c0ce828b08923e6a426cb07065e2a3c2849109278a213422b846b08d219742f684bf25ca2e1c5c0931d16f52bbe16b867d0f06540c36882532865219e433880915b624244858ab7a5ca007a433c809003e2b6c197886725ca2ada433cc1d14c5202640488f71012219a4a1c35f0f0e12fc403898d243225a2433c2d7148e0cbc4a1835f10ce242a404c80906ae2c5c4748787100e0cbc5778b078172186c16f4aef86ae281c504884d23ea149437f85ed08ae11ac30d89fb0bb2090c324480990122b6e16b8a4791aa1c82404cc1d148e2022568c469097e2f62404d4dd11d21e243ad8a6313be20245224a47983a0cbc5238a13156f298c559c4632211291ea6e88e90f1e1ebc52394e106c12a7e2908020951f30745c84a898d5a1a9c248813682bf0cec0af41e3848e0c5c3c481e30eda51ca3bec51717bd078e36987870f121df43fd81e2950b4b249288646838b07147264291848e06749908113052129ee168814c826f10f4871839d17d100360068009026d29d6194830c94e318d405c4a5794ae29c40e381c91b6d29c66d081cb1fdd295e7a98f6f039a36024c9cdb3079a36b24c2c04d074925fe9d895248fb329ec3ec8a8e92f72cbc2608b2c92f344147b64971828e51ec06c461d8b22187430c496d8b6a0e124b3c6b728b216ec2294919a532197e170865e91630bc4577425584aa0404946486385c202e42da88628fb305fc538439f887a10fc1cf840d00491c3e1ab87d90e1e2e22443c52d14a1219e3c388070df5208e17092ed09ca0eea40fc0250ae61bd23a5c17f15b5155e3a580da8737246488841a18d560e6a0cfc19f0342155a3eccbbb05762c2234cc0ff020a0092315c69909ca4bac315881e8e9711ec433470f857e2b421c1c3831c4d1c2e15f87d88c130afc1ad45858a22128208bc11726410a2e458878703d909362ea86090c9d07b61978822830f05fc6f740c7889a3802061d4df21e2193a055c56f212500be369814f005e17d40e88315065e1cf481b87430eb61fec3858787051607b4a12912f049a511c06380c30156161438782b30e96061a1a8c31f06a120c60e9834304820c7c418860d10be13b4443942c805f0cbc1568247005e511a08dce7d0235256e2db90ab0465252e7dd8e0b082e3f224a2c509293524de2ac86f292470b8440f4919a072511a476c31f27f5230e19092ed09ca230a465c3250cee337c165824f1cd1045e3a18811022d230e17086f30c0a424a1e8c69d24790d461a883d09167217c17080b90b6a12221b7c45b06dd229e127834b02a20c8c9f188a6915f0c041798280914f0b2c9ec857c9137513c446c6050e3b17e42be430b8e3a0c2c82a4877862a0ccc3438bfe90d7118c41e482990521f3a433c519261221da42dc32d220d21262348c408eef437447c46278c4e1dda421c315135520d6a7194a129dd20be30f845f0fed1efe4c987d312891e4605489968eef1744326475f9566242a37ac5191085196e291865a827b118c09e428d94ea0a32361c507180d1a3e36988ca8cb7141c453418988b60622300c5630cbd103e363840e80e30c4403845c1864e230a2d6cb3511d9007e008801e896f1b24435424586260912145c313051510c6189875e884f0cc49ee440f83921efa02ac1c900a9101e193860d0de90e6e170832509121bbc30287de872f118c3c843718a0e27a2167c32f059d0dbe19d8866859f17d4426429b865e3d3211dc9e3119a278210bc0a92515082ea968a2883bb2124a27418b848639ca09ec45b12e1048634a867b070903ce20781dc803353740388b168023004418f801904760d0c1b781671112)) (q (ReplayFast.packedGroup 6 0x4a3c0b384ef04ea008416b84c5097e359451744ef8452042c33e94e10cba059c2778021097e1d441b087cd0f9e201c3fd87f1117e28823f8cb9f24322fba3a8c98b131a53c44b944ef85ae0d3c093911508ca0414140814d17565554021875127e511968fd8874872b142452f410b88ca059c08584ef04d5042e1ca810b0f8f118c212439588ca0e54277d3e102121f1c87a84a309de442c58e814116c50e560b3826b08ca096409391fb10ea04140f783bf072a11bc8158f2f1dea40248db87f117912076a70893a90330e449fe943b09de548c97a813f01162c72232c46502161ada3b4c8910a8d042e9f0810b10e919de140828706dd1196114903e8503022c0a642298dae0c94114824f024a0b24a098e7722a207640d6869905010b0e1598464845308a40b3867704ea0b0c9478021097e2402161c463058608a494781670cee09d4010872d897e1484a7785470f9a1f5c4038719142248645808d1b14550b0e40e822884eb0b5c29e812723f62c740829439050508a60b38229004209d42638463120d09d683e81670452008429084c704d624b408486830a8e128c3eb910b0e322d8c9978a2684d70de40104229903241f44aa814b0452118c3b4422985561cb440c94ef069e44540b388d7045209ac4b5955318a509ae05d832505861bc2114c3250dae0d3c0a8826b04ea0c3410e8229126125561a79115019a032c34c91fb1032049c0a6881703dd250e22d847f11fd1cb640c94ef23f60d3c88a80cd01961a64093853d064a059c2a084750a76205c0a6894311ae251c0db873a85872064a7784e705860eac4aa95070e5a1d7c5944955903253bc1b087cd0f6203d451384cd1759251e32086ee91af235c4784943864a1b5c0b3834f02a209ac13a830d043a08a443694ef1277235c49984cd125d235e1b088918fae1c644da89b7135e271c19c8f4c80fb051403e86988f2b169c3ca857d09221c8c909405b8bb2016a43bc865127506be52793bd142101f60d7807c90b329549908a188e931e5433d866d0e921c8c24885a72425211679784ad20311eb6273929c8b733f342dc8d9a8e77366ca548fcc8c4f11bc31384910d0a29e2244c89123e20bb2140c34f02a2463424482808d43150423191fd125500b677a8f2f171600b46da453b8b5e42fc1b7c8d70979042e23d810a826f04dc43b82e3001e284ca9f890304f7312c4d28b591479068606a8c3b1b9904de09b800f05c60dbc00881a10f9621649a441a191de265c96c89aa826f0b8c13d8877001e04dc20e953f0a4e1eb49ea90370e861f3440886fb06e104de00882d3063a1a6c29d86af21fe1a840d092dd01aa186c31086250c7218ec31a81370192211461a8abc826f14ec0089341026e538439d8424922f133448347ad825e242a13dc87705c6003c13d459ba4260e121a3c46b178909ee13d869b0f5a23ba13dc9a1068e250c26884cd0b3609ec5528c1d122d0d1e00882d3063a0d1c29d86a120b618d435586210c764d0409b93489287247460e8aba8f5b30744d6441d9a0a29121b7c50706dd02963e988010f5a1fe43d890370bea032422d84d1083a49040af80f5014a062248dcd05149d1c5e28489aa8b37246c60e8aae8873341451542e393c2001621c800f0e2e001417189990a1223d443289f485c727cc33b8859109a54dc4f684c113cd001638b8439001e1a6c17180050b3622ca171c2e3109b27cca5089ea85c7266434d82e30d3a278a171c50511ea27b423182e28e2f10e438b8947128627944ab898706461b7c4aa884d049e1e0c4f5484d909a25224aac01f277a21344aa494388721c5c007894713322794284859b1286261e25f801e928f10e438b800f128e255c4f28987101223d24c3c509113225524bbc1050299258e284886492af003c4cc4947a51e26644f283150a4e1a6c34e894716a62cf4089842705662b024a3c4bf13d91c5e21c8717166a27ca38bc00f087226644f988591196214c4f689f5277a278a21cc9f10872131c00f4439801e1c5c4e484391332149c36f88f5109227a42638a1304f653fa49fc4c714251c5e4f98717128e2d7425f893e928f131c4f649439132253249fc7cb16ad22ce25f89ea90ef003c8754717903210e44f84443966a232a171c1130885003e171800f02ce2792171c2e3001e059c4fc438385da494444842e382ce003c171871715b60e0a434c69b09b91c5e34d816717f602ec09391fb002214fc36c81510342513426e844f20c204f447d8a29139e1c5c50f48678bae4f42342c46f10d104de36c90610d4a1f7c20681370d0a483405842e3801e0b8a407c77f0d790b8e0b382e286f312fc2638a4a85c70b8c1bc85a980220e0e51384c714450de651585a911f50b8e171881d143e19dc19288fb05ae2cd442c8aef19be43646b289cf016e288486a8a1d01520e0a171ca2b11f628a42d48011114e288c505921910221ebc1718379143d0b8e4538a0b2432203c38a861f018212fc43f8a2105c628722d4d043139d13f627e8d6289c71fec2994445888a138a224c4c718ad0d5e60489dc83730acc4e340f783aa47ca007c0f713c2003c07b88f4801f03dc00781b913e20d5c2fe8819087313344f541b981ee003c4f889f3137a1f5c38c82c7136103de07b88f701ee0b7c60e861b0172282207bc4490372003c433835710ee) (q (ReplayFast.packedGroup 6 0x2db43c28b74843b20f48fa850716fd085e10e8463042e02cc10ec21d042e274c4ef850702ce00b44e58561139d08760b3821c8453131c520421d8452085c016821d04da5394a9a892d107908a60b382170a4206dc016821d045208aca71826f1092291441e8a1e84df28a441e8a6284570c5c290889b045609bc50f8a0b0a0e554a137c1af0d1a20f2115ca451456286c283885a845308ac485421d93fa27e46118a08842f085c16389df08c600b44e581b704de54d44ed936723ea277210bc167058e118c0db802d059e087410b82290a12131c41e8a268453085c0db802d059e0874a7281b72a6a297c305856d08a5085e0db802d059e087418b85210452142441e85470f9e1fec37385ed0ada085a114c1b726ce08a4514421d945609b4290936714c6142410e8546859f282411489f8858f23cc16382cf1216059c25481b7005a23ec13881af11f2049412a81b908ae2ddc1b9814510310b3e01688f6858f242c0b3822b805a148481885470fae1c64163822b11f50b1e818883d12b10b0e22f89648537277c522878514c509c648588f711f654d4483426d898e2982135c57327f9085e2628a1c836f09ac136827104d606dc10b829b17f602ec4ea800f149627ac15d935118490a6e10b83790351085e138826b036e275448089eb05361e3c3d7878d0e56085c1b08a3b1232538213ac951065e0a6ca30894084d709ac0b381b710d209ac0db850504e2003c13a869b06c209de18887d70e320b7447482bb13e109d634d891684e334dc0db426f82ce273a135c167097e00820dbc1b704d609b60b38a2084d706dc52789d504530ccc7a686870f0d06e648588f3181223d20dbc167097e00840dc81b70d4613720dbc167005a14140db822911e6277c116c4630ac108a6016850502ce06dc29182290a0a21aca2d822b8fc623c2114c90b06c208763eb8719043906e6016850502ce06dc0ab81b91416422447d833908c655420dcc505005a06e447989cd0bde23320dcc5230a0a06e43c3878f100e1ebc2a392af044f118c485421d8fc6271a0dbc9f9036e272a106ca2b2432282a0dcc1b7119a0dec50d41b7941204dc41e41afa4320d8c46641ad855a0aec50b413788c623da07fc1b91435024e39185ea805b03fc12c8093005a04dc00784bf251e268a07fc1ad012603fc94794e081ff03fc12c8093005a04dc25f869d251e02d448040ff835e06b412c802d000a0cec09b80ff098a12fc0db831b041a325497282cf107e4f1422b8a4f14720f1c522420d84b200b421c8004836f0964016800514c60d5c51440ff84b2024c0168137000a0c7407f824f0f0612fc48d40ff812609640168137097e03fa0d7c259005a024c09b84bf251e27520d6c09304b200b409b87cb10a6232c25f81ae81ff4a3c0d7409381260964016800f1352096401684c7026d024e0498259005a04dc00284c7072a0cec04f8906812709640168005035a04dc04981b7098e0834a72829b01fe1e1a106c259005a03c409b41b785a606b4341867c835b09640168379026d065640392bf10ee2c820c7c2c7135d058e9908a1282c321944ef415988920de4529410b899a276a07fc567142d03c626389da819b14244ee40b5813e0cdc50840838f2235fc53b402d805a0b4c041409f88c602fc5554091894e41042d98402805b150401690cd25d2020e2a0802d02dd01f64be85da80a31a8460689c4805b34dc01682c9045201440a2808300fa0a0c92586d080fb08a4016824f02ce0144041928f29c20b2409291510d4646f4291802128264e44187865d0d9201f404684bf0e9222b422b85470f9e1fec3728a4c80fb022c03e4083849e0b249c882f705e605140929151035a020c1418041249211948d64083828a093c164812522a206b41a781510ca246d4592846505020a1c11681b5008602d48e484b70b22191a028c02d049e0b240929413069e05440288697029a03fc0828699163a1cdc0ec84f109e6027c04180b70da217543ca4051805a0b24092816700a213bc0a6407d898a01f2041c279041901f625f8a2e80a3049c4bb8464805b01f4085802d00a2059c010928f05ae1b442ec80830e5a04f4a65847f058501f6085802d00a2059c94782d7045219ec336807d02ee492404885510042305407e94cb0e590246a7185510a46305461480fd08ae1da203ec229021600b494780510cf619b42a0851d069e054404880ff020a04e413c826f0e6e2c748c684f3070a0c340ec85bb00f9024633d866d0b4e4a3c16b834f02a205840a6815902c603c4048837f182a08e2048c34f02a209dc1368195231a488a028c2d70d7e0d3c2a084a9024e445423280cd020a05841408043008211d44a190091eda3bd42c3908301220f643a69026805b042c13581410296051c35b8229016e0d3c88a8465031e0144016847b07322eaa016c465016e1504114834f222a063c028802d08ea43c406194df044e1912016c465016e08a40b3834f222a063c02880cd077e06dc3e3834f222a12a40ab8fc91eda088401641b787e620740db8016831f033429e834f02a209c40c781db0456087430c864b0a76191a135c16704ea19dc232826b0cfb04249e74677820a0a0c02088e3029a049c13544ef821209aa13ac27508ca1ada13ac229069e041435b853d024e44541408bab08f6534433b410b8216) (ReplayFast.packedGroup 6 0x53bc0ac84630e3627ac46180b482b354fca778a4f045228ea07ec0770246006c07e8901134653845268159149e1a7405a415986360b640cc846b145e359432e81b681fb01dc091801b0dbe0c8406d953f1886268ca778a3b16b2213206dc90100ef036c07e815900ee1ee48c1407780ee036c5984159805a2d0a07ec42501b707bc091953700ee00b416c85d9046216442ad85590cba141400d80fd06361b943fc8803100e1ebc25f8a130d36036c05b81590342422c1b841a19afe38dc4d041598a0a0c6ca9b865d0dca1fe440388ef2116242a07ec0770a0a006c48484bf14261a6c0ee89aa81b71a6c2ec846f06ea191411f862e80ef048c0f78505042e01dc26680db0a4e54fc0ac8a4116b211a44f8854707121f348628a6081b712fc09185052a6e19cc0918321188654fc05b801b01b603f434d81a081fb094405e8b5901f909464f489f5045311a484640db815230c44f480db017a03f691b8a4480ef13340f784bf1206241c0918321003600b416c95370bb2310c34d86a30ca21a7c2b792d309ce139403b94a501fa184a10bc1ef042e133400d89a9097e048ca9f80b7003635fc19082d92a6e17646218e1b0ca238d411486a30d3e15bc96984e709ca01dc6fd81c3132908a600d827b1501085e00d88ee83df07bc00d8216843b279c23f871a842f132c25f850511fa28c434d899f10ca28e2094c1290d264ae2105ca0711ee27ec4cd8a0908d606620efc777141d07764328a628373293425f8a54836f09cc37241a993fe282413992668333149c398418b897e131c5ea413b88de3db2093c33f06762d1a091c01b21d5047e08f8254823b0cf441740efa06e201c5f8409d813a2822069c41d13d102ce01689cb13fa2fdc503409b81360b8a04ec17f138d026e4f6953513e101d600d899680e744444f2405180360116016899a8037059c0c5804506a614fc36c81b702a200b40288bfb024e1abc23d84bd0036513403a844f2966034c2a2809b0a3229d2028c18b00a2011401681a9013a0ca4059813d00e651fc10b8463098e0d7c4a8407380a202cc22b8045035202dc0db854127d610cc0a0885d03ba01cc20194351ce61d4a059c051008a06a404e802d0652062c00780b328fe085c29094e30a8e1f3c3fd822904ee082a059c0450352014405b81b7005a15049f58433024a050442e81dd0ea602cc73984c51b3a50d42018b6481670e1c475409d80a2011429f86d9036e054428c82e110c602e41a286eb0c0a189432b85e52a2e04e42194097a1be241a039c47f098e0942028c167036e011402882c717f501460288463005a04ec194804503520d4c29f86d9036e05440c5809710ba02cc219947f289a45540dc86ad0d4e2a24248838708de03bc10e93f3028e0514aa7809d112a01cc7c1854f098e2bb2077c045036e0e743798621017102ce01681b7008a04ec194818b012e003c0d485210a2e0d4c29f86d902a21504092811d01de4e1ca00938d037213f418693eb0cae077c0a085af0016066459984a5136e09dc2a340978e4219e42ea839d0c0e167492984a280a301141a986d9036e054401690310276006419480b308ae062c028843328fe513410b826a80a300b40db8045035214841a9853f0db205440928123023a4e1c04e847d028204fc0ee94010d72025c2d7877f0bda29c47c1805084d706e48aa8a88812f145c0a881250246047404e839f20ae025a059c02d02760ca481880450352062c059843328fe085c3a9421da7e6429210bc3530db2054434e86bb017102ce0078521008a06dc0a085470fae1c6426380b303bb234439041b9a80252cc6c3418b9a6e011209dc045019606da080c139020e040458e40cb8c16218a059c27512e9027628b8501081a1df2022c167042e00840658045013a02cc23194e30a4a00b42a3950702761f3c35187fb144e273c10e92db04dd04eea8395510672282a059c0cb0166032c04e804529c6541c47d409d836e085c01080cb013a07740c5409d836e085c01081270196011481881dd013a359c135834f037204f204ec53d024e054423d84bd0a321b5c8ce85bb175601d404e84110ae615ac37a86b504aa0092065c167036e085c136851702a200b4010853d024e11ec25e829b01960b1c6b38bf912e20bfc4b3906126a6553c92e843508462ad2065c1b7042e0084065800f024e09b4022852520620b1c6b38bf904d60cac4b386fd26a6204c4b7813b05850b1e065847b0a7a049c25e8517175601d4069839108de4f0a135c1271ace0cacaa840cb88f614f409384bd069e44545d58075019609aa14dc47b0a7a049c25e85bb02a21b5c830840b08564d4caa78bab0852359c17788d8808b059c0228217004206dc48582c70536062e29e812708f612f40a886d70a3246740c58bf904aa2eac03a809d103d062e29e812702a211ec25e85190dae46742dd80b712ce1ad4250849d0aba15ac0838101074a0b142088b1d07ce02740c542c7808a242c14d8217004207740db404582ce06dc10b826d0a2e00b4010853d024e11ec25e82c717f209545d5807507224ff49a9877d008a1d548a9840d28f10b1e0db8217004214f4093847b097a09b428b890b02a2259c02c93532a9e46745d5846324ba2a82136c1a900a7145c0a8853d024e11ec25e80530dba102c8ce422b892215b210ec463043a)))) (q (q (ReplayFast.packedGroup 6 0x7c25f8259034206dc46882ab1842448c11d41b785be27aa0d0c8f511f221044784195803602bc4918a19138a21044f9413b815e34dc34e81110172186c47d89e5141604ec4db4189923e03045434187817e06520b0c101004212fc2a3897308d22eb2057c16100362cec057416182c2006c30b80ae82c304440c38a27023e006c0c3811102020084483852106d202bc12c83271a6e118c05c854702c2186c3e6822f0f6202ec16f818916a1061e2638136823f044487541018022006a057c1870222006c0088021098e148428481a1015e077452084690a8e1f5c38c87e3138502be0d081b7030e044400d8011004212fc26383190a12077452589bd11321f3c3eb89a90ff61c6429f86e70dca23342f6865d142e4d54092811f0de6040458e839d015e4eaa0eec111003600443df41b78342061c088801b00220084263875313e20cbc55941a1822206662d4801a830f006c52f8111002217f209bc01f003504d60608b728223044400d82d911d9044609b81350222006a09bc02d05a623b209ac167026a18a46388351003504d606a813505c6006c120818725ba04dc4888a6702c62a2a09bca07026e23dc284871a826b006c00881871426131c09a89f08223061c08841958192254a088c011022223b20c3c31f0e19058e06093b882c3217c306865116061ae20afc23d20ed05662ac846f10cd04ee09d819d0eea1d9c060821482770abc60f4135938626a450b82af06760a42097c2d710c103d625580f4824f273c4fc817f136d027604e89de8137026c4f241238c16443a088c3210c1a217c581916882170c9c3068b03104503f6193860d05c21bbc325864f0b161894328838481ef0c4495640f1938e03fc15c830b141103be197860881cb14c41eb404589e2011206dd3671785034e28888d2819b181c34240b5804e30ca059c331024d02962938886813f158c49b407785c62cda03ac0ad01ed001612c800480a30c9ca3a404589d218b2019c50d0431006e02281230036014403b89970a4e029403a89dd005a272c479831908d2151c3e787fb0f8a1b944ed865d05b254dc01989d080ef011402889d280eb01d428c8123008a01dc39289d7024601d4a50804501e101de03b81230642011402880a513be027c49e8d050cb624e43e68195059a4ba204fc33f013e029628389d280ef006c022899680a3011401689cb00a2277403b89db25b6200c3d789bd11e501de0228051019a23cc022801b132e219404f89df066e1a744e64051aa7e048a022c0b5008a149c01680770dbe142402880d301b6029423180b31052151a052c0d30a121b7c40a80fd11fe1fe481b875314260e2435788f511f2057c08880a481b7149c06d884912c6291206dc52717ee23fa069c527120e2124520405180ee0c6c28486df016a01d4028856d08de14cc30385fb10061ebc06d87df1426131c06940db80ea014423780770636142429988030f5e1fe402285270a8e03bc11340d3937a241a03bc0b5008a042c03b8a5f29c6290c4848b5913e6036c5318389127d01de0918075016e02d401683210a321bc4969867f0bf2034c3ef8aeb00ee550407284c71862061c4df40e5898e280203bc0771409034e028812300ea146496985f906421bc433f866f070a174405a8045005a04d4097813b062e03940ac8ac501a505661908343047e4ba40e787030296465c2dc89b481cb149c5228507015202fc072413b94122b144fe412f8642242c47b812f062e0d0c11f81cf0e0623e209ac90714c224b4432410b816a01d40288045024654fc2b68a5f0c0e17ec0858a630fbe24fa085d53f01b74fbc48440b5824601d4a508051008a149c05a95370cba19e433580db0d3a1a6c300822b106a118c2a387cd0f9e40dc3fd952f10b1036e29380db0a122124a9787f9206e201c425908b13ea291411f862681b74fbc53140b5824601d4a508051008a40c448495370cba54bc3fc9037100e422c485869d0d36058c47c4051805a014405a88fd13f6036c4378a3481b702d40918075008a23f401682d913f626e4575817f181e3d2c506823f0d3a279c1348a38816b036c0288509008a149c01680b50f9e1f443fd872b01fa11ac08587c51386020405f80e8821701442848045005a048c06d85270dbe006c05a87cf0ff603f4235871b06361b9c3e8872b041626cc171862925e208fc542882681fb23dc3e2890681b7014428480450a4e048c16c80330cba54bc40187af016b151c2358b7680a30114091805111fa28dca9f80b7145a141c054821d047e382a028c051026a00b45bc8123064254fc01694a509a201de05b89c3012e061a028c02d024601d4022852729420b64484803308d6281c4e2925b02fe02047a5879b047e27ca022c01b00ea01144d5805100ee00b457588ef132a02d40bf8463027502d64778785134101160918075003654fc6cf80b7008a1464190802d2582036a03bc01b00ee02d206dcdef02fe265205ac01b1352006c4cf801b024601d4a50871705b200cc32e80b5100654bc4d540b580361c5c3d78523068e151a03bc4d1133d01d603a807713a901d603b8075016a042c28284bf14261a6c0b088f2816b133403b89db00ee01d4091953f0642310c479850513a62d644e4407580ea01de07e80770246006c01689a301b602d4a708a4b13fe157c52640b5aa7e) (ReplayFast.packedGroup 6 0x6c1b68077249e45dc1c1407784820d841b182c302ce0d7c05f801b00ee05fc06a8e5c82c30584057427d8ebe2912013c305004e09f21e3ce5106da393a1d3c4db251101d606a807486f309ec1bc839f803609aa1ccc04d07510e5e1fb8043074d06d62df81b4872b1b1c1b4437b87b21e4c8408356800b00144bd4379800a1c3a1bac00511750a8e00282a286e700145d14371800a51721b4c00509b10d8e002894e86c3001458a435f800a2a0a1adc00514b50d5e00284d286a7001426b4351800a2cfa1a3c00516d10d160028b9c867b00145d04339800a2eca19bc00516a90cae0028a50863b00144d3430d800a2ec2185c00516350ba60028b7c85c700145b842df800a2e22169c00517190b3e0028b2a858f001459142c3800a2b0a14dc005157d0a4600289d884f700145124277800a297213ac00510e509ce0028a3e84df0014524426d800a2962135c005120909a60028af484ab00145a74251800a27ba11dc005168908b60028b60845700145de4229800a2f82113c005179d08760028b4a841b0014593420b841608340df8f1b095a3f8210cc1c903863d0210bcfa11ee606ec7f8420d9f0e12b4786420b9e023d3a034c069274507fe09f915083df0e8c91a80431ab5078e36d86dd070907764d780a9137506e60028a14836f00144e041a3800a28ca0d0c0051405066630588b703fe2f4c9f2418b82961b420b0c161151a198454941618cc62ab209ec787206e4fe209dc005164652bc5b8411f9f563e941ec811e826f00143ec411f800a3eac7d28ec70f26123484b411d800a527a088ce1f07b238b2080c10115fe198c56741018cc2199456a40f58f0e0df2078d337070902be45a8ab881371b043628faa81130d240d591af282501c6196831906b61fbc26f81e2805b17d405484310fa5008e2ec81590461007e18c850f0bea31841758022803700140d1400f800a003a008c52d1109003e3a58b1e800b01c4044800f0036001401688c503a608f41a78151064648bc95e85a7046a450c30694e318ea0224038833300360544002834f001e00b40e988c5047a0c8c91792bd0b4e08d48a1860d0bda004400f890911e223e4159927a80e3003c00d8005005a23140e9823d069e0544191922f257a169c11a91430c1a538c008801f026e14844448071027a151c3e6880704190226007801b000a00b446281d3047a0d3c0a88323245e4af42d3823522861834a7185ed026e148403883970a8e1f3c3fd8089128a047a044c00f005a00144448100803f0c8c4538e77024a0b248f094048037003c0168005111243aa007c005003604dc00f800f063e310c044400f803e01c4504813713f2003c9728a068113131c502401f826e131400d809b001e001400f80af01e2044407a850900360044002811d011208b450e411d80360044002808911f903d600d8011000a022451b40f1815e04dc26284bf003600440dc8a2f120220246098a20815f04dc26284bf000a006c00880711472293c044c391047a0dcc2ec846f0112394c7ad83fa803f006c04d800f000a02bc0888137098a007c07894e30036001411e86d5026e14840e9807108c6151c8fa87cd143e201c3d88409041a0d2437c95510c360ba411a8781017603d2078c01b000a23fc07888fb02230c7c62140f188b647d2057c137098a007c5218909108e1f343eb90c50e3226ac0b38a2906660df44e2401fa9c604dc290801b000a01c451c8a63072e0c642a3823d0f9e1f5c3fd87190dca1974a9b801f1455026e057800f026e131c0388a5f120e29844de87cd218a026a057c199001e01c409b84c714be4b94530409b82ce26a2007c137000a006c2d68327000a0de428c800e803f001403880f105b9003e3068ae9080d001609b800502ce044408e84a9015e04ec04d801f000a003c4f984630a12158204dc01f0342026a09dc01f11e9047600f88b28223007c08840af93ca007e0db801f183a02ba00fc8fb000a003c18880af0036007c0b0818b097e2404818833d0c3e1bec08e87f7101604ec47e418b815e058400d86171211058636188fe815f00140b3801b003e1484002800f02c2142408080af08c6215a0b0c161003601c430b8a6282c30014007807102c2006c00f85210316131c0ee80af10ae11a45f28c6717c50776290816100e202bc5688856836f059c002418b800a059c080416180e2141c522413b88ae138a002c13b000a266209dc13b183a0014477413b827600160028161031604444b189f2831705840028d05109640dc3e6807106e1047e0388a62800b001408f81370342062c419801a8343319c00d418b8952026c088411f8036001441994211a0a149c03880af020222141888a08820301c45154005800a22cc09b400582c200140c594e10e36212c08f87431022149c19d86ff0c36040422b801b0c1e29340d082410c9506865798a20831712fc09b416191ea341405741018202284c9de94c90a4e212c38f818b206e006c25f87870f9a2f5c5cd90e111060582002c541000a0656a9f816e800b150400d801f034206dc00284c7032a27c20dbc1010e3e54ca0d0c01b003e15043a98b35032b16640b7418b8e3e062a09dc0711359047e0388a4e822301c44fa40af921601c6038811f1a6e003a038c11f015e044400d80b90e421a7469b89230c3601c409d81950036)) (q (ReplayFast.packedGroup 6 0x9ac35192790042083400280c109820cda002c26b00420eb443f8cd919ae39c43d987b7000a130406a876b066e091419c420d843a08348218226834f075c3398475077e18ec31994a319be18dc35f82d10d4615f42f3805115520084135829d016e38147038dfd1bbe15dc0d384ad1be246f470041d78c661b7c758800f05a235940eb42058ce62f720ebc8b71d6211d20d1c1a302d2267c0b68a1d11fa075c51b92950fba04f20ebc1d7143a05b40d141d7845a279c1028a3903ae08ac34d8a34845b081451c815b034508ae0eb88fd0dbe414c0d1832f21c200cc3c48a2f0ff608ac4cf888509b62fcc410865d113e27ea102c2050456267a102c2051b1508ae0b481a283af28c40d181d702d2267a102c787206e4fe447e41d78a5a0c549ab88fc81cb102407241d58ce63ac20e7c3a51b760e8a0d9c7e70b2e15c4249840b0749067678181c30b8906561e183cd1f6d05e6190870282c706e40d0831d0ffa09b2065c31f04821c0c0b3826b019609dc0dc8c0301aa4b741288163036d032e37b831f04821c0c0b380cb063a09b46218d0504a1046e0dc86bf04d6006c08d8379023a003c0bc866305a6503417141798d7e046c007837904ee09ec47384db04cd046e0b380cb84d6006c18e81b904ee06841b9811b048e0ac4845923704f6203405e877304a201dc1498343039e066c18b9035027902be0238a4b0cce297a023c04702da0dd2023c375008e05a40574047971e2dbc18a905112bd003e1ad826b0196003c3068047048220c422081b9036e4dec128411d83420c4413d404784d6006c0d0826b06b6032c007801b036e011c151823d04a209ec1b081b8808f09ac1ad80cb00360a8c007860d008e081c2e0811d23b248e40bc8fad1f4a106c12a41798c1a0c9c10481d7040e47642e082db277e217ca5f944d21f21b3c3348e730c8e0e1423a85b70801011e151860d064e22f40238179040a43240ea94671e92217c90888b8808f0c9c02394be823b37f416d86cb10bd003e00d800f036e047406780b7053a04f4464917724a252f4a5b411d827a006c007829d016e0c84a5281b711920682007c1b7001e006c09e801f04e5033e174801f0615003e00d86d7064208fc03b94a528ae059c1b68367001e43240d98013002a15942b18256801f0a7405b800f1bca06740dc400f826e02f4007819d1be6370c0e381c9056e033c6a98df90586176496f400f801e0d1a065c26b06b60654305953f00360a8c11580cb0c2e2c2c94c8919116e0bbc179819306e219a411685a710e20e142e7864508ae11bc0db811d06b21e3439581a3010203a405d85bd047108b615181b704a2090c0dc819d088221b43678f7a8197146c1168d3710aa032a116c01b2a7e08ac15182eb189e08b2175c371054604741ac8787100e4fa413b422baa7e09ea08ec11d04f5032ea9f8379003608ac06580b9116e09ec97b861b0ca21ae45fd80bb04a2309409e422b86f208ac116c27705ba1e1c403822c85cf02fc060835e849b09342d38602853b103421c82ce83030c6c0c085f303d1057e0b3827b0d3a09ac1ad801b0d5e217450981a10d4e1ab43148379069e0b9c11e815f054e0a747d384ad1e250b9e09e802d05ba1e243fd918304e609b413784910ada13240d1423b847a429a115c2c70476410c115422d8df60d44412822c83cf256c8ed41018202079c587426394be199452642118aba0f520f5c73b24a2503a0f3c6df02022bf43338ad2815340dc108401f8342007c0db817f0152392c0f3835a8153112413d81b702fe0c5c3ae875b01521dbc3c4826f091e07ac131401f889209ec0db817f062e007c1ad81e70eba1d6c3b7878904ca07ae1728d448153104c0f080b7015206dc0bf81e115d637ba0f3c44904f606dc0bf8317015207ac0f385ed05ce0bac1be87890eda098c84f848f04de146432e86ec889309ec22482b9036d112600d81a0887309ac0548272883b1074516443388e617641fd91c72a5507be87894fa8223119c20681ef022110c62128bc68857103450f4427a99e2422212c897009a550a20bc4171dc20f64775441d881a23f220bc3cd07863b92206c0a902790dee7028dd11bfe0d16246837a84ab0c3412a93d30689101ea338bb687ef18442ff43f3808646121f3c7090746010c0a643d787ae3f541ef8fd687af0f641e98fe686c30c440f6878b183d072e1978360838b07146b58e67037a395a0e2c1c51ac206fc6af41c5839607121d3cf6d2a3e529c6c4439987320f841ef83c91b5d0e664c983e5079e40521c1cf8d037e085a1bbd233050a164c1cc43639fb23fa420b8e1486c30cc4532434d85924caa183c30706ed0cf641d813911390c3e18a8b95084e0e9c3c443058092238216fd55b07b60f3c7d94291a9320f3c1f28fbe831f12d45588500827b04f44cb8169052104f614882df139e04f44ed853111e602fc5f5903b13ba0c44182413d831e272c16f89cf176a04f4479418f85be273c1988291031e14d472a89d3061e1f2c44f89dd0cba143c9e2430f852214d416f89cf0662275418784730a9a145401989dc861f275426789d0831f275c479852d05be273c198830f13be4ac44098719031d0c3e16f89cf0522056c4e4888510a20c3ca6e82b5069a2732182c7ed13950b7e0b6829085870cf415782de80ef08fc1b182c30482) (q (ReplayFast.packedGroup 6 0xb2c46a86970f29066653f8490824b037c06e8d568247100c106411184f64f2c13b40f386c6383420a8e1081b714d423d857f21de195204ac60f08e2551a028c6711af1003627388dc800b0034366800d05b204440ed86df00a2003c94a87ed0296051c05b80db09520cf404a8005024a03cc09181df0326123c09e81a7081a26ec0cc8a1e834f23ec478819982fe20da0c9c8f7081a27f2091c137120103ce0798e2107b63572079c34507ca3562002c6df00a2003c0ed811101b60cf404a8583000a12a494a80b7001a051c35f841d06a61f043f280f31baa37746ec857b0b42170a079ce3506a61f043f283451c4a49141bd86411c45036e0ed81a30dbe01440078515001a0b6408880f30296076c09180db289e190493c82908247145436b809506d6153c2a483b50aca158c09140f385ea32d484940958742537c0ea400d8dbe0144007800d012a18f40d340958222025436f8051001e4a5405b800d0b9e17540b681db0a2a05a43f680050b06153406d802109e20e84079863f0326020c260821c8327380c1e98dfe81e71454079411183b61b7c028800f26ce11c40cc8e5481e73ac4849866905e630f204ac1db0345003636f8051001e076ca2886d10ce6003423883a1012a46ec09f813a812b1b7c028800f0da219cc32f81db28a2003423883a10a924a5422b91c702da05a43f686bf0222008493c8c15012a053403f86df001e4a540d1841701e6064a10ec13713fe25a4451897281e7130407981131421064e04188ef01d61cac3c6899d09822a644668a8c812b051497f854f012904460ed86df00a2003c28a87ed000a20e434f85f921260bcc2f584f7097a476c58940f381e63c841e18f2681e70da41e68f1e8107020c477400d8dbe014400786d1238e05b40ed8169252a1fb42c187050042305493c80f3001a04fc11b821c81e71b7c028800f0da219cc94a87ed0326076c36f8051001e1b44339945101e60e842c19279238e1c1460a816d004205a494a87ed043a051410e807f016e025420b83d712f2096c11488f102222b32114c881039206ec7cb83c11f210256506809504160abc1598b6a843b0e64599809483b71b7c028800f0a2a001423985d9185a160c07986450c0a17e40ed94510da22604014843283b7160c0a5840502ca0ea433a80d282cb100c2dd93b0826f103451d4125824a0f941ed8ee4824b35c41ec8d6e82470edc0098015090903ce002860b026e191204aca0d15c22b2c4518a6c80a322340028051277e215427493370af90146002805125322c2c17992130af9014602880950ce615f204ac005012a191475882d11aca11d2028c005012a191402880f3128e1bb41798ae681e7001409184e90bd6076c28a826b09ce03cc2b1855b012a191405b944f088604940c9829d05a2059c06a82e71b8e37046e581c9036d048e00280f30ac60254322944f0886424c96982f30bd613dc091812588ea05940b78145024a0e2c40b416588ea059410e816f024a29ea10ed4c318010596200952502de0b4409283f28247001484992d3012a1914028944f088611cc091413b8a9e068a091c55b07420bcc2f584f101e6064c168824305e60bbc17886a32aba0084091822123460aa2091c0b704720a9c0b2821d0452048c09d8deb1c52387470783d9039224aa114c41d0982240210ec0b7043a107404183ad017e3a1c1ec8e8e843b048c09d82059c52075e70e819587b2068a09dc4ad089a378a091cdc9095a36fa04ac69700a200142ea85cf070a02543649544812b090c0ed85eb09d21b243764051800a528c32586470bb201440918095026f173c2ea8005116e2c2c33482f30b35048e00281a70c8d025605b826b053a0b442248dfc80a34a5455340058dbe00140ca800f0d3a110c04a85d90b9e18c431c944f294604dc09185ad00a2179c3174137812a1b2445b412384d6494487880b7053a033c6ff8e031c0e379c1688415027637f415c8268812b1b7c0ca800f111a048c36f8195001e110c00286d70d460b443688673040a49e42be81a30bce0e6404a80cb064e2154272816f06962b8ca2692de812b00140ca86df001e110c44d81230c9e0b4436886730d4649e434e820503460e6403f826b04864924aaa807702ce54fc4bc8111026e08a404a82ce82471b7c0ca800f1136001409183fb03ae0e4c168898083af065400281230d021b7c007889b07f653ac201864f08aa0874a9f86170455048e0eb953f0c2e048c45b822b840a090a0ebc1950dbe003c0eb867305a21b420ebc5b70dbe0654007889b000a075c10e86a3044f25fc614421d800a193c36f8195001e217caa2857d0c46090a0ebc6df032a1c740074195843a18d43058605000a160c11380db23be0e840ca821d03ae08ac375818a845714543d34227843a089c11586690b6a15ba115c14b1ac9089e10e860503ae00142c18403080a3d6c3d180090cd2471c06994ea843b3ac410290f303ae00143279295048508361cc81a283af18c40d3c6c91d61065616f81a2800b18cc36f8005001e11c494a84731c7a107428a909305ea513c0eb86730742081431b863b032a477c2db85350d3618bc2589306800b075c3398633289e18dc31d800508e24a542398e3d074210740ca86a323bd06560ca859e800b1a7431d94a303ae0814319944f0c36069c30b812305a2) (ReplayFast.packedGroup 6 0x29408d813d01ea083c03b801b034202d40db817f010230447a540f581ea059c18e40f5814a06e4128833500360684123814f001e1b4c065813d29261cf492640a581fa0d6c0658051014a09b41cf81a10cc604f41cf81a1036e05fc16680f481fb01440bc40a584d601444418341109e059c35180b5063a029418b80bf063a09ac34e8277036e0cfc0408d0c81ef0654169901a819f084c18380ce81d3186c07440f59e9649448bb925b25c636640e68fca81d3030461240cf9b620b3c80f40cd86a606541a840b5800a039c2ec81112a6e19342ef80cd072d027e0738474803f039c067809f073e09ac13d81b704e6068422e801f057204f4074869d05a202d417240e9836e068415c845d01ce06e4466878d0e5603a403f814b26c63ea411e825081d3176407388e5080a129c8ec83a6816b08f47d4409f819e09ec1cf80cf04d609a4139801f06f2039c13681b7034204f407a80e902fa027c93b866304c9027e8ec81b70342007c09e80e706b60c9c306809f047a51147d4814b0419027e07a800f06960d6c0a882e504a208ec07386df05c2183407e800f10be027c9f3849b016903a67b681a1036e0a6c172825101ee03043c3878d0ec61cac07481bd26a2085214dc23d1f9109a6135845d04e5033e02880cb019e09aa088c0e70bb20b64a9b864f0bbe0ebc468861c81cf02a423980cb04d611bc02880cf853a02dc70540a988e611bc1398473015209ec0a582ab073e09ac00f81b7027a068406780a101ce094407b8787206e1ec41a3949104ee0e1c1b081b9045e1b8c35686af289a081c8df8bda81cf11cc135839f015209ec00f813d0556047411e932f0f0e40dc1a3810b04d1033e0d081b708ae08ec128811101cd02a6239827b08e611bc139847304d606dc1cf811d03420ae4067831d01520d1a067c47308de09ac06781b7073e068415c829d0536003c0dc9277065a23341238af10f0e09b44038771058e09dc29792ae858f0f449418250853706dc0d082b9053a028414d83870dc63eb4103841b23b23e9214dc1a105720474134c27703a70ccc29792e6819f11cc1cf826b08de074c16380cf04d2007c14d42c7858e007c18640cf88e60e7c237826b03a6033c05b82b91c35074e239839f04d611bc0db81d304f609cc0d0825104774a2c9d080f683a711cc0db839f04d6115c0e980e781ce1c9c39590370f1a08f413d81a1068e0df4085833304ed074e23981b7073e09ac088c23d03a602ec415811d04f6068413b80bf057214bc18e823b0c360442078c5c901e108ee1a7823a8677188437942e584a21ed413b4265862a1b943ff88050ede1c6413282e506b90c6624994d885cf096c77942bd87da18dc11942758da240f41488896849736ac1698db08493068c1678e20848336e40ca8daa847f1b2c16d4227844e3a4c1718e8e844f0b2c1758e8c842736e41758db083af068c18382cf1d0e1d347444163825655620afc15f1c520b4c710415f85d6075a08dc39f02c609b419583890235042e0e9810b02be142a0f4c7570f8507460e8830b04ce36420e8cd9503463ed20e0c1c11b2a0c1c7de41c185c60c2c6c9419f9b36068c7dd41918e720cda0c0c53520c1050e00685cc81c31b1c2d183371dfe0c8205ec4730b050146028816d04d5029e614822702ee1dfa028c16d00a1028e06e80e11abd014603b805103a20f12028c23f048207041df83c104b206dc1738167032201dc1e483c504ea0c7405e805104ee03541e382bd0d3a09b2028c0bd06760c6402881432672029c051824b04921cf43a0875b0ece06040f482130be2067a173c1b707920f0412c81c1048208fc0b3819106da2f340dc4191a97645dc0c8846f289a02041738d6c879306dc1e0817f078b090409e43c381020c5c3cd43c1873e06821dfc1c12a7e0d6a0e0c16702da09041df83c1036e103405b823f01aa0b9c6e082e701aa02dc1cf924f22ee0db46e18d4f0382371a1e0c3c102da06da1e0c16d0482006c09e817f03410efe0b68272876b260c4a085f5131d0ebe36883970c990eb6253801686370c6c09e43a3a28e1b821ccc14711a10e5e328896c871f1974aa18100871705540a9881686f7010c0e7437381ae4e321b8c4e724ba17321b5c16b06cf4fbc515435f86be0b8c169900686bf40041339016810b1444042435784ce40320d9c53503664a121a9cfb705a63efa1a8c2eb1f6503d618e8347066240dc07a4347a7f20c721a1cf7f05a63df219ec3bf0b850ce61df8356866f0efc1a9432f877e0e3a190c3bf075d0c7e1df85ca83470f6c0d140818102068a18bc46103450c4622c81a286170f840d143098992068a183c3cf03450bae1e681a285d30f2c0d142e38792068a16fc3c503450b4e1e181a2859f0f940d142cb87be068a0cec5a50339093611e824c85870ad4a0642b786120c1a085c62b0215011627f8044804f0bdc01342b38b1a0e5a157c1e30f390a8e8b9953b04190a462c689848367144429a847b2a8616ec24f90b3001206ca0c4c1a305be43c41484187830e0622149c1dd11e1099e1e981a284af424c1ee86ec84ab00849698a12848b0b44820423790fe068a116d1a10a0108ae21f840b0b2908a625984b9085101ee2df807b09a904966ce8125282e371a10ec1f5083e2472106c36b080a068a0edc41927cd07561d681a2834f))))) (q (q (q (ReplayFast.packedGroup 6 0x3d485581eb071d04a6004805301f9044e2b78eb081fb090416781a3201d014e748842d29ee3ac406790ab002e04046de82cf205900b609680fd001e14d42bf81430a9a1ac492e8513005a42cc02980092986073c10640fd8d5e010435486a3025a0d04166816d01fa11ec0288c4d215641c427284a1028a070207ec113059a0d041cf80fd00a20dd46268d991f8e42ac1748fc2822749741cf80fd00a20dd47e182e31f8d042618582e304ce3692072c48f2171036e7f082b31fa502ae34888f081031c241d28081093101160228d27059e305a022c30b05963062020c00f0d4604b429a8041008a14442bf92850d521ac485590b300260024054814d021222c405586890ab60c0c015919d08e21042054c47b0a220b244b8814701b60212022c0410d460114164922d25ee45c40548571027502a634592f7245a42cc00985150dae14d41dd82f501ca4672022c0410a6a1a8c096814d154602a409d820d2156152c35890b30026530c13c940505fa0bfc8ce80452136156c072ce55082102a605480e50c7a050a072c74d0b62530c3548113096d02a629a80a90e9a530c84a84b68153162c25e86a9096e139c12b40418a6a1a8c09683710a9a4974aac86a901520104460863d04ad0106054812d0a6a052c92e84bd09ee1ac4354955906e21a8c02083f72126095c17882ef0b2e0aa4a0f9086808302a4096814b24ba1ac435495590a6a0dc42a6816907ce02ac94a82f105de02dc15493a720c6057c07280831d76010409e40a9825a14d40a5925d097a13ec27c84f70d5255640b683710a9a0514351909b096e0c643458591049e4d1c0548471064604a405b817902be077404b82bf085504a647f813d0bea2422089c3250155031e164814511160a0c1778e590719027e2ef83ae805310fc3d6843d081600a42e64089865a1f6a020c113005e031c13e80bf013e05ec07388fb02ae23e40ad814b11e202243208643008206ac094404182960d2404691cf008205fc11c90ab0152106c0f28f5f089a3d620bfc301043607fa044c14b069208cc11a80891cb20bcc96a82a11ec223da0adc0bf0226031c04f802f04fa05ec47d815711f2039c31d863710f6052c04491cf0199055e03b82c31a7603944844113817e23fa063c0bf013e38f405b80e7018e190c0ab83ab03aa044c481829f02c6473a0abc157239e01bc7154157a4ba0812089c44d1c4a0b7c71840c783ce031c70440e5a52a001404b40c981922522017c02f00e7056c007402f82f6039c22b801b005e008429680bf03aa0394089840908a21edc3a28072822703940bd800f08e2287a072c17b005e008407381d5003602fc296800f0a6e11c422b93f90e821cfc38a8713046e114430d84e10812035c2578113141d00be00786af0d36006c238802f27f240dc3c380e5141e22ac52040e58036003c01793f9206e1e1c3a087150e7a1eac3a280bf0a621abc34d815701aa14dc238814f08ae1024a3584510c360eac38082ef05f6039418a93610d1e04f423b84bd025605fc4f1877913e105fe9fc87410e560cc405f853101ce115c54b93630142075c865829481cb003c29b80bf0d561a949fc87410e2a14c4a35861b0e020bbc05580e713e60f0c4e240ab8a2a02aa017c17b01ce279429883c3136d006e0bd88fb001e14dc072861b01ae11c447f802f252a242447a800f0a6e039430d80d711f20c54007847102f623fc00d9111206e1e1c3bc89068037039c22b869b00424c843a087150a5a0324204801a805f05ec47d88f5102a04f447c9111073600bc15a890902fb001448340e588ae003c23880e482f705b400740e591fe039447a41799fe63f7416f8fe482cf0c8c67482090c8e0c042e7816682df14ac0bd4167a7b20aba0a8c3831ea9047685e833c81ef144c8e840a981ee02a41758ffe823752e47a5411183ca04f2085cfbb05a63f1207acdbd0346404a079c24b060e068c80140e99f4a0b4c7d340cb8196369c1838ffa8197068c1698dac8183261424c85590102004c85940b984c6281a05ac4a7054e1732054c0f7201502961b181db01e502062ad839d082101de189813c80a701dc273851100a605ba03bd0f100e301c4804830b1b5501c613381a31b69014e5d58bf8805b139c09684e5001e1a8c28982c90a220f9c25e86b10a9600b410682c9049e42ac1c682ef00f900b6007812d06e1007e08f8ed11f760e547e6401b83aa1142007c00f04ee01dc13d826b0a5e006c08e81a1036e0ae49a2400f805a003c0dc807704f609ac00d81a1036e0ae416e87870f6208bc05d853f0d5e035c195861b067608dc054801f0726175c614400f80e2014c128826b0036003c09e823d021501c603b827b04d6006c0d088cd0f0e40dc1a3405384d603040db807704f609ac00d811d0515003e029807704f6003c1288d37063a1f74135400f80ee09ec135800f0fba0c72007c00f0372014c03b827b0d3a08bc29f83790176309430d80d680a7014c13b800506b601dc13d800f03721a8c972832a80a701dc13d827706260de40e9402d80ee05ba007c289001e09ac03b827b003606844668787206e0d1c00d81a100ee09ec156832d0fc209bc016827300e2014c69b80b901d20942029c1a10102014c195407180ee09ec038826c810301dc13d81af04ed01c6331807080ef09ac065816701ea) (ReplayFast.packedGroup 6 0xb4c80a40b985d606547fd40b5817202d497e8141028503ae056910a816b02e40af801f037a082405a81a9028613a40a084b70fbe22bc63140b5817202d40af80eb0b5e176a075c20923f606f42e8836f03c6050409f812b07fa06f425a84b7050648cc02290da817304e40a140b5825a050a055cb3311e2020609289b3035a26da019c90711f624240198900808b06040aa9066805b0224489401f822605ec0de8209003e18fc0d48503005a1a6c368865d008a242447d94f112150116022801f022618fc01686d1041206f432e81a903ae1d3c281817b0bda02ac521840d01021ca43d5842081571a6c18d86e910021cac0408a1f29e22912040c07f081a1174075402d837a007c0d48503008a075c9a5863f028a02d40618209022605a40bd85ed02060a0c0168081140a453405c80ab133502e622e8b7e81570f8c4fc408192be2574488896112b200ce1988032805b01140a2801f2696044c10480b50186040c141863f095200b45f6810e805b08240bd8045028a007c9a58113016a030c09f81030506050c2dd81bd035213b427584e903ae18fc03f8169095200b404086a90d5e04c42e48817016e0ca4121882d043e02ec05c80ab02c219943318137018e2fba055c05303ba02aa040c283273a020405cc0af00a6270a040c2830172198c0408053057626da05cc19901720202016c02d015e19948a6866308ba2f5a00fc045027e007c1dc8142833306645d282bb172d066615882ad177d04ce4928a6715aa2b5c60d8ac8803f01140a280b5022612a400f410f810212547bc41038b22426a061c47b046500b601682cb06ad02d602281bd0086164c0e681a8808b044c0de8133016a030c0918045021e06e423d802b0852040c8d8410fa9be4a941f9802b0451030e0de863f02be075c06140b58266164c0898169037a02d431f83e903ae057c006823726fe48cc1d4812b025a435c994812904c5040e0de800b07e612cc11640b583ca04cc2c98209022605a40bd81bd02be06a400681d7048e4dfc91983a9029a4ca4087812d016a2ccc0818125121a24bc49a8933125219841874103801a048c05a8b33037a06a428181d7075608242f68a95033226dc198883f02062be20ccc0b5166606620f2c133022606f40eb815f0352537c12385d9160a2602099c1bd041a075c31f8169026651c46058bca826706f410681d711fe18fc08980710ba20ff409985c90d52129c2e988f08333249c49982b5125104ce05b894a822705ec0de814b028e050410481ef0496094408985890c7e007410981432136464c0cc85c9016e04cc05b9470833306f410986a9264e196416d8323050a0804a388133929623fa089c14b03de092c0de820d0246164c1d981e3022604cc2488e970331044e0a581ef049608342c981e302460944104814702d205ec0de82570592129c12980b7264e18648858cb50f4617842f1831903ca2a741d493290472090c08942639ce623c2129c5c906461a94129945903ca0dda12bc14b03de092c106859303c60944104817b05b61aa42e483850652178c65a829684a3052c0f7816902f6239416882d70bb21d3c96484a7049d037e1d381c501ba037c6ae8d51037e354a127c69b0556064c00b836b132907be0a581ef02be08340de81d729bd044e739811311e107be0a581bd0c7e18c40af81d703de01c20c9c6cd11e20eb409140a39eda028c6f64137826e025c3328192849716bca0c4247809a43420bfc24705c605fa123cfd505a63f7a055ce331c31003e055800e805300a4007415782ae003a07bc0f7001d02d605a800e8483556400741438286003a04ac095001d02f605e800e84770e8c007416382c6003a11bc5cd001d0216042800e846b09d40074233a15a003a117c38f001d01ee03d800e836706cc007417582ea003a10cd099001d085e785800e842b1614007421388da003a006c00d001d073e0e7800e841f10c400742098b06003a102c6e1001d007600e800e81a7034c00741ff919e003a0f9c88f001d07ae382800e83cf38f400741e5aa86003a0edd547001d075e72a800e83a74a5400741cda28e003a0e3d161001d07063e4800e837b14d400741b98a22003a0dbc537001d06be29c800e82d305a400741ab88e2003a0d4c54d001d06962a5800e8343145400741818a26003a0bfc2671fa505b616781951b21057e2bf800e82b7003c2888afa82a342f49cb406980d244ea09dc401027504a67a588b90376071c6c24113841a442c7a440f5a3b2206c10640f381ce121a063c1f3267102ae24185cc815302ac741404b80960a02040cfdb1fe20d1476e407d84fa025c041923708964532029c1510432085a020cf4b1f963b3c2078fae805b40940ca90068027014c007802d00821a8c0969559084a225c35890ab015242cc181801300fa108c015818080fb225caa184250a6a00ac04040538d5e010435486a3001e05a429a816d00a6031c0a2925d0d6239541bd811300fa408c169901280fb02bc0b08b6f01720c5433181a880a704b402980f500fa033c07983f329ed03d6029802d01ea01f406740f5a17e0694079407d8d6242ca029c02d00821a8c096800900a6051ca6186b100fa03f40678e912156236a03ec24f29ee03cc85588b100f9014e004802d00821a8c1a68053025244a423886430c7a22f41038eb101e6)) (q (ReplayFast.packedGroup 6 0x39c3bf85710ca2426c17082090d65026671c86c11c69021e0ef88250855020e0d5808303cd00660bd80430296006415987e70da1006604c925d02ea075c0218cf525be47640438145001a085433581d719ea05d401081af03020814364822701620064146824d0139006600292e5030e093400c816e816306bc47d8759049a049a056c47d0ca2085204cc043053e23841d286790315001e0038fea812735cc0ca8d74811f0684460408b840e171c09e406f8c72003c034c0f10485015e5e881bd00d2073c00580092166015c2ac83a10926083a036c5bb24f201a48598009039d01a6060870880cf284c0d0825480cb01941858307203101966d882e31b69018e0dc8181246901860b68fb70346365a02ac317062223fa029c03b0071011e0c0843b09e206a201dc1d7012a13c4aaa821880730424065403782f60082014c349088e0e34086400f870a169c0494007958e0b9a001c92715be29a456c8c1b15b90006001813f058a090400383f5001e205c00f803b000200e40148237090213ec27c82b302960514254804706ca4e9c15282890d460764a428283006e3d8c75a8f690d8e039201bc0531dd6407412d803680a71b1c20781c91dda097456940479f2e3afc79e86c7223a431c19b403ba21648cc05680f6800f000401c8029000604fc16282410566010c0a28013244e1f9c1b28f3d1f323c447cb8ebf039215a2000c0390052000c09f82c504820acc021814b028a05a42548001000e014c96f92270fce0a0c1758e671e7e3e8412d848f0255001e7508ec300ca03841754001807204fc00182c5046e120427d84f904820acc00780430296051425488a900da0d949d382a5011a009414486a303b2023ca428283000e1b1c2d183370f764484190800100ca011c2078f090af200ea023ce9f00aa3aba003c4a9000e3bdc75b86c504ba02f40234007800e3c1c7b9806501da1b140c8400784b6001c79980378d8a123c5c2400780ca03b48d28171006e001a01cc13f00060b140308029000604fc16282410566052c00983651f0e0bac7c54029827e000c16282410566052c01c802900a60bac7f94053827e000c1628060805300e42d58067027e000c162823709ce090415981450952014c1fa8321003e1e943d4908f21761d5c19b86bf0d8a1b1c031828f0faa46940dd8ecd1dee3adc0bb955f0051018e162824105663ccc2cb80bd2135014e01c8003027e0b1412082b30086052c0a281690952004c17592df244e1f9c14180531d563c1c799825b03760462029c28303360a3c03181bb00a6080c75b4063851e459c4938a69017e390a01cc003027e0b1412082b30086052c0a28169095200e4031801325be489c3f3828300d201bc7758f63203a06ec2b4406f851e070c8b5892714d202fc72040699d4e3c9c7828f2b0386060a031c039000604fc16282410566003c0a284a907ea205c00f80631e4e3ca436385a5038615dc0a8833680c7023c1fa8173046e139c12082b30952018c14780691dd603b48d281910e6a1b14383901d006e05dc01480eb1ec501a63638f0303d20cda01cc13f00060b1412080430702052c0a28ed31e32036c01c806187ea050a01dc48f0d82047419c4039a44e1f9c7a78fe3037e15a201ac4e9035100c60de81a88007000c92e80e8800703a4037813f029605140b4817b09520fc404583ef003e000c01880391daa3b6420a80351c7e018404c811f03c23b5c2bd841503f23acc8fb803b0f321e7c3f587110bba061476d915f1cc101860e38dd301ba23fa01ac06901aa071c6e988ff023e08f4215816b010500c6001814b1fb9000e07483ef003e0e2c04583f1027e05140b484a9000600d480783b100de12a436383370f7a1eec3978747208e1ccc88e80311eba3c8c0768f031f26435c44982892022469412f848f000203ea018c57709521b1c19b87bd0e8e44743e087e50f761ccc1f7831f067a070c2aa85a100c23cec7878f951efa03b49a18e6300ba0454062815d006237d40fc809880c301bc25490d7051201846468f2522be3c52030c0611cde38ec7dc4061836a150c74540359dca3a9477386c70aee067419b8ebd0f821f9419e85a11d92150c774400381d20fbc00f838b01160fc41d8806f028a04fc0b484a90072040c363857b066e1ef43e090910fca4884089811b00060cbc03088a11eda224c760400389521b1c19b87c10fca48843de87e90002000c01a80b11d523b048b68190816315ec20a833d0aa616842fb81e1013237746e7915f1ba1026605880b70132085a08dc4a9066e1ef4848857b1de23b1475c8ead18a2435c4498ddb05123bec034848b1c8a0cbc02e80030321044e0e4831e82070514254813f07e2022c1f7801f1df200e6246834500720ce43de90910e5e0cbc2ba85870b023cc40898f6e81d303a408180e707f5044e8db8259032d040e09f80e9046e139c0de83f9035103a609f8237090213dc27381450186052c0b4817b037a004c1b281130b5e06a431e86430c6e040c34d80050baa1b2441c80f10bd6492c1bf8f4b01d2046c1a181bb0265040e11b84e7037a06a42d7836f0bb600bc2c589a3152a558205cc103059602e2081c10305c6099c7fe410382064012089c11305a6065480f413182260b4c7778369203d04ae4d180bf12b9044e80182eb201d043e0ab88fa8207) (q (ReplayFast.packedGroup 6 0x234a91801b043a08f4327401b801e000c00080b900c61e5c184825480274b943ac400f801600f4001800f29ee014c005803d0025003e005803d001e004e45e808c801f002c004800103fe0514056804e8017000c03240098006002c004955500c9002e45e88df00720c1409140098006025400c8064800700045f38001000622f41db40038c1e00048ef953b0c8900060de81d7003e003c0128009001e004c005817b003600040158027010e09f2000c00b02be05a400f800f219600040de86d90aae00bc0418c710e02000c02b82f905de0a6412081412a61006e0af8169005201cc00d88ee805305ec007802b001604f447f8169002623bc013875f021e23e2013c00f001602dc0af847b003e000400981bd03ce00b40014009800200a400580970011002e0dc815f08f6007c00790cb0002004c0de82b70016085410781390ab212f402c90b300da22f417a8294801706f423d81b9056e057c8658aa30b2e02140d8800b052a0bd417b887d031e06ca004c02902be05a400080b703ce000c0048027005e26a2013c01f001e2a8c23d8001002606f401680590282009a004c01f001e2a8c23d8001002606f407c8009005b2a8c042800b28b2158c2dd85af0822124c61c82eb187d002600f80010aae0a62001c17b08f606e400f800f0002004c10a820f24ae0a442ae85590c8e1ad403982428003003c0ba8003005a06e4452847b000200c400480c301b204ec08390ab02b607ea018c00502ea175444a820e8013003c0ba802d0012432c6398030801311ec004808507320e92018c02d0002000c007801304821a7c0b18141208207ea016c1750053003c00f8025853e43c4067800f02ea2e4c00fc00f003e000407e401f8002007c0078643033d007e007800100e1000e0028175001e000c000817b0272009403c801f0372229423d88950941007e0de86950baa05d4007801f00520622012c3bd019d000e0008175004a007c0014025804a05340028175001e06e445282351546225407e4003804a05ec0b4814d037a1a540ba869b001e004c1f380030baa00a40e881890c6e173c3a684a7050e22f4a6182bd005a0d540b3402da79204a434882931b8900a62e78643006a01ba001c00502ea1a6c0de86d1041a018409d869f0962552491581a50c7642cc59988bd2986048413c87f30bd20a5414980030492355c73d8092804b05a4012401f801e007ca6f863d0c820182012c6cd001e05d407e802b028e033c0f981cf00ae48d49948c26801f06f40bd80e7001e05a400081410496057c0eb8143076600942ec84050d460914919824e804b039c01884e902f6057c000824b02d2007c012803f00520d9c03986a501aa1d6401680490bae0112024c0e702f6083404e938b144d00fe0bd8169133a00a6073820902d2003c0af8025007e01cc01482ab134626ac4d68333299e26a201fc00f004a039c0a3815f055605a401f89a301aa039c10480310a060b743c487fb009207d466281868093391c2478bf3135500fe007802500530aac0b54025804a1a6c0bd80e702be08240b486af005100b6073864f0c96175c217402582f6039c007815f055605a4104802d05a2242c47d8333004a2ea44d14025867e0092016c00f0002039c01681750bb210149198192805b039c104817b02d200a648080330051003e0de81d7001d00a648f8915005a2472012c907084e2402007c0e702f600940af800102d2082400f800f005200fc47889b7132a271c60d89c4807f175c2ec80e7041201cc01880d509d201144e18bcb125e249c4948089126900a60738025000200a41fe83b3001e02442eb801f02f600fc01884e90ba60116039863904864cdc3ef403f81ce000401483fd0766003c0488045007e174c11e8488807f039c012800100520ff41d9800f012201140b4817b06aa17442eb80e70062174c27484ed0c72090c07882ed225207c40fb922e801f039c000802907fa0ecc0bd80250ba2175c00f80310d5213a400790ed007e174c31c8068807f0094073800100520ff41d985d1003e17640af86a90bae00c4274800f21da05a406a8209025a12dc357803f016e03c431c8bcb0c2500fe0a6803f279203d430a8698807f236c01f404581ce000401483fd076605ec01285d902be17442eb81690412007c005932900920a040258407020a1a2c02286a9006213a400790ed05da00fe0808e9d1ef23cd471c902b1b7a404c02e803e808b1764073809105da0204022404981ce000401484bb07f9011647f8933124e24a415a80a4805300942eb80e702f617640af800102d20fa41d49233016a0024024804d07e604b4048820926520bb4345822f11e20494051849500d5009600080e702462c140738001041a00a40068024805305d464f8d64804b0004073820d009a048c1d9941902d2007c0de817b005206041c981e3008a0094068869902a610d411580f5012202aa014c00101ce08340af809d009a50641d4855b01521abc014807d0c5e088c073801f0c9d01f6357800101ce08340af923302460ecca0c81690412007c32490ed047a088405b80b114ae311c05e8099022201f47bb86c11ee102f61da80bf135102c605b8169052602645888a7315ee1d8449940298d5e007c014827e81530004073820d02be48cc04e816914fa01cc54d80d5166602a44e1409d8b2e) (ReplayFast.packedGroup 5 0x44001800b036e007407381eb09862932008c00b00320044004852d029e1b4c00181b7003a01cc0ff817b000e287c4f2801b1441004600480190006002c0db801d00e6001c18a801f0022130c4f5401f80120064296814f0da6000c00581b7003a01cc0ff8007148227c4525801ba7b64f5200cc003001606dc00e807302d2268c0e089a9198a201438c90e11331002e005816902f626740bd8a2b00124fbc003400b8016002400381d302d201dc09e816f0fba26b2005c0090032002c959881325ca1c643bd400b80160c5452f400b8016002400380bf0ec90066530800b0012001c4e382bf02d5002e0048169108605bc4d64009800200da003c0091212002c97280070016006448580030a5a4d64990801b036e0074004817b0065006e039869d019100660b488ee800f05a400583150012000c0bd873d206e1fec3c38007124224340db8073003a243c61b81ed0d3a244a003c52d029e40dc3c3874500160c54369800711fe000c4858cf9036e01cc00e894d003224bc077869d13110066497894d03da25a2007c0a71ac9001e0bd88fb03fe242c0078007000623c400d82d700b62404286801880370c5438589068033000c16b81491ac9003e0048908800f07fc485816911de002c00180070722039c47b88f1001e0ae416a88f90ca6076a007c1ff02f609c2005c17b11f5001e00180090002039c00385d90046052c4728405237a47640c64007800e241a004c00302f6039c00281eb00121f2c138400982fa001e26189008007000c00080070c7a019c001800703560024321863d21964874000953b03aa022a004c0070002000ca9d86430215001e00080030356001c8b98bd101f9001e0008037019e001c0a283090261001e00480cf000e000400181ab008608441d2400982d200240038003019a18ec0db80d700a200bc067814b152a05e2004c003005e06dc0b480cf000e06ac000804321960e942cb813f028a052c004863b06e5002614188791e964e3414480410136098454840078002001c93c80ce800f052c00181ab0da2001c0219292800f00048b986bf028a04c2001c0010006001c00c800922e602e2004c003000e00640009201007604fc0bd802100aa2112003c001000e54ec0324007800249e40914003800249e4001814b00c9000e0bd800700060024023805480130024003800b05960b8c80f400b98de00240058122800f001c004c00124f1001e0038009001716bc8c8400980020084091813f1089001e00082a3017200e40bf81450b5e176c2c7858b011e4bf47b684a306be001c4d980af057e2dba001c00f0006002c05c8169270a089c01e87970012)))) (q (q (ReplayFast.packedGroup 4 0x5ec004800701ce000411e85a70c8a4c5c35e8723069208e405d813d003626843fa899c8037006c19892e51a1a1174522401b945610ac063400d8016000c0738d650b2e176400c8681039a06a428f84f10476239409f809f238e003c006800502d205ec00483910462535c40b801b034e169c322937f105a02ec00f801d1339007e97280ff0416271a00ec14f0da628ac4db8a2114164ce444084790a1a045c3a28444803701d412140198016000c07385d91aca165c8e3800f02d205ec0048007000246f41f585bb077a4ec4851814d0476005464f84970d7a1e545998011932a26c44e383ff136d003e00c80110006002c2ec800502f6039c0008a290662271400d90370f0e0df40078a0680370024003817b0016001451493f90021003e09782d7001d0066008800300161764002816902f6002400380e7000206040ff81d709e2056400d801901e610fc3229343003a08f40fc813501664d6c3a0872b01c601fc472807b038a271200ec003001617640bd80e70002548c7ad88e50296090c8e385a68033002c001800102b217ec2be860f002200140bd80188037000c000800b02b2075c008800502f6039c05093e50bf6183c2be80199452216450c8077206e1e1c3d089c48023002c00281691355002e008800301ce002c0f58a5f0012) (ReplayFast.packedGroup 3 0x2b6416a8ac880374b944e3401980160024003800301ce03cc21b8e728027002c16880030296039c000880e801b0034008c00b000a000c0a585d901ce00040b2400d8016001416b800301ce0b440bd83a9047e034a002c00300161764002817b01ce00046b291c70b2e027c00c88e50d020e2c11d81cd035213c42798011001a150c9d3821b182a4654322823d0ca6430419440118b2e073490488c7237210fc860400d8016000c0738d650b2e176400c8681039a06a428f823b11ca04fc03f809f238e003c0b4817b0012001c000800d0036035402f801300220b04105401380260a3200dc00f0006002c2ec800502d2)) (q (ReplayFast.packedGroup 2 0x26dc348831503960d642948787206e1ec49ad946b14dd0036001800502960034073800b11ca0004008823b002615948df8019214600540e681a909ea13cc27882d705a20aac2ec94b3003610fc322952303fa08948bf401ba3b2000c073800b11ca129c00785d902d205ec0048007086e037c00d8a6b15ca) (q (ReplayFast.packedGroup 1 0x176407380011852003c001800b0bb205a40bd8009000e039c00080050556052c16882d711ca129c8ec800d0aba15641c985930c8a1af430d8073002e) (ReplayFast.packedGroup 0 0x30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31920 : (runProg 6 (evenMask 217) (s31920,get4 s31920 0) p31920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h78 h80 h84 h103 h108 h120 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s31920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,Z7738,(R u1 Z3 1)⟩,⟨Z1140,(R (R Z5121 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z5966,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R Z6973 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z160,(R (R Z4182 u14 14) u78 78),Z160,Z160⟩,⟨Z1356,Z5229,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6210,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7123,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4761 u14 14) u72 72) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),(R Z5402 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6520,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),Z7309,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z896,(R Z4869 u72 72),Z896,Z896⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3595,(R Z7570 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3988 u72 72) u84 84),(R (R Z7790 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1180,(R (R Z5141 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨(R u120 Z2815 120),Z6995,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z247,(R Z4278 u84 84),Z247,Z247⟩,⟨(R u123 Z1401 123),Z5265,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2185 u108 108),Z6272,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u123 Z3034 123),Z7175,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4783 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),Z5453,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,Z7356,Z3355,Z3355⟩⟩,⟨⟨Z943,(R (R Z5064 u14 14) u78 78),Z943,Z943⟩,⟨Z1759,Z5699,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z6834,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3642,Z7620,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4130 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1242 120),(R (R Z5162 u14 14) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u120 Z2882 120),Z7044,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4422,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1436 u12 12),(R Z5333 u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u44 Z2244 44),Z6412,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3066 44),Z7219,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4810 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1580 93),Z5531,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3464,Z7498,Z3464,Z3464⟩⟩,⟨⟨Z997,(R (R (R Z5083 u14 14) u78 78) u84 84),Z997,Z997⟩,⟨Z1819,Z5754,Z1819,Z1819⟩,⟨Z2628,Z6887,Z2628,Z2628⟩,⟨Z3730,(R Z7655 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4154 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,(R (R Z5191 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u39 Z2037 39),Z6146,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2958,Z7096,Z2958,Z2958⟩⟩,⟨⟨Z366,Z4565,Z366,Z366⟩,⟨(R u29 Z1471 29),(R Z5363 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R Z6472 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),Z7248,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4836 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5578,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6735,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,(R (R Z7530 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z1095,(R (R Z5102 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u44 Z1836 44),Z5810,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2713 113),Z6924,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3795,Z7699,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R (R Z7747 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1145,(R (R Z5126 u14 14) u78 78),Z1145,Z1145⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5980,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2773 120),(R Z6978 u24 24),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4187 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R u44 Z2140 44),Z6224,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,Z7131,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),(R Z5409 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,Z7317,Z3320,Z3320⟩⟩,⟨⟨Z926,(R Z4886 u72 72),Z926,Z926⟩,⟨Z1733,Z5644,Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z6810,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7580,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u72 72),(R (R Z7814 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1186,(R (R Z5146 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1956,(R (R Z6028 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u120 Z2822 120),Z7003,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z263,(R Z4290 u84 84),Z263,Z263⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u123 Z3041 123),Z7180,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4788 u72 72) u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u78 78),Z5475,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6608,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3393,Z7365,Z3393,Z3393⟩⟩,⟨⟨Z962,(R (R Z5070 u14 14) u78 78),Z962,Z962⟩,⟨Z1763,Z5710,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3651,(R Z7635 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4135 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1984 39),(R (R Z6100 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2889 120),Z7054,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4452,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u76 Z1442 76),(R Z5341 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2250 44),Z6432,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u123 Z3080 123),(R Z7228 u24 24),(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4814 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1590 93),Z5542,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z6692,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3493,(R Z7506 u24 24),Z3493,Z3493⟩⟩,⟨⟨Z1004,(R (R Z5088 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u44 Z1823 44),Z5768,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2652,Z6892,Z2652,Z2652⟩,⟨Z3741,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4163 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,(R Z5196 u84 84),Z1335,Z1335⟩,⟨Z2045,(R (R Z6166 u64 64) u128 128),Z2045,Z2045⟩,⟨Z2973,Z7102,Z2973,Z2973⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4652,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1475 29),(R Z5375 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7253,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4842 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1644 80),Z5593,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),Z6740,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,Z7536,Z3542,Z3542⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5844,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z6948,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3811,Z7707,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,Z7760,(R u65 Z23 65)⟩,⟨Z1167,(R (R Z5131 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5990,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z6984,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z4232,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨Z2998,(R (R Z7144 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z524,(R Z4771 u72 72),Z524,Z524⟩,⟨(R u29 Z1501 29),(R Z5416 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6552,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u84 84),(R Z4902 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z5652,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6819 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7591,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4028 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1196,(R (R Z5151 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1965,Z6052,Z1965,Z1965⟩,⟨(R u120 Z2867 120),Z7023,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4302 u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1417,Z5302,Z1417,Z1417⟩,⟨(R u123 Z2229 123),Z6368,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3045 123),Z7202,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z554,(R (R Z4794 u72 72) u84 84),Z554,Z554⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6626 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3417,Z7383,Z3417,Z3417⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z5720,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4142 u14 14) u78 78),Z87,Z87⟩,⟨(R u93 Z1286 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1999 39),Z6115,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7084,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4470,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u76 Z1449 76),(R Z5347 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2259 44),(R (R Z6448 u64 64) u128 128),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4823 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),Z5556,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z6717,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3500,Z7516,Z3500,Z3500⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5786,Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R Z6905 u24 24),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3761,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4168 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1344,(R Z5203 u84 84),Z1344,Z1344⟩,⟨(R u120 Z2070 120),Z6182,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2979,(R Z7109 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),(R Z5381 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),Z7267,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4850 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6758,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7553,Z3572,Z3572⟩⟩,⟨⟨Z1122,(R (R Z5112 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1854,Z5866,Z1854,Z1854⟩,⟨Z2743,(R Z6959 u24 24),Z2743,Z2743⟩,⟨Z3854,Z7720,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3979 u14 14) u72 72) u78 78),(R (R Z7775 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1173 u24 24),(R (R Z5136 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨Z2785,Z6989,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R Z4267 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u123 Z1393 123),Z5251,(R u123 Z1393 123),(R u123 Z1393 123)⟩,⟨Z2180,Z6256,Z2180,Z2180⟩,⟨(R u123 Z3030 123),(R (R Z7162 u64 64) u128 128),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4775 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6572,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨Z934,(R (R Z5059 u14 14) u78 78),Z934,Z934⟩,⟨Z1753,Z5669,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R Z6826 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7602,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4123 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R (R Z5156 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1971,Z6066,Z1971,Z1971⟩,⟨(R u120 Z2873 120),(R (R Z7035 u64 64) u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4370,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1424,Z5310,Z1424,Z1424⟩,⟨Z2233,(R Z6404 u24 24),Z2233,Z2233⟩,⟨(R u123 Z3049 123),Z7210,(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4799 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1566 29),Z5521,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z6660,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨Z988,(R (R (R Z5078 u14 14) u78 78) u84 84),Z988,Z988⟩,⟨(R Z1814 u103 103),Z5742,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,(R Z7648 u24 24),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4147 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R (R Z5184 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u39 Z2031 39),Z6128,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7091,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R Z352 u103 103),Z4510,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u76 Z1458 76),(R Z5352 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6459 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7243,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4827 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5570,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z6721,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),Z5801,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2671 120),Z6911,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3765,Z7692,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4172 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1352,Z5216,Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R (R Z4756 u14 14) u72 72) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1489 93),(R Z5388 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6510,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5614,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3582,(R (R Z7565 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z1133,(R (R Z5116 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨(R u120 Z2762 120),Z6965,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3873,(R (R Z7731 u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R (R Z7740 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1142,(R (R Z5122 u14 14) u78 78),Z1142,Z1142⟩,⟨(R Z1869 u108 108),Z5968,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,(R Z6974 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4183 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z7125,Z2991,Z2991⟩⟩,⟨⟨Z495,(R (R (R Z4762 u14 14) u72 72) u78 78),Z495,Z495⟩,⟨(R u93 Z1494 93),(R Z5403 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6524,Z2329,Z2329⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩,⟨⟨Z905,(R Z4873 u72 72),Z905,Z905⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R Z7572 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u72 72),(R (R Z7795 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1181,(R (R Z5142 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1951,Z6018,Z1951,Z1951⟩,⟨(R u120 Z2817 120),Z6996,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z250,(R Z4280 u84 84),Z250,Z250⟩,⟨(R u123 Z1402 123),Z5274,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R Z2186 u108 108),Z6280,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u123 Z3035 123),(R Z7176 u24 24),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4785 u72 72) u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6592,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3357,Z7357,Z3357,Z3357⟩⟩,⟨⟨Z954,(R (R Z5066 u14 14) u78 78),Z954,Z954⟩,⟨Z1760,Z5701,Z1760,Z1760⟩,⟨(R u49 Z2578 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R (R Z7622 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4131 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5163 u14 14) u78 78),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u120 Z2885 120),Z7047,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z314,Z4426,Z314,Z314⟩,⟨(R Z1437 u12 12),(R Z5335 u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2245 44),Z6416,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3067,Z7221,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z599 76),(R Z4811 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1581 93),Z5532,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u44 Z2440 44),Z6680,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3465,(R (R Z7500 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z998,(R (R (R Z5085 u14 14) u78 78) u84 84),Z998,Z998⟩,⟨(R u44 Z1820 44),Z5755,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2649 u56 56),Z6888,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3732,(R Z7657 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4155 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,(R (R Z5192 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u39 Z2039 39),Z6148,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2959,Z7097,Z2959,Z2959⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4586,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R Z5368 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z6476 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z7249,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4837 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5579,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6736 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,Z7533,Z3536,Z3536⟩⟩,⟨⟨Z1102,(R (R Z5103 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1837,Z5815,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6928,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3797,Z7702,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z7754,(R u65 Z20 65)⟩,⟨Z1146,(R (R Z5127 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5984 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4188 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1362,Z5235,Z1362,Z1362⟩,⟨(R u44 Z2150 44),(R (R Z6232 u64 64) u128 128),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,Z7133,Z2995,Z2995⟩⟩,⟨⟨Z505,(R (R (R Z4767 u14 14) u72 72) u78 78),Z505,Z505⟩,⟨(R u93 Z1498 93),(R Z5410 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6540,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,(R (R Z7319 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z927,(R Z4887 u72 72),Z927,Z927⟩,⟨Z1734,Z5645,Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,Z7582,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4004 u72 72),(R (R Z7816 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1190,(R (R Z5147 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2828,(R (R Z7008 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z266,(R Z4292 u84 84),Z266,Z266⟩,⟨Z1413,Z5295,Z1413,Z1413⟩,⟨(R u44 Z2191 44),Z6358,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u123 Z3042 123),Z7182,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4789 u72 72) u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6612,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3395,Z7367,Z3395,Z3395⟩⟩,⟨⟨Z979,(R (R Z5071 u14 14) u78 78),Z979,Z979⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R Z7637 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4136 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1987 39),Z6108,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7056 u24 24),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z340,Z4458,Z340,Z340⟩,⟨Z1443,(R Z5342 u84 84),Z1443,Z1443⟩,⟨(R u44 Z2253 44),Z6436,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u123 Z3082 123),(R Z7229 u24 24),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4816 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1591 93),Z5546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),(R (R Z6700 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3495,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1005,(R (R Z5089 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨(R Z2653 u56 56),Z6895,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3756,(R Z7675 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4164 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,(R Z5197 u84 84),Z1337,Z1337⟩,⟨Z2048,(R (R Z6168 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2975,(R (R Z7106 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4698,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z5376 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z7259,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z813 80),(R Z4846 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1646 80),Z5598,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),Z6742,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,(R (R Z7538 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z5108 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,Z5845,Z1848,Z1848⟩,⟨Z2731,Z6950,Z2731,Z2731⟩,⟨Z3813,Z7709,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R (R Z7767 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),(R (R Z5132 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨Z2778,Z6986,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z201 1),Z4252,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1382 u59 59),Z5245,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2170,(R Z6248 u24 24),Z2170,Z2170⟩,⟨(R u123 Z3026 123),Z7146,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z531,(R Z4772 u72 72),Z531,Z531⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6556,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R Z7332 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R Z931 u84 84),(R Z4903 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z5653,Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z6820 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z7592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4032 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,(R (R Z5152 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1967,(R Z6056 u24 24),Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z7024,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4310 u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1418,Z5304,Z1418,Z1418⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R u123 Z3046 123),Z7204,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨Z556,(R (R Z4796 u72 72) u84 84),Z556,Z556⟩,⟨(R u29 Z1557 29),Z5500,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,Z7385,Z3422,Z3422⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z5733,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3682,(R Z7643 u24 24),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4143 u14 14) u78 78),Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2001 39),Z6120,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4474,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1451 76),(R Z5349 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6452 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7239,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4824 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z5566,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),Z6718,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,Z7517,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1829 44),Z5787,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2662,Z6906,Z2662,Z2662⟩,⟨Z3762,Z7688,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4169 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,(R Z5205 u84 84),Z1347,Z1347⟩,⟨(R u120 Z2073 120),Z6184,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2983,(R Z7110 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z455,(R (R (R Z4753 u14 14) u72 72) u78 78),Z455,Z455⟩,⟨(R u93 Z1486 93),(R Z5383 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),Z7269,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4852 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6769,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,Z7554,Z3575,Z3575⟩⟩,⟨⟨Z1124,(R (R Z5113 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1856,Z5868,Z1856,Z1856⟩,⟨Z2752,Z6960,Z2752,Z2752⟩,⟨Z3861,(R (R Z7722 u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3980 u14 14) u72 72) u78 78),Z7782,(R u65 Z28 65)⟩,⟨Z1175,(R (R Z5137 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨Z2787,(R (R Z6991 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2182,Z6260,Z2182,Z2182⟩,⟨(R u123 Z3031 123),(R (R Z7169 u64 64) u128 128),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4777 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩,⟨⟨Z936,(R (R Z5060 u14 14) u78 78),Z936,Z936⟩,⟨Z1754,Z5673,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,(R (R Z7604 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4124 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,(R (R Z5158 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1972,Z6068,Z1972,Z1972⟩,⟨(R u120 Z2876 120),Z7039,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1426,Z5311,Z1426,Z1426⟩,⟨(R u123 Z2235 123),Z6406,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 Z3050 123),Z7216,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4801 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1567 29),Z5522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6662,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,Z7491,Z3460,Z3460⟩⟩,⟨⟨Z991,(R (R (R Z5079 u14 14) u78 78) u84 84),Z991,Z991⟩,⟨Z1815,Z5744,Z1815,Z1815⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z6880 u64 64) u128 128),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3725,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4148 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,(R (R Z5185 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z6132,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),Z7092,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z354,Z4550,Z354,Z354⟩,⟨(R Z1461 u84 84),(R Z5358 u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2297 45),(R Z6460 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7244,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4828 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5571,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6723,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,Z7525,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z5806,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2678 u84 84),Z6912,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3773,Z7694,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4178 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2987,Z7118,Z2987,Z2987⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4757 u14 14) u72 72) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5397 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6512,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7284,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6794 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R Z7567 u24 24),Z3585,Z3585⟩⟩,⟨⟨Z1134,(R (R Z5117 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z5960,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2763 120),(R (R Z6970 u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3874,Z7733,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z7742,(R u1 Z9 1)⟩,⟨Z1143,(R (R Z5124 u14 14) u78 78),Z1143,Z1143⟩,⟨(R Z1870 u108 108),Z5974,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2771 120),(R Z6976 u24 24),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z164,(R (R Z4184 u14 14) u78 78),Z164,Z164⟩,⟨Z1358,Z5232,Z1358,Z1358⟩,⟨Z2133,Z6216,Z2133,Z2133⟩,⟨Z2992,(R (R Z7127 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),(R Z5406 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7311,Z3318,Z3318⟩⟩,⟨⟨Z906,(R Z4874 u72 72),Z906,Z906⟩,⟨Z1729,Z5635,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z6806 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u72 72),Z7805,(R u65 Z34 65)⟩,⟨Z1183,(R (R Z5143 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1953,Z6020,Z1953,Z1953⟩,⟨(R u120 Z2818 120),Z6997,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z257,(R Z4285 u84 84),Z257,Z257⟩,⟨(R u123 Z1404 123),Z5276,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2187,Z6284,Z2187,Z2187⟩,⟨(R u123 Z3037 123),Z7178,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4786 u72 72) u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z7358,Z3359,Z3359⟩⟩,⟨⟨Z959,(R (R Z5067 u14 14) u78 78),Z959,Z959⟩,⟨Z1761,Z5705,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3647,(R Z7633 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4132 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R (R Z5164 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u39 Z1980 39),Z6092,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7048,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u39 Z315 39),Z4430,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1438 u12 12),(R Z5339 u84 84),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2247 44),Z6426,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3068 44),Z7222,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4812 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u44 Z2446 44),(R (R Z6686 u64 64) u128 128),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3467,(R Z7501 u24 24),Z3467,Z3467⟩⟩,⟨⟨Z999,(R (R (R Z5086 u14 14) u78 78) u84 84),Z999,Z999⟩,⟨Z1821,Z5758,Z1821,Z1821⟩,⟨(R Z2650 u56 56),(R Z6889 u24 24),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3733,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4156 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,(R Z5194 u84 84),Z1329,Z1329⟩,⟨Z2041,Z6152,Z2041,Z2041⟩,⟨Z2962,Z7099,Z2962,Z2962⟩⟩,⟨⟨(R Z375 u16 16),Z4602,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5372 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z6480 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z7251,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z776,(R Z4839 u72 72),Z776,Z776⟩,⟨(R u80 Z1638 80),Z5588,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z6737,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,Z7534,Z3538,Z3538⟩⟩,⟨⟨Z1114,(R (R Z5104 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u44 Z1838 44),Z5816,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3799,(R (R Z7704 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7756,(R u65 Z21 65)⟩,⟨Z1147,(R (R Z5128 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5986,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z6982,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4198,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1366,Z5240,Z1366,Z1366⟩,⟨(R u44 Z2151 44),Z6238,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,Z7137,Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4768 u72 72) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1499 93),(R Z5411 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6546,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,Z7321,Z3324,Z3324⟩⟩,⟨⟨Z928,(R Z4888 u72 72),Z928,Z928⟩,⟨Z1735,Z5646,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,Z7585,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u72 72),(R (R Z7841 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1193,(R (R Z5148 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1962,Z6032,Z1962,Z1962⟩,⟨Z2831,Z7010,Z2831,Z2831⟩⟩,⟨⟨Z283,(R Z4294 u84 84),Z283,Z283⟩,⟨Z1414,Z5296,Z1414,Z1414⟩,⟨(R u44 Z2198 44),Z6362,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u123 Z3043 123),Z7183,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4790 u72 72) u84 84),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5489,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6616,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3397,(R (R Z7369 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z980,(R (R Z5072 u14 14) u78 78),Z980,Z980⟩,⟨(R u39 Z1770 39),Z5718,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R Z7638 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4138 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1266 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1996 39),Z6113,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7082,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z343,Z4462,Z343,Z343⟩,⟨(R u76 Z1445 76),(R Z5343 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2254 44),Z6438,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u123 Z3087 123),(R Z7232 u24 24),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4819 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1592 93),Z5550,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3496,Z7512,Z3496,Z3496⟩⟩,⟨⟨Z1009,(R (R Z5090 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u44 Z1826 44),Z5776,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2654 u56 56),(R (R Z6900 u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3758,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4166 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z5198 u84 84),Z1342,Z1342⟩,⟨Z2067,Z6172,Z2067,Z2067⟩,⟨Z2976,(R Z7107 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4700,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z5379 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6494,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),Z7262,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4848 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1649 80),Z5599,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2517 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R (R Z7545 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5109 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5851,Z1850,Z1850⟩,⟨Z2734,Z6956,Z2734,Z2734⟩,⟨Z3823,(R (R Z7711 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3977 u14 14) u72 72) u78 78),Z7770,(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),(R (R Z5133 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨Z2779,Z6987,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u59 59),Z5247,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2171,Z6250,Z2171,Z2171⟩,⟨(R u123 Z3028 123),(R (R Z7151 u64 64) u128 128),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4773 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6560,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R Z7333 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z5658,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z6821 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7593,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1198,(R (R Z5154 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1968,Z6060,Z1968,Z1968⟩,⟨(R u120 Z2870 120),(R (R Z7026 u64 64) u128 128),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4362,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1420,Z5305,Z1420,Z1420⟩,⟨(R u123 Z2231 123),Z6386,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3047 123),Z7206,(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨Z557,(R (R Z4797 u72 72) u84 84),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5501,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,(R (R Z7396 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1812 u103 103),Z5735,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z6862 u64 64) u128 128),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3684,(R Z7644 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4144 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2002 39),(R Z6124 u24 24),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4496,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1452,(R Z5350 u84 84),Z1452,Z1452⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6456 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7240,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4825 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,Z5567,Z1604,Z1604⟩,⟨(R u49 Z2498 49),(R Z6719 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3505,Z7519,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5799,Z1830,Z1830⟩,⟨(R u120 Z2665 120),Z6907,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3763,Z7689,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4170 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,(R Z5207 u84 84),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6188 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2984,(R Z7112 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z459,(R (R (R Z4754 u14 14) u72 72) u78 78),Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z5385 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R (R Z7271 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4856 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6773,Z2522,Z2522⟩,⟨Z3577,(R (R Z7556 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z1127,(R (R Z5114 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨Z2754,Z6961,Z2754,Z2754⟩,⟨Z3866,(R (R Z7726 u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3984 u72 72),Z7784,(R u65 Z29 65)⟩,⟨Z1177,(R (R Z5138 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R u39 Z2806 39),Z6992,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4274 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u123 Z1395 123),Z5255,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2183 u108 108),Z6264,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u123 Z3032 123),(R (R Z7171 u64 64) u128 128),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4781 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2381 u78 78),Z6580,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3351,(R (R Z7352 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z941,(R (R Z5062 u14 14) u78 78),Z941,Z941⟩,⟨Z1755,Z5675,Z1755,Z1755⟩,⟨Z2574,Z6831,Z2574,Z2574⟩,⟨Z3639,Z7606,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1231 120),(R (R Z5159 u14 14) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u120 Z2878 120),Z7040,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z308,Z4404,Z308,Z308⟩,⟨Z1428,(R Z5318 u84 84),Z1428,Z1428⟩,⟨(R Z2237 u108 108),Z6408,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u123 Z3051 123),Z7217,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4804 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1568 29),Z5525,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6664,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,Z7492,Z3462,Z3462⟩⟩,⟨⟨Z992,(R (R (R Z5081 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨(R Z1817 u103 103),Z5746,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z6882 u64 64) u128 128),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3726,(R Z7652 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4151 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,(R (R Z5186 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u39 Z2034 39),Z6136,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4553,Z357,Z357⟩,⟨(R u29 Z1468 29),(R Z5361 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z6464 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7245,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4831 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5574,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3530,Z7526,Z3530,Z3530⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5808,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6913,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3793,(R (R Z7696 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4179 u14 14) u78 78),Z139,Z139⟩,⟨Z1354,Z5223,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2988,Z7120,Z2988,Z2988⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z4758 u14 14) u72 72) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1491 93),(R Z5400 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6516,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z883,(R Z4865 u72 72),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6795,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z7568 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z1135,(R (R Z5118 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z1866 u108 108),Z5962,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2764 120),(R Z6971 u24 24),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3875,Z7735,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7745,(R u1 Z18 1)⟩,⟨Z1144,(R (R Z5125 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u120 Z2772 120),(R Z6977 u24 24),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4186 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1359,Z5233,Z1359,Z1359⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨Z2993,Z7128,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),(R Z5407 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z7314,Z3319,Z3319⟩⟩,⟨⟨Z907,(R Z4875 u72 72),Z907,Z907⟩,⟨Z1730,Z5637,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z6807,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7579,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,(R Z3998 u72 72),(R (R Z7807 u64 64) u128 128),Z35⟩,⟨Z1184,(R (R Z5145 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1954,(R (R Z6026 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u120 Z2820 120),(R (R Z7000 u64 64) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z259,(R Z4288 u84 84),Z259,Z259⟩,⟨(R u123 Z1406 123),Z5279,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2188 u108 108),(R (R Z6292 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u123 Z3038 123),Z7179,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4787 u72 72) u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1535 93),Z5468,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6606,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3392,Z7364,Z3392,Z3392⟩⟩,⟨⟨Z960,(R (R Z5068 u14 14) u78 78),Z960,Z960⟩,⟨Z1762,Z5708,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6840,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R Z7634 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4134 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),(R (R Z6098 u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7052 u64 64) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z317,Z4444,Z317,Z317⟩,⟨(R Z1439 u12 12),(R Z5340 u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2248 44),Z6428,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3072 44),(R Z7227 u24 24),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4813 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6688 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,(R Z7503 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z1003,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1003,Z1003⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨(R Z2651 u56 56),Z6890,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3735,(R Z7664 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4162 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,(R Z5195 u84 84),Z1330,Z1330⟩,⟨Z2043,Z6160,Z2043,Z2043⟩,⟨Z2965,Z7101,Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4604,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z5373 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6484 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z7252,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4840 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1640 80),Z5591,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z6738,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,Z7535,Z3540,Z3540⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5105 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,Z5841,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z6947 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3800,Z7706,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R (R Z7758 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z5129 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5988,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2776 120),Z6983,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨(R u44 Z2152 44),Z6242,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z7139,Z2997,Z2997⟩⟩,⟨⟨Z512,(R Z4770 u72 72),Z512,Z512⟩,⟨Z1500,(R Z5415 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6548,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z7322,Z3325,Z3325⟩⟩,⟨⟨Z929,(R Z4901 u72 72),Z929,Z929⟩,⟨Z1736,Z5650,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z6818 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,(R (R Z7587 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,(R (R Z5150 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1963,Z6036,Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R (R Z7015 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,(R Z4296 u84 84),Z292,Z292⟩,⟨Z1415,Z5297,Z1415,Z1415⟩,⟨(R Z2215 u59 59),Z6366,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u123 Z3044 123),Z7185,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z551,(R (R Z4792 u72 72) u84 84),Z551,Z551⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6620,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3413,(R (R Z7376 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z981,(R (R (R Z5073 u14 14) u78 78) u84 84),Z981,Z981⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6850,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3677,(R Z7640 u24 24),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4140 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1998 39),Z6114,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7083 u24 24),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4466,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1446,(R Z5345 u84 84),Z1446,Z1446⟩,⟨(R u44 Z2256 44),Z6440,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3093,(R Z7235 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4821 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6713,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨Z1042,(R (R Z5091 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z5782,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2659 120),Z6904,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3759,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4167 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z5199 u84 84),Z1343,Z1343⟩,⟨(R u120 Z2068 120),Z6178,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2978,(R Z7108 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R Z5380 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6496,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4849 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1654 u128 128),Z5601,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2518 113),Z6754,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5110 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z5852,Z1851,Z1851⟩,⟨Z2742,(R (R Z6958 u64 64) u128 128),Z2742,Z2742⟩,⟨Z3830,Z7718,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3978 u14 14) u72 72) u78 78),Z7773,(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),(R (R Z5135 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨Z2780,Z6988,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u123 Z1390 123),Z5248,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2179,Z6252,Z2179,Z2179⟩,⟨(R u123 Z3029 123),Z7160,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4774 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5058 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1752,Z5661,Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R Z6823 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z7599,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4122 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R (R Z5155 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1969,Z6064,Z1969,Z1969⟩,⟨(R u120 Z2872 120),(R (R Z7030 u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4366,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1422,Z5306,Z1422,Z1422⟩,⟨(R u123 Z2232 123),(R (R Z6400 u64 64) u128 128),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3048 123),Z7209,(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨Z564,(R (R Z4798 u72 72) u84 84),Z564,Z564⟩,⟨(R u29 Z1565 29),Z5516,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6658,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,(R Z7489 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1813 u103 103),Z5736,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3688,(R Z7646 u24 24),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4146 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R (R Z5182 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7089,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4502,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u76 Z1455 76),(R Z5351 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6457 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7242,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R Z4826 u72 72),Z724,Z724⟩,⟨Z1606,Z5569,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6720,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R (R Z7521 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5800,Z1831,Z1831⟩,⟨(R u120 Z2666 120),Z6909,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3764,Z7691,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4171 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1351,Z5213,Z1351,Z1351⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨Z2985,(R Z7113 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z4755 u14 14) u72 72) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5387 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6504,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4858 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5610,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3581,Z7561,Z3581,Z3581⟩⟩,⟨⟨Z1132,(R (R Z5115 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨(R Z2757 u56 56),Z6963,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3868,(R (R Z7729 u64 64) u128 128),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u72 72) u84 84),(R (R Z7786 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1179,(R (R Z5139 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u39 Z2807 39),Z6993,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z244,(R Z4276 u84 84),Z244,Z244⟩,⟨(R u123 Z1396 123),Z5262,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2184 u108 108),Z6270,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u123 Z3033 123),Z7174,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4782 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,⟨Z3352,Z7353,Z3352,Z3352⟩⟩,⟨⟨Z942,(R (R Z5063 u14 14) u78 78),Z942,Z942⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨Z2575,Z6833,Z2575,Z2575⟩,⟨Z3641,(R (R Z7611 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1236 120),(R (R Z5160 u14 14) u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u120 Z2879 120),Z7042,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u39 Z309 39),Z4418,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1431,(R Z5322 u84 84),Z1431,Z1431⟩,⟨(R u44 Z2243 44),Z6410,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3052,Z7218,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4806 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1569 29),Z5527,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,Z7495,Z3463,Z3463⟩⟩,⟨⟨Z993,(R (R (R Z5082 u14 14) u78 78) u84 84),Z993,Z993⟩,⟨Z1818,Z5750,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6885,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,(R Z7654 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4152 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,(R (R Z5190 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z6138,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2953,(R Z7095 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z360,Z4561,Z360,Z360⟩,⟨(R u29 Z1470 29),(R Z5362 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R Z6470 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R (R Z7247 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z750,(R Z4835 u72 72),Z750,Z750⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5576,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6734,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7527,Z3531,Z3531⟩⟩,⟨⟨Z1091,(R (R Z5101 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u44 Z1835 44),Z5809,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),(R Z6920 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3794,Z7697,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4180 u14 14) u78 78),Z141,Z141⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6204,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z7122,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),(R Z5401 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z7307,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,(R Z4867 u72 72),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6800,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7569 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z1137,(R (R Z5120 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1867,Z5964,Z1867,Z1867⟩,⟨Z2768,(R Z6972 u24 24),Z2768,Z2768⟩,⟨Z3876,Z7736,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31920 ok31920)
