import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s31608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 127556637229126) (lf 57349)) (node (lf 1417261) (lf 1144026466477916236) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 9150666042126304673878) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 136349911810076) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523139655) (lf 747682759824424974) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 8781397854696597929998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 12885540928) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1130512369127571492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 9076545764274534137878) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 352291) (lf 1116987276527599660) (lf 352291) (lf 352291)) (node (lf 1548459) (lf 1117004865827602472) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555359906676926) (lf 96768163708966) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1008922877850550356) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931077) (lf 792718755695558664) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1080969475564880044) (lf 17046683688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756686) (lf 1130538755930636302) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679219) (lf 130851414065166) (lf 7852679219) (lf 7852679219))) (node (node (lf 712727) (lf 89620666974236) (lf 712727) (lf 712727)) (node (lf 135801968418967) (lf 14227767374) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1044926383417786406) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 9076734915458884042774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1026915284114751620) (lf 819754099167117364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575917) (lf 819749695416352812) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1130531063778312272) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 135251071254566) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1117010368419266646) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382921) (lf 1130538755527983112) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 100066497421366) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 105564793733166) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 1044920335634071572) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389300) (lf 8781397857995132813332) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825377289) (lf 1144003926019784732) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 936845489918836784) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 8560081973902582349860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1035923583015338118) (lf 918834390481076278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12684992669) (lf 7527136373262611120182) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 1130537662861443182) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1044931877821808688) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1144050653250650179) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 882790748511567884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 6789077437138304417806) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151175) (lf 1130517865746268182) (lf 5839151175) (lf 5839151175)) (node (lf 9298276040563618513076) (lf 6125057705276382412822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345229) (lf 136350381572136) (lf 14832345229) (lf 14832345229)) (node (lf 136902151184567) (lf 864785690750451752) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 1130531062167699512) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 8781541981979301953572) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833158153) (lf 1135012670153392192) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114341567) (lf 9150548943038434689100) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 7305586267904576503816) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 936849884811231288) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 127557308317776) (lf 90119)) (node (lf 59926403964941) (lf 116561319460942) (lf 59926403964941) (lf 59926403964941)) (node (lf 680003) (lf 9372063014101892137072) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 8560081958509419560968) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 11677319208) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197523471) (lf 1130504671069667342) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074417) (lf 8560081961807954444302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136348821) (lf 16107462768) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967255) (lf 1130537657895387172) (lf 8120967255) (lf 8120967255)) (node (lf 136905775440055) (lf 96767089967126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 1144008871808360492) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 963886874261880872) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 16845930564) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8781478932684030279718) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1117009263874179139) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 135249057988616) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 1130485979774369812) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880243) (lf 6493929535256949604372) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 819744752848519196) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 16643981390) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1071947981182058534) (lf 1827019) (lf 1827019)) (node (lf 8121147497) (lf 130851950936086) (lf 8121147497) (lf 8121147497))) (node (node (lf 30239724216359) (lf 98961281540148) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1130538760359821392) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 828759095707631664) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1135030262339436640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15637979273) (lf 1130481581190922252) (lf 15637979273) (lf 15637979273)) (node (lf 69826438324271) (lf 9002749775282748817420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5301985295) (lf 1335336) (lf 5301985295) (lf 5301985295)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130534358286712852) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 96766955749396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261038683465875464) (lf 95668450738216) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120639543) (lf 138553498501216) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 138000521330736) (lf 6241820701) (lf 6241820701)) (node (lf 136905574121656) (lf 7231952429390097743908) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 31338833174565) (lf 954863182198366262) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 963870381587415094) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 16375832692) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 1071953475720282160) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 10469310492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 1044920335097200652) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 82472901722126) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 1130537656955863062) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 7305649325995941199894) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 157236471513102) (lf 783720904101576748) (lf 157236471513102) (lf 157236471513102)) (node (lf 136351858475188) (lf 1080959575597105192) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338127) (lf 1130538758749208632) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054572732) (lf 114360215797796) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57728186064937) (lf 112163272900684) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 1117009263874179150) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 6493992579054663139336) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 8781695115361749106744) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 135253889826896) (lf 1138821)) (node (lf 59926403915789) (lf 136347495546947) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 1130481580922486792) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 7305739390291907379208) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 13690830888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644899552838074382) (lf 936833944174329870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124957360) (lf 7674674275065304383502) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 954862087519248530) (lf 16644333688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 13690847308) (lf 105015777091751) (lf 105015777091751)) (node (lf 794709) (lf 1130500274633703462) (lf 794709) (lf 794709)) (node (lf 140204310323415) (lf 828744802056470550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274378863047984037892) (lf 918841538044854318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 1080981565829988392) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 1130531063107223622) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 9076689888258703278118) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 1135023667417153620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15503909063) (lf 936833943771676680) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478765) (lf 6493920523659648335884) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867123) (lf 6493992585651732906004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117659959222418) (lf 954852741669879836) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1130538757541249062) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 6789149506826970382372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811084653856798556166) (lf 1080962874132160564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107741) (lf 1116988373153202222) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1130534363923857512) (lf 1990851) (lf 1990851)) (node (lf 3211535) (lf 882802291236175920) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510351) (lf 1117024662070427760) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476048404616) (lf 738675560435449868) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507192090799) (lf 6789194529629104635916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 13087637548) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 8781541973183208931348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286173) (lf 112155286634531) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 139654083887216) (lf 3825639465) (lf 3825639465)) (node (lf 15101305045) (lf 11812429872) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 8781478931584518651940) (lf 1007723) (lf 1007723))) (node (node (lf 26940786663433) (lf 1135007169977540662) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 8855392024062220468288) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 78074452492296) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 107764488110136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 100066027552796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 7305649321597894688782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329107) (lf 639043) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 16845553686) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511223) (lf 9002749780780306956310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1835164) (lf 918828892922937388) (lf 1835164) (lf 1835164)) (node (lf 499755) (lf 864791188308672552) (lf 499755) (lf 499755)) (node (lf 778327) (lf 1130512371275055172) (lf 778327) (lf 778327)) (node (lf 14093884496544902529086) (lf 9076870031144286797860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3154485291) (lf 963882483530252364) (lf 3154485291) (lf 3154485291)) (node (lf 1441187619047702576) (lf 1135039055815114830) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 8781388844198808289288) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 9076870042139403075640) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 15972810860) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 139646433083459) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11953940561512599404548) (lf 738675560167014408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 8781478916191355863048) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 132504104607917) (lf 15033172008) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 137998239629326) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506722107568) (lf 8781541969884674048014) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130511269750145062) (lf 778333) (lf 778333)) (node (lf 9372063017957968363702) (lf 107762206408726) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056347) (lf 1135039055815114792) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130537660177088582) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 1080981565829988387) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027382981) (lf 137997836976136) (lf 14027382981) (lf 14027382981)) (node (lf 68726792429613) (lf 675616917167456268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 891797948303196180) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 8781388850795878055956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675913) (lf 1080949679992627228) (lf 1543675913) (lf 1543675913)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1130504673351368752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554745) (lf 8781397866791225835556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127005875364007) (lf 1144013272338382900) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980123837) (lf 7084369478396991160372) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 138004682096748) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 8560226095687728234544) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 1135043456478969976) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 792718755963994124) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 6051198666989325418510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 112162266251316) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1130504671606538262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461493) (lf 9932996628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 116561319460904) (lf 10537312397) (lf 10537312397)) (node (lf 8120705081) (lf 918820090991149084) (lf 8120705081) (lf 8120705081)) (node (lf 14832804045) (lf 891813891691561016) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 9002893903664964468772) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341871) (lf 1117004865827618892) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 8781541992974418231352) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 116558702215196) (lf 35737416622125) (lf 35737416622125)) (node (lf 936861435992506508) (lf 10403020812) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695729) (lf 90169483231246) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704687637) (lf 14228676692) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508519) (lf 136351656640566) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 828752501791981604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 6789149499130388987926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15033958556) (lf 954857689941966892) (lf 15033958556) (lf 15033958556)) (node (lf 417835) (lf 918839882200645672) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 107762542280772) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388927) (lf 7674638259462424887334) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11611234443) (lf 1117004865827602499) (lf 11611234443) (lf 11611234443)) (node (lf 12953575601) (lf 9150666041026793046100) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 108864805060676) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 135253218738246) (lf 90117)) (node (lf 26941055131685) (lf 1144026463994478659) (lf 26941055131685) (lf 26941055131685)) (node (lf 565315) (lf 9372026971011221946454) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 6789194527430081380360) (lf 1908841) (lf 1908841))) (node (node (lf 2751537159) (lf 3342701) (lf 2751537159) (lf 2751537159)) (node (lf 35737416605737) (lf 138548935098396) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806791) (lf 1130494775464869902) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488242360368) (lf 91268994875406) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 15033720928) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 116561118134336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272597) (lf 1044925283906158628) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672215) (lf 91269531746326) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 1548443) (lf 1135019264605519912) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 1130538759554515012) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 7305739406784581795878) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1080980466318344259) (lf 103915728511141) (lf 103915728511141)) (node (lf 15369674949) (lf 1130500272620437512) (lf 15369674949) (lf 15369674949)) (node (lf 109412288176133265261412394) (lf 8781695088973470040072) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131954281685166) (lf 95669054717996) (lf 131954281685166) (lf 131954281685166)) (node (lf 1513271053890756684) (lf 10403037198) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577896691) (lf 134149948997646) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 774708756574732316) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 14362001486) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682161262724) (lf 864790095440904244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362575901) (lf 9371765739143089799212) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 138002668814416) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7305739412282139934768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 1135024762163740739) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15637995657) (lf 10402988040) (lf 15637995657) (lf 15637995657)) (node (lf 69826572574799) (lf 7231862344203410636812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3154239499) (lf 10940022812) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433477) (lf 1130531059751780372) (lf 7852433477) (lf 7852433477)) (node (lf 112434528969722038816768052) (lf 91269397528596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 172041) (lf 1144000075715338268) (lf 172041) (lf 172041)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1130517867491098672) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437688) (lf 792723701618835492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1035927981061849222) (lf 918834384642531382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980091053) (lf 9150449851752004452406) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 1130538762373087342) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8781695110963702595632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 1144052854756982908) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 7305586271203111387150) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667591) (lf 1130531059885998102) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040563618382004) (lf 6493992586751244533782) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8117414155484147122316) (lf 138549404860456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136902151184565) (lf 918828887084204072) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 138001058201656) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 9002902910864219226148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57728185999397) (lf 1135012667535679552) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 9150666036628746534988) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 8781587028970692018232) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 1071971067906326608) (lf 548875)) (node (lf 26941055082509) (lf 117653516173379) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 698134917183275016) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 792708308456046600) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 11215908654132681343016) (lf 12080021544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929465414) (lf 882790748645785614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191877809) (lf 8781442890692871716878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 794711) (lf 11007123492) (lf 794711) (lf 794711)) (node (lf 136905775308983) (lf 7305739397988488773654) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 1080980466318344232) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 936857584546742342) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 1117009268907638868) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12027664488512300269574) (lf 1130511267736879112) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764498567338) (lf 6051171644292049518604) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 112161729380396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079633) (lf 1130493676355878932) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 6789077440436839301140) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 819740898585133084) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 16912449614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 1130534359494672422) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 134150485868566) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 25841275035655) (lf 954862087988478004) (lf 25841275035655) (lf 25841275035655)) (node (lf 8389107765) (lf 9150449847353957941294) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 16846028880) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8781478938181588418608) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122137102) (lf 1135030259721961539) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638077577) (lf 698139315498287116) (lf 15638077577) (lf 15638077577)) (node (lf 69826438094895) (lf 9076536751577721241612) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 1597480) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 1130537656821645332) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 828743702544842772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 98966985670696) (lf 1286299) (lf 1286299)) (node (lf 35737953542185) (lf 139653010145376) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 1130534360165761072) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 7305739405685070168100) (lf 2056315) (lf 2056315))) (node (node (lf 22542605918217) (lf 1008906383028650038) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 8855392018564662329398) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 16846323828) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 130853695766576) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 6125057700878335901710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 13690830915) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 1130538756467507222) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 8560027923010472411158) (lf 2023543) (lf 2023543))) (node (node (lf 1288081174635397134) (lf 878297596391964716) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 136352328261814) (lf 864790088797028392) (lf 136352328261814) (lf 136352328261814)) (node (lf 8523620447) (lf 12349300792) (lf 8523620447) (lf 8523620447)) (node (lf 139104999932092) (lf 8781695104366632828964) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 57727649128457) (lf 954875282128011340) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 1080981565829988430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 127555697705016) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 15570141288) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 136352529055822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1613893) (lf 698139315229851656) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 7674674271766769500168) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 106114751783085) (lf 639016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1044920335231418382) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 8560117990604973473806) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087049461892) (lf 16643981379) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 828753601303609382) (lf 991317) (lf 991317)) (node (lf 140204310192311) (lf 8781478923887937257494) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414891845003001860) (lf 954858789453594670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056371) (lf 1117010363385823272) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 108862053908550) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 1144030864524427348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430036103) (lf 1130517864806744072) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930637) (lf 666609717912698892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 828747553519894548) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 7231862348601457147924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 954848888547205148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 11141341222) (lf 1728667) (lf 1728667)) (node (lf 8121131065) (lf 7231871364596804927524) (lf 8121131065) (lf 8121131065))) (node (node (lf 88859811120682653817520134) (lf 1116991674574110772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559221) (lf 8855392014166615818286) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 107763951239216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221931) (lf 1135039058432458864) (lf 131403519221931) (lf 131403519221931)) (node (lf 127556637982856) (lf 1130493675819008012) (lf 127556637982856) (lf 127556637982856)) (node (lf 140203907735783) (lf 96766418878476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11678113930) (lf 11678277678) (lf 11678113930) (lf 11678113930)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 1130494776001740822) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 108861583835156) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1279072875734867988) (lf 112163272884264) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8120639541) (lf 138555109113976) (lf 8120639541) (lf 8120639541)) (node (lf 15101305037) (lf 16845766704) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 101166076067876) (lf 2072827) (lf 2072827))) (node (node (lf 57727649128487) (lf 1144014371850010678) (lf 57727649128487) (lf 57727649128487)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 7674737348549831868472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1098963530625744908) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 8560027918612425900046) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465171) (lf 1597518) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440148023) (lf 9076536757075279380502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033958556) (lf 918841537910636588) (lf 15033958556) (lf 15033958556)) (node (lf 516147) (lf 918834384642424872) (lf 516147) (lf 516147)) (node (lf 8523604047) (lf 936856485035114564) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 134151425392676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3154468875) (lf 1080976068271767619) (lf 3154468875) (lf 3154468875)) (node (lf 1441187619047669808) (lf 1144050653250650190) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831)) (node (lf 3178801) (lf 130854232637496) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 16375513196) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 139651063988302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 11953940565910645915652) (lf 1130493675550572552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 101164197019656) (lf 16712016101) (lf 16712016101))) (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995961004) (lf 16107044904) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192781) (lf 1071941932995690510) (lf 62128917192781) (lf 62128917192781)) (node (lf 1990771) (lf 8781587005880947834894) (lf 1990771) (lf 1990771))) (node (node (lf 188435) (lf 16913031292) (lf 188435) (lf 188435)) (node (lf 135802102669463) (lf 136353133035596) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844770111562) (lf 891803996086911014) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968232630) (lf 7674737329858134196246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229436549) (lf 1135002771931029550) (lf 125906229436549) (lf 125906229436549)) (node (lf 9224227824150015983770) (lf 1144046255204073512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 1080981565829988419) (lf 61026184060967) (lf 61026184060967)) (node (lf 15637995717) (lf 1071941932593037320) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 82472767504396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707914) (lf 3473791) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638579237) (lf 139649520484396) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 9076536755975767752724) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 188437) (lf 1116982328255512604) (lf 188437) (lf 188437)) (node (lf 3825655861) (lf 123159664394326) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 882802294390292528) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 91270471270436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005338427527) (lf 1144013269854871604) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685058221) (lf 9150404814656219037748) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 138005084799084) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 936845486764720176) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 1135043453861691459) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 1130500272888872972) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 8781316789903305113614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 12080234548) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1130511268676403222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9003083046053221351444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861589) (lf 123156241842216) (lf 12684861589) (lf 12684861589)) (node (lf 8120639529) (lf 7527046286976412385308) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 1130512370469748792) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 31339370061861) (lf 1080969474624847936) (lf 31339370061861) (lf 31339370061861)) (node (lf 1040447) (lf 1144026463994495052) (lf 1040447) (lf 1040447)) (node (lf 7986815079) (lf 6124994647185017716744) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 9076689898154307928120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3457387) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688749) (lf 117658213859356) (lf 62125695688749) (lf 62125695688749)) (node (lf 990906280989769868) (lf 16845471756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722499121) (lf 6494001589552452780046) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 1130504672546062372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 7305658333195195957270) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1335331) (lf 1008900885470511148) (lf 1335331) (lf 1335331)) (node (lf 11585104751533025017898) (lf 1116998268757737512) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114603743) (lf 138001863508036) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 8560081975002093977638) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15772000427) (lf 1117004870861127756) (lf 15772000427) (lf 15772000427)) (node (lf 12953559225) (lf 9298239993616737894484) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 114362363281476) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 1044949470007853136) (lf 286725)) (node (lf 59926672416811) (lf 1144026468625399884) (lf 59926672416811) (lf 59926672416811)) (node (lf 581699) (lf 9298276023513268551766) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 7305703361494888349704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1188972292462395396) (lf 3211631) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695672361) (lf 139648446742556) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 1130500273023090702) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 6789194530728616263694) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885333) (lf 90170356236324) (lf 8120885333) (lf 8120885333)) (node (lf 140204444672183) (lf 6789194535126662774806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 1135014320024813612) (lf 1351843) (lf 1351843)) (node (lf 2056381) (lf 1144026463994478632) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 13154607172) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1080980471888609364) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295801989) (lf 828747552714588168) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131954281685164) (lf 98967589650476) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101206733) (lf 16845488142) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 6051207677487115059220) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659591) (lf 783715955829489692) (lf 5838659591) (lf 5838659591)) (node (lf 135802505322663) (lf 15033172046) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 91269867864102) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 127553416003606) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 918833290969448500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 918828887218683948) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1130534362313244752) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7674674293757002055728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 1144031961552699459) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638077637) (lf 16845438984) (lf 15638077637) (lf 15638077637)) (node (lf 69826572574767) (lf 7305649320498383061004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5301723147) (lf 10469531676) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864341) (lf 11677581358) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 137998642282516) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320661) (lf 6789194534027151147028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 466965) (lf 94568939094056) (lf 466965) (lf 466965)) (node (lf 3825655849) (lf 131956428636256) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 1130531061630828592) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 8781442902787499622436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486322024707295297670) (lf 100060793167926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091037) (lf 918834384776822838) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 16846274670) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9076843016143592292400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 936833944040112140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788341934) (lf 8781325797102559870990) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839052823) (lf 137998776500246) (lf 5839052823) (lf 5839052823)) (node (lf 9150688575524852891828) (lf 6789140491931134230550) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 157234323701774) (lf 138551552344104) (lf 157234323701774) (lf 157234323701774)) (node (lf 105565532897460) (lf 1080958476085461032) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 139105000128732) (lf 9076689887159191650340) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325175) (lf 9298239989218691383372) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 82472499068936) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 114361557975096) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 13959528528) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 117660831105102) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 1130480481410842632) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 8781442887394336833544) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 91882494649641645491191848) (lf 12214255656) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100948774286038799349235726) (lf 891797947900542990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789224625) (lf 96766553096206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810733704834072708) (lf 16107724912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 138551351017536) (lf 101717107957911) (lf 101717107957911)) (node (lf 991319) (lf 16845668388) (lf 991319) (lf 991319)) (node (lf 140204310421719) (lf 7674674279463350894614) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 2056383) (lf 1117009263874179112) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 1130517868967493702) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 8560181054193896308774) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1135023665269669972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12027736546106338197510) (lf 891797947497889800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 6789041407241773760524) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 11543363628) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430988) (lf 747682760227078164) (lf 131956429430988) (lf 131956429430988)) (node (lf 9224480056519836713138) (lf 82473304375316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100065692762246) (lf 918820090991370268) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 17046683726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 1098969578946330662) (lf 1826971) (lf 1826971)) (node (lf 8121147449) (lf 135249997512726) (lf 8121147449) (lf 8121147449))) (node (node (lf 56628003282983) (lf 1008905283517022260) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094009373) (lf 8855355985369596788782) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 138004279427176) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9076626843361478115376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 1144037461594194016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 127557309087940) (lf 666609718919331852) (lf 127557309087940) (lf 127557309087940)) (node (lf 110620845065368920025317422) (lf 90169349013516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95667109314694) (lf 11544059948) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 9933119508) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 101165002326036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 100066497314856) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 136355548954736) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 1130537658700693552) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123))) (node (node (lf 57727112241189) (lf 1116992774085738550) (lf 57727112241189) (lf 57727112241189)) (node (lf 532543) (lf 8265105215404137693238) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 16846340214) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 134152230699056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 95667980976156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 85221547278348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 6789140487533087719438) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511283) (lf 738672809508896790) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15101075613) (lf 810742501865848876) (lf 15101075613) (lf 15101075613)) (node (lf 136352328261812) (lf 1116991671687872552) (lf 136352328261812) (lf 136352328261812)) (node (lf 794719) (lf 16845832248) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 127554355527716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57728185999369) (lf 954875284275494988) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 1117010363385823310) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 1071957873766793272) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 130857453863016) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 138546787237955) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940565911115702338) (lf 1130484879457419272) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16712016103) (lf 8560117987306438590472) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 14227767336) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 1130531059349127182) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 8781478919489890746382) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7822230220957683957892) (lf 16644595832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 991329) (lf 1130504672680280102) (lf 991329) (lf 991329)) (node (lf 135805189939383) (lf 9076626829067826954262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1400987) (lf 1117015860944044072) (lf 1400987) (lf 1400987)) (node (lf 548899) (lf 138001997725766) (lf 548899) (lf 548899)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 1044920334828765192) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 81373255860236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308953267) (lf 131952938975276) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1130504671472320532) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867093) (lf 7305649324896429572116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959222406) (lf 954870333855924252) (lf 117659959222406) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 16845684774) (lf 2056395) (lf 2056395)) (node (lf 8121032761) (lf 7305658340891777351716) (lf 8121032761) (lf 8121032761))) (node (node (lf 88859811120685952352403462) (lf 1135006073083625524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559213) (lf 9150666020136072118318) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8560181059691454447664) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 105015240155303) (lf 1135039055815114819) (lf 105015240155303) (lf 105015240155303)) (node (lf 127557309087880) (lf 747682759690207244) (lf 127557309087880) (lf 127557309087880)) (node (lf 132507192058031) (lf 828739304498331660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11678113926) (lf 11677491246) (lf 11678113926) (lf 11678113926)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 1130500273559961622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641074869) (lf 114359142055956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279072875734867980) (lf 13086867496) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362543145) (lf 139654620758136) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 882806692436803640) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 7305793448880598712356) (lf 2089211) (lf 2089211))) (node (node (lf 31338833174537) (lf 918839882200670272) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341879) (lf 9372062987713613070400) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 6493920521460625080328) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 8560181064089500958776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 112160655638556) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 1130537656284774412) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856716849) (lf 8781388847497343172622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3557007381) (lf 14228414548) (lf 3557007381) (lf 3557007381)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 792723704772952100) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 90170020102166) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15033958556) (lf 94568939372588) (lf 15033958556) (lf 15033958556)) (node (lf 516139) (lf 1080963973643681832) (lf 516139) (lf 516139)) (node (lf 778319) (lf 1130517868833275972) (lf 778319) (lf 778319)) (node (lf 14093884496544365527102) (lf 6789194543922755797030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7181033515) (lf 1080976073842098252) (lf 7181033515) (lf 7181033515)) (node (lf 1441187618913452080) (lf 8855401042256591503444) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577847527) (lf 6494001586253917896712) (lf 16577847527) (lf 16577847527)) (node (lf 3211569) (lf 134152767569976) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 16509747308) (lf 1335431)) (node (lf 97318390292645) (lf 963886874261880899) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295867589) (lf 747682759421771784) (lf 14295867589) (lf 14295867589)) (node (lf 16712081641) (lf 108860778528776) (lf 16712081641) (lf 16712081641))) (node (node (lf 42333143932933) (lf 3277175) (lf 42333143932933) (lf 42333143932933)) (node (lf 1080969475564880044) (lf 16643981352) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513262256791076940) (lf 1130534357884059662) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986913395) (lf 114358739402766) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659603) (lf 17046986878) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 8781541974282720559126) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810742502000967812) (lf 1135014320159031342) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548349) (lf 1144050653250650152) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 16845946950) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 1117010363385823267) (lf 61026184060943) (lf 61026184060943)) (node (lf 13356277897) (lf 1130534357481406472) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630988) (lf 6125057699778824273932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 98967723868206) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 936833944576983060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 90169885884436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188425) (lf 1116978477548462108) (lf 188425) (lf 188425)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1130511270421233712) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 6789194542823244169252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 819750800901554310) (lf 1144021519816441908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12685058205) (lf 9150449850652492824628) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 1269868) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8781587024572645507120) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 1135043458626453624) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 828747552983023628) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374758) (lf 9002677718788222386190) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422740499) (lf 12214255651) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 891797948437413910) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134705544077493) (lf 134150351650836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832345237) (lf 131952334995496) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 8855392004271011168284) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1130517868027969592) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347516) (lf 107763145932836) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786647049) (lf 1080969471201927232) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575607) (lf 9150539935839179931724) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 6493929528659879837704) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 108863999754296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 123155772080156) (lf 35737416622121) (lf 35737416622121)) (node (lf 990904631520952460) (lf 1130485979371716622) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 6789149494732342476814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 14362632278) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 139650191573046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 882795697320525860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672243) (lf 8560036930209727168534) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 303139) (lf 1080958479508570156) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 954875276826345512) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1071964473856475204) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 792724801130463270) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11745452171) (lf 1135019264605519939) (lf 11745452171) (lf 11745452171)) (node (lf 12953559217) (lf 9372062998708729348180) (lf 12953559217) (lf 12953559217)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 9076734941847163109446) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 8781695128555888640080) (lf 548869)) (node (lf 24741897609229) (lf 116553870327875) (lf 24741897609229) (lf 24741897609229)) (node (lf 614467) (lf 9150666047623862812768) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 7674638242969750470664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9195012228) (lf 3285391) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446957) (lf 11543085096) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806735) (lf 828747553117241358) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192074449) (lf 7674638246268285353998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 123158187999296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 712789) (lf 1071946881670430756) (lf 712789) (lf 712789)) (node (lf 136905775440087) (lf 9076590800270807924758) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 131948912164904) (lf 1564851) (lf 1564851)) (node (lf 123709958095056) (lf 13154345028) (lf 123709958095056) (lf 123709958095056)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 1117009266760155220) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 1130504670667014152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 9127690248) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 698140415546802196) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 6124994653782087483412) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322647) (lf 16107044942) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 137999850242086) (lf 1827027) (lf 1827027)) (node (lf 8121147509) (lf 10067214358) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 1130537660848177232) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 91277957880799342247591950) (lf 1117015863829921888) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027366537) (lf 698136016963354636) (lf 14027366537) (lf 14027366537)) (node (lf 62129856700463) (lf 8560027917512914272268) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5301723143) (lf 13087506460) (lf 5301723143) (lf 5301723143)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433429) (lf 1071938083429924884) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320629) (lf 792714905525813268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 466953) (lf 107213926793256) (lf 466953) (lf 466953)) (node (lf 66524279136297) (lf 136354475212896) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 96767426002992) (lf 8389369941) (lf 8389369941)) (node (lf 136905708339384) (lf 96768029491236) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 26940786663461) (lf 954863187500105782) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 7896125297933001785398) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 127555160834096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 1144052856904466556) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 9076473702282449567758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 13690830883) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986667543) (lf 1130534358420930582) (lf 7986667543) (lf 7986667543)) (node (lf 9298262528114529304756) (lf 7231862349700968775702) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 157236471513110) (lf 139648916504616) (lf 157236471513110) (lf 157236471513110)) (node (lf 1116998273120780468) (lf 1135001672419213352) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 139105000128700) (lf 108862657576996) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 31339370061833) (lf 112155421147203) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325167) (lf 1080980466318344270) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 6125057697579801018376) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 1044936275868319800) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 130855843250256) (lf 1106053)) (node (lf 59926672416781) (lf 131954482479182) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 698136016694919176) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 96766150443016) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795126824) (lf 12885426216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929465358) (lf 1130512367651176462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124957392) (lf 7305739393590442262542) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 954848892909928580) (lf 16643981347) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 139650862661696) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967253) (lf 792724804284579878) (lf 8120967253) (lf 8120967253)) (node (lf 135805995245751) (lf 8560117995003019984918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466539) (lf 1135023662652096552) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1044943975603830854) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 8781541983078813581350) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 1135023662652096579) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12027736550504384708614) (lf 1130512367248523272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6125057704176870785044) (lf 2007157) (lf 2007157))) (node (node (lf 117657878806662) (lf 85767142006812) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 1130537658029604902) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 6494001601647080685604) (lf 8121131113) (lf 8121131113))) (node (node (lf 88858040197222780681601030) (lf 1080962877555081268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107757) (lf 1080959575597367342) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 1071984265065775208) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 101166881374256) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3211609) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 1117024659922944112) (lf 97318524510375) (lf 97318524510375)) (node (lf 114362498449544) (lf 1130484879725854732) (lf 114362498449544) (lf 114362498449544)) (node (lf 140203907735787) (lf 6494001588452941152268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9597698182) (lf 11543273516) (lf 9597698182) (lf 9597698182)) (node (lf 93091568025198314593222676) (lf 136351119769646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 16845537300) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 107762072190996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 105564055535656) (lf 1269899) (lf 1269899)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369885) (lf 1130538758212337712) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 828752498637864996) (lf 1040507) (lf 1040507))) (node (node (lf 31339370061863) (lf 1135007172595253302) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523358271) (lf 1116998268757852224) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 6493884492663606050824) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 135251742343216) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 137998105411596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946225) (lf 7231862345302922264590) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 1335374) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 12214452278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 10067337238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827109511255) (lf 8781388851895389683734) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1573020) (lf 819749701120606252) (lf 1573020) (lf 1573020)) (node (lf 516157) (lf 1135006070465789992) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 891820488761327684) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 11006738468) (lf 2089087) (lf 2089087))) (node (node (lf 1400875) (lf 963882476215304259) (lf 1400875) (lf 1400875)) (node (lf 1441187619047702584) (lf 1117024657037197390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 738665112927502344) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 12348915768) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 135255500439656) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 138551552344142) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953868503918561476612) (lf 1130485978969063432) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136905372803301) (lf 828737105475076104) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3228021) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 14362001448) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 85221681496078) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 101164599672846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087519248516) (lf 16912769148) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956272724) (lf 882796796832153638) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372063017957968363734) (lf 101165136543766) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 1116988376039227438) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056363) (lf 1117024657037197352) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1130534361642156102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 8781587019075087368230) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 1144030866671910996) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035945575395639430) (lf 1130531058946473992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722466349) (lf 6051207673089068548108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 136350985551916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 1130511268542185492) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867061) (lf 8560027921910960783380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870385950048390) (lf 963856087936163868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 828759098861748272) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 8560036937906308562980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 1135006070465912884) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559197) (lf 9372062977818008420398) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 16846225512) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 108863462883376) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 1135039060579942512) (lf 97318524477583) (lf 97318524477583)) (node (lf 127557309071496) (lf 1130494775330652172) (lf 127557309071496) (lf 127557309071496)) (node (lf 140203907735727) (lf 101164465455116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95667109314694) (lf 13087653934) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 105565196386356) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 828747553654112278) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 127553281785876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038557708) (lf 116559171977256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1130511270958104632) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 8560172045895129923620) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999399) (lf 105558351306816) (lf 57728185999399) (lf 57728185999399)) (node (lf 516143) (lf 1080976068271784012) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 891813888537444408) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 10469621788) (lf 26941189365801) (lf 26941189365801)) (node (lf 8117504253868195217548) (lf 1130538755796418572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 9002749776382260445198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 1130500274499485732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 6494001593950499291158) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1835200) (lf 107213927071788) (lf 1835200) (lf 1835200)) (node (lf 1007679) (lf 1116992771199516712) (lf 1007679) (lf 1007679)) (node (lf 1040479) (lf 1044942876092203076) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 7305703377987562766374) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745468587) (lf 1117004868713644108) (lf 11745468587) (lf 11745468587)) (node (lf 12953575609) (lf 9150548947436481200212) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 135252279214136) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 963886881576763476) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369609413) (lf 1130494775062216712) (lf 15369609413) (lf 15369609413)) (node (lf 1117024664621465828) (lf 8560226073697495678984) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275027628) (lf 16912449576) (lf 131953275027628) (lf 131953275027628)) (node (lf 1513271052884099148) (lf 1130537656418992142) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7852679251) (lf 127552879132686) (lf 7852679251) (lf 7852679251))) (node (node (lf 450583) (lf 17046683715) (lf 450583) (lf 450583)) (node (lf 135801968418983) (lf 139651667968076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1130517866820010022) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 108861718052886) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1026919682631049378) (lf 1144009973803499566) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575925) (lf 7527055302971760164908) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1044949473161969744) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 1117010363385823299) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077639) (lf 1130537656016338952) (lf 15638077639) (lf 15638077639)) (node (lf 110016382146554406048989228) (lf 6493992581253686394892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987412501) (lf 100067235512366) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1130517865612050452) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 6789149498030877360148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 466967) (lf 1135014318951071772) (lf 466967) (lf 466967)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 1130512369932877872) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 7231916400593078714404) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1035927981531652258) (lf 864791194952532022) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980091061) (lf 8855355988668131672116) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 2056300) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 114361021104176) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 1144050655733727352) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 1130504670935449612) (lf 15772246155) (lf 15772246155)) (node (lf 9372026984762366017710) (lf 6051207674188580175886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5570224147) (lf 12215148598) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 135249863294996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12684861581) (lf 131954482479144) (lf 12684861581) (lf 12684861581)) (node (lf 136901614297269) (lf 783720896249823272) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353229) (lf 1044936279022436408) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 8560181053094384680996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727649128485) (lf 1116998271643877440) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575599) (lf 9371900864724097204300) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 6789077433839769534472) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 8560226100085774745656) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 131951865233436) (lf 62125695688745) (lf 62125695688745)) (node (lf 990906280989720716) (lf 738675560569667598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577312605488510992464) (lf 7674593210272011567118) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 112163071557696) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 891802896575283236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538391) (lf 8781397859094644441110) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 1548467) (lf 1080976068271767592) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 8781442903887011250214) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15772016811) (lf 1135019269370642508) (lf 15772016811) (lf 15772016811)) (node (lf 12953526449) (lf 9372081013107238862932) (lf 12953526449) (lf 12953526449)) (node (lf 15503777959) (lf 8781397851398063046664) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 114362497499206) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p31608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43528c9c2390361464611a80d6a31f20cc8c081b0a31b056402480bea31710142f384e3085d4626113821f0735461e841882ca30b0b8408951838e361c742fa90f0a303216c3f0517b906645ec303517f8a5211d28bec5b70c1945ee42d8876a2f31834216910b10e145de11d81b0a2eb100c2e284c3083513fe5948b4d0c862d5227ec4fd0a4e13fa8b9c4b309f545c635185d10b6945be262841aa2db0ffc0b747a38bce13b4217433390b61e8a198c331070e0cca8b5c6df05621b8a8b0c17f22c145a60bf82f903ae06cc88f860e8fbf1f7c3d9c89b0f65459e009800f02594596007812ea2c716cc2d2825700ea07028b0c5df00ca06ca8afc6a30e721c72178c7030e0a04c2176c2f106fe0bb28aec74f0ad60f6c3b9915ba062059a840c07d210104d60208087003202e2098c135003604c2869c70521a545660c2804b0339455e1ad835517791ba6070810c8dc71ba42ce86e2a2ab12942a9847e8fcf22443f351538bba18320d2c5d50349454604680b4a29f0c54187839aa29b0f8c195514b8b6600aa8a4c0e1025d3f867ef8fe30cd63f8243cc81110f106460be8039042206428a3c0e10225451604680cc8e3f023405c471b8e36169438f4fbb9f763ef43358fb8a1df0f7c8775143881615442a98426a28322fc407c37b103a203a89fc3051172201e44f8806a27b1c6438b832909f144ee04680b6896b12d43565139905a225645188949f8b02340674fad9f5a3f120fcc18903f200aa88cc05d223144de17c81b2a26b00742da51338bd610b6202842ca2631014034842e9133221c44c512f855a0e6a896c1870bf216d2895c6650f3944a62fc806f0381449e8938ae70d6a2b72893c6b70d722cda892c0850fa71f4c451879e8fef226c3fb51238c1644860d8911f8cca21c288ec8a10fe5446e8858846a23310142169117810a20ac450879ca22b07dc134511389322a4a888cd670582332a887c5b50eae1a9c29c510d8bda187a20cc4030831442e450882aa21305f40c8475d8e9a1d72883c4030b761062882c66103ee0e6a881c5bb0c1902460fb809101991da636d8768817f038408740bb8176004405f51018eaa15f4389877ea1ff0f4c08f8166a1fb0f5c0648168a1f7187487cc4a70d3142f61e590bca1ef1b5c36485b4a1eb0ebc31d8760a1e716041f8886110c620623b5c755077215543b550f18af643aa877c1f7052609ba876c7530ab61b343b6488d8a9618cc44650eb8eaa0f843c050e9898e054a873c55f0ed5439624c8643201d045e14b8690822304440098116a1c7061402285d305be068a3c5c0210036033a3c4c00d0f161e22870c62508c110de03d8436a1bf16043ba90dda05e21723dbc89f0f6d10de20684f50bf610da7e2cfa70e5a3f127d6c7350e523eb286dc3e70f05436633985d90c1d435e2de8190a1ab061c18b81c2a1a70f943be44cf8d160352265c4cb099e14e2868c1870be60702867c3b702e143362e5861ea19704bc01080cea19305dc2ab816ea18f0ad41cd50c58ab211ea861c6d50e894306156832ca17f014408950bd874a0fc285dc8a110e142e607081328f071d543c150b788160614029802aa16b12cc29c4c9b993a326c29c50b3a15e21ca413c85b104d42c601080cca15f228c3e947d981c60e6a3c9c7930fb102560a78094a15b0954127839aa13f425c22947c5a13e1f12855c64104dd42a624690a78f2e1f2a81ec0cf004204b2421d03d108542962fe81c2838b061c0e250a381ce04b2850c0e1025920fe41f909f916a217284ec107020200aa84dc55909a942662fd9097881a10da84ac84d0b01424e20685ff086d42460c385ff0389423e2a984a508ed423641187ab91361eaa845c8b5107d21fe44d887ea1131a8c36f50878aaa0efc842c7530ed5420e4518820a10317fc0e1507f8f76217a3cbc79710851f9645487e4909b229c42f47958f2a213283ec82710b61f5a83dc3b520ad213e41088a3109d1ef6400889f0f791df63aa877ca0f320844518872a0ef053c06750758d6e0eac3af48b391661a02839c801113e22aa838c795100e0c12837c5f50cb941b60fb826aa0d716942d5865ca0d316642cd865ca0cf0fd44575065812e415a831c5f50e311a0e34188b3916622d44455061a08e18d44568681111f1e5c4475047875a411a82fd02f114941461d49050a0bb0cd482dc38f04e541660c4818b0735415e0fb822ea0531d3c3219028a0ab1d4c1e1876c90cf1d3443350538022033a828c74d0a9e1adc3af504fa07e0fba826c8150f7722a43dd504ba07e0fb23ffc8a90ffd412620784110a71065e05881970461411e2a786350ec14116156904383ee0eec1cd50418a9e054a81fc8a71029219e2a7875e8ccb22843ed46638f320dba06ac6630b461992069c0d30032035240dc8bf07da1e6e3cd881a8fe31e6c3f847878f0e219c2cb503d912222ea3f6c8910fd940ee25984d6911b1a043b0888d114f22a4453503980d6033a81bc3f102d240d64099033916a1f12818c8bd0f9b218c3e6502f916a22ca816c097045d40ae1dd822aa0530f3c2b9877507e21e6645988b510250fd63cc87c087e712642b4858086df0fd41b783f2a04f150c1d18152a04b15b41e68166a047116c23a4bd997b22f8e5f1849517dd40861a083c907e52f6624c849b17b1407e31583950a71) (ReplayFast.packedGroup 6 0x22c233922f01953ace09d8eb2a497040c07652498b721cc4306513d807644f208dc11b0f09491e11c81b0801b00340655245890a3d9a921c5df0bd63d7a3efc2390fbd3bc62e685cb1dce3bc4920c03d22e948fe2718ef2a47b17bc39b91e0a4770acc0765075a0ea3d3479881d31e7900363d9800ca30f461c217523989aa14bc23b523780de418291ac4e509ce3d92919c84b104548c614390288c2321c4307c6110b12183a7b0c4e51c6d22a624384851ec11cae39588a89a03117404a4cff99fe340429c505d87c64172917c7b10f66420c417922d88321624216522b802604ba909ce3d08ce3cca8ded07922e1464e8b885bb007a21cc841841aa31f1774216518180c208e42ef81b0a2e316ec3055169a302465a89ec467220d44de3a486a30e8d435e86b9132a24700dc3c45121a1d239c42438f60a1eb41ac38b50e9890a120c73a47df81961f7c0d850d7906a1f8c0d85075a0ea3d040e78f36a0eb075c0f48f2ea0c30964823c5f9038140f61798130a03f150c87448b58bfa44f2454c5df22d122363a6888c91471d3483048a18092484a44fc5df224522762ef91209137177c89b48918bc6463a443c073207921ee3ac901e90df01ac043486d8cde46f2435c05b2325218e20591708f4710143d1486182fa435a42dc74d21e91da63a987688ec71d343b1419582fa06520c9c17d032510562018414882f100c20b41b582fe06d20d7c17f035d10be202842e836305fc0d847718e9e1dc23bbc74f0eed1dce3a7877290b31d34823481d8e9a41d23afc74d0ebd10ae202842a8ec31d343b047758e9e1dd23e7c81d0f9d1f0e40e87c28ff7218c3fd483d90c62182408c86310790aae40882aa8f2320443c847ad90221eb23d2c8110f491e3e42d878e9067216c41946239122188a41dc8911075200644f88008f1b22a43c6437b91520dea41cc8a91071202e45a880a900722d44014857910e2272425c89b10951ea645187a88f0b22843c2462390f6188a2cbc86f0b2d2156436859690a721ac2cb451b90b2146a428c8550a35202e428851a8ff7215c28d478d90a6146a1bdc80b06f50aae3fd82aa801b1e3400647858f0a00323c7c78f00191e463c8800ca45317ac03484850859477e03191dea44f01b48e5519780d2465a0d2c185034912d63ab84b48323170c0c8513380d244ca870c40f21c1439e3a990e6a1fb15d487e50d580f24352076c14d01d91ab63ab86ac8ef71d543bd477f8eaa1dfa3c0c7550f0107060c381c0837f061c0df4461881e11820b1c14b02c5068e0c281a2833f06140cf41a1830a06820dec1870379109e20584268c571d6431547678ea61d9a3b2c7530ec90ade0c582b6897b104425e419d830a06723b6c7530ed9219e1d88866a14b01e4852519580f246528dbc075236d44061f29100a12301f484850558abe4152912c06300d239aa911c38f07120cb2910c02b0b4e070290fc4b309ed4876334865ca4371ebc40f51858d461c828afc5fb0636457a119c4bf230906ce2ef817f240a06ca116c22d070208ca90cc70b0e89485e3358606a42b022c065516f807a45ba909c159021a484601080b4a247074c89151a380de021a85dc087008e11323edc5dd0fb642ec8a9512986da411615190430549203603680868f830f8c82242638f820dec431880c838701bc0c391290bf2098413181c2905701bc8d347e390221f8a3edc17f080a1f6c41581b3234610ba907c45d08f5070e0e1920d86160e6a890c1d302fe436411d9120a417021c00880d0a24705fc11d86732245482688f860aa1b715f486d5207807a440c83c916ea26f075c3959137240b447c30650a5830e0ca485250cb80da432a829d053010d480e0c383190bfa06fa900c1870386070418590aca34f061c8d346e58e721b928b7c4030b7645ba8fac40523e947fe2fe831922bd47f60bf82410361106e201841aa3f705fc0d9518f82fe477c120918ea3f3056408651f78b721cbc8a951f3830e47ca8fac4e5085d45de0bf9176a103061c18c9080a3e70c5c84051f180ee425a8d9c5bb0bb219cc30546e58d46174437251a78bfa469a442c07d212521e63d288790c1521a643c87a489e713cc8d9464d8c4219342cb8885114621a28f7c55909ad437e2b590dea3db05448f5c3e902dd21f6451887c8f5f22843d751bd841e170423591bca3d344741474809916a20241bd51e787fe0a928f2c3bb05dd464e0bf81d12325478e059810ea3c31a8c38b51df8bc6122421651dd8b5619828edc18721011376385833089b3136428f84dca37f01a48df51d98e1613f28ebc043010d475606591d38f6620ba8e8c59b0cc1473e2f7861ea39b187c2da81ff0ca209ba8e5c041010d447688e87daa3930e0413451c7863604ca8e2c31b0261470e1ff91b8a3830b6c169839aa37f462c8c0913782fe44da8dec6210c7d46ee0ac80b6a37305640b751b784ae43428dac5a70b5200aa8c0d181106546ce2788538a363056402480b69043228c4109174864b01748c5431f863e0c941cd51af861a0c4c1cd51ad87fe0a8a8d5c8a310d2165a8d4c18703852226419864d10b62222372c4d105c21b9289bc5e9226d469e18c81c2a34b100c01a841aa347137c8d0c2f30265467e3dd87c6a33b07fc1cd519b806a45d28ccc17f0bd20c040d9519782fe17ac0d951958be6)) (q (ReplayFast.packedGroup 6 0x11248ca90a5090a390c8a48eb700c61214045803b01963abc3d984c5105e462c75d4e4380c6390c7ad808b23aa462a75bce41028a38ba722ce450dc93ad62728ee49d6713947734eb187fe05da757c08b08ce486a752c3dd080139de01d84671ce539d63c6885e9ce7127c42488472106442c9164e71855a0b9a737c44d008e468a735c5fd0381397e2858b3e9c973b9c721805f2429391e0ff85b49c7b41e430746e5814601bc37290ba9c571b5436984269153018c8ef842b09ca3bba3efd17b08591ec626884268f1317742dd91788dcb028c03790928c2348d477440a3814639e2119c1cf237d06d62fa90f48147028c79d40d98daa134a051c23300c63da491488350fc617ac0518239036a184408f8ef4814708cc0518f6901b23b8c272848516450366914882d02fe018c202806d244e38fc0459149025e3ac406c91228467028c7b482331e5e3cd42218071087a3ce479b91cb1e6619f49098e3d093e48cc89e45898b82022c01d820f014a423420c42339ed2028c7b3844300e210f48e5807100c21e242c485df0466074c33e86e523021f7c332808b10e245c47214589847201847b58f571c8e022c01d846701961ec43d790830f52211c20c80a5093e162414287de8f1301c47a08f3f1c7e177c89e84671046212c3c486e522be127a3c4cf41227a420c43985bb0c0e19c492c8f448c2340f40da423383a61842051ce791ed208cc2218449014622a208dc4e51dc1028e119811b1c8a3da42429229105a420c417884b0f521e240518eb50a2a39d42318eed0082472c7158019237538ae3918f691c5612843348b2309ca48fc75285ef1de2187a722c4431ecd38ae2848b228467046c1198f69090a10a42268047101a4984391872f1cbe0ffc1b68ef502763af41708f7284673cec08d806102fe3da41198f5f00e210f48e580871eae391c92e802d0086022c2338eeb24be3ada119cf6904663d9c372c0711c5508ce7b482330e5e1ca472f8e451dd211343728f649c8b01c421e91cb010e010c759925310461eac4258e4484671ca4030817f00da489c4068233002604cc72f831b24ae392a72fc7351ea5396623291069c57121c7b590970e5217ec2fb8f70846704647b3843d1eae1cd4394872f1eb23d2208dcf691ce6110c224811b1cd639c473792250bd63abc72f84e5085e20b4841813b1cb2010c043801b027e39b411991c31c5508ce01d846722ea105c1198e769d5f17ac0369227101a38ac009802d0086119c0998e5905e6131420b881f0cca442c0da9133046a43a42f686890cc20a8c14f862707fa08c273ad1332236127208dce730892110c7b4811b11533cd4799848500c648ac77084e5085620b441787a91096028c71e813f02763cc48e18eae823739cc08d8f69115248a4417884b105a1ea484184851eaa39d27aec689221939d67b48485014639d402180870032006c7768159021e02dc25f8463082a17047b74eed9ec22c8a73acf691cea3a9401e84c5082e11947764f55905e212c41687a91d6b489c722c0a31c9922a62248f5c8f1311247b48485245639d4773411d8b9617bc39b861e823739cc221811b244e3ba409f8f4b07fe04ec8dc8eb4823739cc22184491eaa100c030817f1ed23914045803b08ce48ac774925b07fe04744548689054a0804052811b0f4d04767748f691646495424e8849023a1e22915c06d245549ae11a8201053d49161f2839a8147022c01d8467014612740a892438afe05c2739ce731cf147ee83587209ce739cc22680471ed247ec79a8485101a3b8473a8f34a3f739cc22680471ed2490c8fd92451ebe1214043806d24c339d47755245808e3da4043806d248a4982934c5550ec9499e2db867722f549861ff80611ed24984914882f106a212c3f19263094219a433b82a3046a06d408f8eeca4c715fc0bb52619dd2048459152558a162c8a8fdce73089a011c8fd8f4d010e01b492a51fb9ce611340238f69010e01b48fd848524b73d2c09f8ee8a3f739cc2268047010e01b47b491fb1e9639d477252518b6e19dc30351fba486075c77a82f723f539d62728b229ce73cec21e80711ed249447398e6f0bbe16ec8e58e2b227a420c43986070ce239d492cc5f7212d494692d80711ed2496492891d700e2472c030817f24c23bac75b92671c8d49862ef92530b760ffc9305253a2de494a930d08310e6181c33482a502de43241e08162a4bb497472352578806022c89e803b24ae207a92cc43d00e2494492c525ba4b601840bf843d00e23da493192692396391c92e92611dd54976233803b0116100c92e9257097e13143d38eb70146010c0a880bea4bb100c045846724ae4972934c1d71ea5499e01e808b08ce497a932c80b0f71498e7ab81d71e91496e21e8f6900e2472c030817f24a2496492d8eeb1c8e4986045803b08ce497c8eb8eb6a4bf100c06d84c50f0a497640f8416a4b701c42ef9103240e21cc841913d23ae38ba92cd1d71d65495e3c280d9025d3ace7598ee6a4ab04fc7755253a27a38ba928c071245748ac043524f8aa213527b1c5510a711b967b186e502763ad28afc67d1e8d3d667738f5b22be3d62308d1810cfa199430851fb80c247ec3f0883324523d9a926c55308e93ce624390970bee3ce27b5c487212e17dc7b5521b8196486c20b522f9dd23b9c71b848500c6) (ReplayFast.packedGroup 6 0xe0c1ca822f2616325c69285250a6e11f483b896a9ae70f341f74971829a053c4b8897300553196632846908ca3182632cc6508d635ca4b5c395029a0e2c0a7826912d6464401589751b2625c28c8c97712e6364e0648c8b08d6311a6bccd79038e077460e4d7999e6074460c4d2587060e54117814f029a102c0158975071641dc97f896b0192328a64bc383072a08bc985814d029e31b46928c9700560614682820b038e251264bc383072a08bc9858d2518da053c205840d1af2364c01d85eb00d24644682820b0b92071c8848c970fa146462cf81a0992f199492381b12322325a985c14d029e061c0158dbd2616149429b840b08fa08344b98c7908164c362358d84a617167c985820f11a14c2e0d08c5092d705340a7896b12d200aa639c20d18a131760a7814d216e3184022804f1816312c8c984c918e6174c0a0930718b91da62ad83bf0ed14c262ff807d1d654c1e16f819ea60b027c0aa53038eb24c063128538a5ff06240c38268a5fb150c92d52fb82161b5426c52f9894e157c259841d25e2134c81190f6a5ef15ac3a785430f194bd625984d4a5e707f413746d98816103c23a46cb8d961b642da522587aa4892978c6130862113210dc0af02c5085e10d8371042d4bbe2ae86cd25d94a463a69290a5db0f143b652eb811e14e295cc3db25714abe2b192aea5cb0e8413c92e4a5d30f9c973c70304e315f43bf426d84e20e2413652e583e20862971c65725b94a469488760a447488c13552e1850e18dc953c497254d4b7e2bd92dd87ce1e02124c0c90c96092296dc7990ee54b662fe81bea5af12ec07652d587724212969c51f09f54af62bb83db0df24af2968c07503794b3e32292cd87b615dc3ba52cb8c0a0a147e352c98afa43aa900c0c9091f0924900848ea4df03bc93752b1875a485435e87c311624ac2963c54b0ec14b163a786f1055245043b952c3836e0da2353c6a709794b063549178a57f03e476e52bd824e4aee3bb92b9a06205aa855c0c121554ade12492b58f9a1fba121c1a90485055e958906702ad4ace1bc82caa44b15ac91252b18c76152c3b152af878a421242dc54b10b54ab61bc820305954aae35e907288df116423752a98d9e1db2953c3cf0c8615cc45952a5836e453293ac56f24e94a8e1e78772a4f315cc93c52539162494a950c3ab0d7a1d7a94fc3c321094a761e19280a53715d41ed9278a53319143ba52978e1613ea94ac2ad05d54a4e294847aa5231fec457528f8aee489a946d03f0ec14a2e26b852f08f52046408846ca51311642365287895e134a942c2a920e70eac839875ea507201c3e452818aaa421293fc5f9037d49f68d5882ca4f7072c7bd52798c861dd293bc8a70ebd49d63778772a4e715d4064816aa4e312cc27c526f8d5e0baa936c459091d498603a802a916722cc3ba525fa14e123a8fdc5f523f5210e421848aa4bb192c3ba525b81ea054a839d0730599495e25984d2a4ab151c35a875ea4a71ad443351dda30617d48ee523f916e12bc3c652358ff622f2917c6f90ee548b60918304a44f0f54912c6f10ee5486e15e8808a42b0e9c2a2809f01fa055a909c1a704d548063f88844a3eb20ec3df4811902222ba8eac5d3033d474e31d885b013e470e456883b08dd457e027915e9bf3013c0ce4de182321bac1974ddb8b9e067a02cc0591bc201a40338dda9bc301646fc80651bc1016602c805b00ba3bea8dec5c9007146ee072802aa34317ac0d8517ba24a00e28bcc0e3056d42c61798235026f01cc8588136a2ef01cc097515f81ca0432132c26501ad45462bd877e915301d445451238b4a477288fc0311dc1446602581a08fc31f8419980849ecb013c7b24eb38baa014c75950f583821f048d442e5809e174c17281a2a1d316f401c50d78baa014c213408f811e438285dc2b70b3a068a859c02f00ae0212849c0e105ba044a846c2df034541f643c8084a08f41e420c503d87fe05e27b8c24110093dae2f291769ecf05648a84f658b9e3d8616e81a29eab17940178f549eb7178c017848322313d6622d862a9eaf0ab41974f558482021489581b09e8b3d14900859903460684168821d215a0e6c18881bc9e8b088c16c819c9e7f17fc0e047a78f0a1e9c0524f39883241e430540398072082c8844f338ba6068a778c03f032642cc8a94eef855a0f8c1974eed8a3a13ea774c3bb20ad3b9e2e781a09dcb074c923911f22053b8e85788730c153b86262841a9d7701144064eb78b92442483e841a9d6746a40e081a30f820682757c5d503451dc68a087709cf301bc8e54e4b8baa0682724c2250341391602280869c87080415248058bbe07640d8447f900a0c1223cc4790a4211fa629c66518a6465c01091a09c6f17ac034823b0906435a629c5eb00d219948c881b091530994823482f89ca48fa3d9d1bd22791b9603391f483871a748ba86fb10ae2092051ce7901461b9422484431ed2391472188a900de17cc0e082352396121472580631d5e3d8471b8c5118a610ac416882f21061ecc065813b000638bc8ba8e49027e390439e82e103860fec1b64eaf80c61214045803b019648bc3d984e5105e10aa725c0631d66392c8e9842a9153390c7228f6901461b9403791cb0be6070411a848500c622a441787b30196022c7764e439c8a3da405186e500de472c2f981c1046a))) (q (q (ReplayFast.packedGroup 6 0x53c05b80bb009608aa607c14d029e061c03e802a9817010405b4ba9a24a44225d3c25f01a52e961158537029614940a780bb016a013423a4b9f839602125b2d08d03460b7426b4b5f80ee033a5adc57702d126769198418932316dc0ec860a92e3153c1d8876092d740d41f7488380fa3cfa440d1a709f521e60a5816e8ff315dc947903121fd1fd611d91e91ed51f762428ac48faf1c0c27b47d589f6425a3c2c7850faa2aa413d8b088fab09e41408ab48fa3052c0b84785959a2a8c1438ac08b631cf430f458986be0baa212c1dd23790a3602e9117064907162618958832b027c551419180a21ba20bec05d085d05060a6814b009e043a078c40b081a114a06bc5db0e52183204cc14d029e16c48a54039829a053c8da40099aa236f44b58383072a08bc29b8525001231e410780d7008e11f401c828d0132112c2208d771ade170c0a040d792d6002463c80d70a6e14940be841308d611f4078417d851a30a42e18445087230d461681418cf2077c2ee8ee3032103c64b5800907060e541178c79041e41dc607858901e1035e1078383072a08bc29b852501ad03c60a58b5b18520144609842501ee2e9a06bc47b132230c204ccc65155500e61078194801331e406b896b005a0e0c1ca822f001200e404c80f1028241dc649414180ba19e42db81eb0bba41f2078c05d080a083c016808b028216246bb805300a2340c660817d03ba06443e887d50f0a1eac07880a0828319e42db81eb0bba21e48594099805a02641078d8f0cf207ac3eb87dd0fea0a3c11a87f900a232e44b88c8d2302346c09c81410bf2071466e83171ab11fe629b852508fa06546b747d78b6e14dc0a6852d0a4a14cc0a79083215e064467f90b71ade09962358418813314dc29285f7087211f404c907704c902661078589013235dc11a867903d60a3c85983330ff1099610781951915026602b85891aee02640f58239100a44ac85940998382345a01cc009041e25ac1c18395045e14dc292847b110611a46328d9f00a619e40f58f6902fa43a43e887d50fee0a3c11a89711922015c01c400992d600b444085c303ba0994004805d22f500260168008807300b40a58aab14d6233c2348c65013201443c280f1197900260ee85c300721f543d5820f22f60024052846918ca10ec6c54265910207742e180390fae0ccc06b896b005a053c21f917b2166017402d8c8d04ca346a441c20f07060e5411785370a4a11ec55548819102083c0408383072a08bc4418d79150d220e10780d712d60e0c1ca822f0a6e05342928533029e42dc02785cf08fa220c4ce93070eda136c5af81d11a2e32b4696846b09922e9a5afcb6316ce3194319868716c926761078d131aaa07446254883841e079c4414881828e2202441d30d16c5220606b85ed12d6005400b8383072a08bc0a6838b029e22a40e091a9133a42dc2e78ddb110216ac8e6835f1105267667c9195027a33424c8c469155522064548017029a053c85b85cf225a2204441cc871aaa1626235858891030e4429991a71105209e44088270831220e98386ac8f2742bc3fa428d851a014c0238c18851b30a40228cfc832b11ac55540d7872a0e2c06b907704dd035e4c8819501ae0a341c18395045e25ac5d4899d029e1e4c5af428d983235e40f581c10be6340a06bc1951322035c6bc81dd03be07042f98c3481af0a341c18395045e25ac4c88ba9133a19bc0c887d50fee2e7c0a780d719450a360ca8383072a08bc4b58991175226746288c0b03ba0e0c1ca822f029e31645af419587060e54117896b13222ea44ce819518a20a340ef81c718d2434462a428d8b8619bc016814b22121f543fb8971188e08f48f5828c832b149429b896b008e11f41c18395045e26445d4866f133a053c0ca888303221f5443f87f710da2e7c0668c8a973f08f41474883808e053c67e846b173e1e4e11e80cd18fd0656023819519fa11ac5cf823b174a33ca0cac04703be071c0ca846b1aee434468b4195838e170c021866f0c4200b40a58b5b0c7e220c3c98ba5032a03d46564ba9933a14dc2928c711a0e317461d804708fa35f42358b6303be071c5d44c5d83ba2a1a625c46b16c526464b58383072a08bc29b814d0a4a053c85b804508fa26446be8c71187611ac1078b6303a207ac5d4cd2921a236ba4c8c5250a6e053c0a690b708fa25ac027804507060e54117866f132231846058c4b0b822ea462a81c10bae17cc63481eb18b92ea60e88c6c9323053c1078c7308d62e7c5d280d713212e965cf852d071607042fe87831752192c5d24c73841e30a46398d17038217cc6bb81eb150d31ce11d81d116bd31b611d85e500b606c43ee9083223d316611e80d7188d26764ce8c7318d92676105820f1a0926464c8823d047234a24c8c5370a5a14942998c810476326a4b8c14f01ad25ae1c18395045e14dc0a68525029e25ac6a38c59132233d4108897108f6267423e497199ea08440a6814f12e211a42358d411a762676205802b030e343c2238c21039625124c8cc591a8e14dc0a68525029e061485b802b08fa34ec23588ec92d7325c1c18395045e4c2c0a6814f12d608341078c51030a00ac107814f029a083462890b70a4a14dc23e8c55072a0e2c83b8269188e267411c863b1321267662a839507060e2c2928269188e08e4842899c92d7) (ReplayFast.packedGroup 6 0x85a823c46b208d49ee82683ee9e8315249b54de99bd23d0493d8e089bd337a40ec81e51e5d4db62a483a326d703dc0a9536980d601bc13453679c1e3e040e58f469bd337a40e68df4a6cb4abc0b8536387be0a4c2005361a3ae010c00d810ea6bf17e432f535d8be6187a9adc1e703d607447c353598c824b329abc3b120814d5625c86ff0d8e0ac29a9c57d25b9456e1ed857722b64b329a8ce2503be37ca98fc3db263d4d3e7008e0f03a638929a6c2ad06554cae04b932aa69740cc98b52ff8762153c97f534982763762731c8b10ec50dce1b98e62a68f4d1461381e9186d4d166118d3903da35123b8cd391a22075461142f585ea1dc298ad3151c013b8e2ae8ee2a68735b46db81e31a194d066b68db703da311299fc61f221a17bc3be5253876241043e19252a67b047c78b533b8f9a22f467c53398ae20f6c66e812722b54cde7f59335a65a075c0ea8e24a6670b541cd533190061ee23b8c3d105f208fc3b8532f915e0fd4679532d9f1638040f08f3aa6570fd4645520b80d6482a994c2ad0e0a0cb2048c07301214c9e1ef8400a63f07dc134906d0182190498f8b5aa64b09bc13485f9264701bc8d4532187d205da98fd03125994c762618fd0a637459c4065319823e0c1286ec55d21b94c5e2bb90fea123152c2348760837b4b6484881bd00f213f298acdf3039a3892985c2ad03321f043ab930aa6270f241a083eea51715649455311874a1d7a987c7130f054c363678d16a6170ab43e083e30eb2392a972c5f50e4136be1dd8daf05cd4b1e97283a10fca4b1a92ec57324b94c1e83e88bea60b476c27e4de199f237840b350aba59a42ac5ad52ff8ec2419c64552ed8a3a4a4a975c75903f60e6a0ccc3bb03321b4c17451a181664682963c81507e14ade0cc86d305d940de2b89036a56740d40b35043829a0abc82152ad8a9e0ec495681528437041410d52ada0ce219a950c7e70f7d4a662538692a51f107497a416182c202cc975526f80f2070207fc0ff020a00aa930c57521fd496e82683f0a48f15648745233879a0d644b58c9aa3a316648e851e38092478a917c41f222d485e1c78381072a391a5e6c12117990ac615886aca4130ba4175804f0341436e38190daa3d30abc01551cf8da61d028e6c3bb2086416415885b49dcb156420e8ee509a546d687e83d7256d46862b08162a32b445c0078047212e11528c8c1fd04e5461e02684569c8f4164723839aa303012c773517ba09a0dba8a9c61d0d2d452e158839aa26b102c206844c9d47049c0b24e9f9d3e1cbc751512b873641640fd85b4a1bf0eec86f512592d643fa88fd03507d5445e22b844d00e2425a1bcc379048943a620e8474a1bf08ac168c2d1073543760848162a1730eec2b080b302c60b7411650958cb616d2846c1fb1eb141f63cd83eea0ef219c07786af09b13dc61e08f55816608ba79fc1fb0c55325e3e78c969c93012c7244ef1824e15c40b34ee58a5e11d2771c3bb021202cc0b14ee18c664b1a75bc109083a1362733c35506dd392e2da8d9303720cb26d7c38f0461367e116823103ee0a8a6c9c7010e1216d26c7c3bb052a06640fb822a9b17194432a85b49afb177c7724d798e9e437a4c8c5df132135de1d392ac9adf17247784d5f80c23d522c4c6d50b1135661ec9298997b157465e4c878bb2321a639c5b918e516c62f985b09aab01742164d478752496a6a0c05b1ee134ee01f8eb69a5b00f4770475180c2491a311c7510c450aae0c182aa9a530eb46814cf98aee33e266ec3d519b9324e1df8c9299170ec46454d2580d246823d1c5472541019e03387a28f6317443d84c0f881a303a690c0531c95346e1dc92809a2f158c97641a580a60692687c3db206640bc6874d13a53643741f94d0f8aee33e40b386eb023213ea683c53f09361602682d2b30425340e2a6930499ff15341f7904d2609041e08381628b130ab4084858899fb15dc45288b1206640bc3cd8169259a08f485e4cf987b61dca67ac3b10a9e1eec453815324de219a679c54701ee0ec40a94cdd8ade48ba668c57b07ca1dfa660c5530952161a17dc577206640bc0b382fb0ee532f60848cb98daa135a656c35906dd326e2b8812102cd325e22c85450a35324e3678766992309ac137808d24c132361d292549917153c0aa437389c6399a184c3e70cae1df20bec5dd006a16ec0be91530a2614348c3841a82fb00d443988712106442c20d850702f90c1e1848373060d201602d88048f6301443d84c878b6e485a640c06d217131560a6814f18a931fe2fb865c98e7176c392860c98e3107422b4c6da41206c2448c069112131a603a8fc498c3007c89a4c5981f203dc5374c55830a012c0154c51a2161b9261ad0950ec130961af8130984335e46878cf5039630825f6c48317d92ff65fe8c5118d92ff66128c5518692fa65fe8be90c862fe260ecc59186a30740eb8c24983331c460c8c1d0392309262ecc6918ba30d262ccc5918c131c663881e103aa33ca638cd13039633e2636cd5f03ca33e2628c1ed18a131a66348d210396340a634c1d903ca33ca630cd5f03b2344a62ecc1d039a306262cc1ed03aa348262ac1e303da3062628cc3503c2340a625cd5f1a0607246904c47988e078c0eb8cf2988f33e40e68d1298771cec8e74c2d8bea1982614c5d32119304e1ca83830296)) (q (ReplayFast.packedGroup 6 0x2aaa5b0d48f16c1528681990fea93f0ef40a591e9a0b247a41cd5499907a1602a46d03f06dd2d86560948d29322d829bec3a526fa4c42a4ecc8d074a413aa4dc5810f8a05a2a4cc277151d525e1aa83411519523ea478aa305062a22a4ace0302863b12a49c3a1074a2ae2a48c34915d5523e13c827d150d523613b8aa8a9174ff48cf8ef082cb0f5c0b253e98d8a4fa2681cd29209a4e523dfc55b1a050de604f86370f7e34a211fd3170f961fb4322827f03520de411f54898a4a4b52a43c18f050a3d1aa42c637013e085a9f8c2a901ea4fc411f81cb0f6d4fc615483a901ea4c5c9f882c8847f0f6c08f823e9007356482f8ee0847f4ec498b4165a066200c4048165047e0c0a122c6450aee0aa41ea874f04f6517c0f888b70f8e0912a34d05f0ec11fa69f68858848b1fa43bb94690489520e1cd830b04d12f3608f8bcca8c30f4ca3054518ba61b82066d451019a16d2a40c5d30dcd4f060108013278151fe2ae84d4a0a701ac829547d9e661d9a068c01101a14cfe008800f019d3a4e0d1801b0b3a0ada73ec5cf267d03366308025019939b673e8e6d039a3a4aa3dc78b056d51e615b839aa8ef1aa415b528387a64a0a8d0c3c1234144fe08f913ea8eb07647c041078aba0f040568106a8e7073470f53ab87aa4eaaa05c3e32815203e1a88f5285770e9c10382c30576203aa38d1d50ecd1ede1ea8577023e1edc0b3546f8e1604baa15c3dd285551b61dc90eca8d709047c054698602059aa33c3a50ec1519637f84b909ed518e357873ea21f17ec88754618f924c664039318a8bf07c41d3837aa6330aa419d9318a70b0f6c9c29274859b0cec166545d815a058aa2dc8a71dc10af63f2837b057a0852a2cc1211e2d515e3858742a8ab0f0c87354538ab2107423e545180460074066544fa33e351aa26d3031859512e19d8304a893166c37047bd8f7a351aa23c049021951168328814a8871aac25d82b684970a4c1ef83b504954f261ed93c8a8830ad4196543f87c641b29dbc3cf276d46163a391850e9150f67108ed502723c8aa1dc5a90b5e1972a1cc021002602daa1bc021016d42ae819902f215541ce35e854701f241caa13c39f284d4eae2b793aaa86b0eac7705433a7fa419c3d1507d876241f2a18c34d24f6351a83ec8b7117e414483e542f8e161d1aa16d0d10e8d50ae1b08400a853133408840fb824603ea820c7bb1a8d0afe45287b90752410415f8866a81f503c4095427879e50961a783eea84740cc8178b5b259a03043208272a8431a8c38c541f87721db2987c3e5261d4fce2f885b49a071b343b240d1801e0342131c2a904c6340a89fc3d3100640cc1818165034e0304134505187624fca66ec20310111e46828940281f70f5437c913f19b903ce07980fb0f21203e40788b10eb950761e683eaa83706dc1345419863a09a2a0bc1f720ae5056115804b2827173c0d144b5856a1b1425a54118e86172c3a3540fa0662d6aa06c1e51f4d502e819902f1bc20e3c855424b83ee419445b87c72155091e1258375048d50262e5861f0b4a1b82a03c19b0a5e4312828c7c311624142a02c6d10d8a4252a01c54f1a8d50068208f53058e219a9ffc6d10e914ff61d4854901fa054a955c54f01fa4aaa9fcc4b327f14fee1e483eea0cb1eec83250ab87b642aa9fcc6eb09f54fde021810c9de30f4c7785065a0ca322a9fac3d524f1039e07382b69d5f014c75753f38f76229c82082c510cd4a0e0938571060a4a0c0b35327852e4c9a9f8c8010f914fbe0c78f52a7db22bc1fa8d46a7d7004c00d8086a7d31b442da4e638a9e0ec47318c8aa7cf012c79953e58822102c26953e38096012417353e1a62e467c69452a1a542204a9efc3cf24f1425632c9094a7bb0f24378857325b60dba9edc11f1e114f66007810ea7af0efc3b653d585d6013c17453d3a0624c5a9c9c15927254f4600c800f01710bee1ea82fb0f714f3e2bb83db02cd2d6e1ed8b5aa79b156423e852f09b54f2e2d2861ea7930fbc81a9316a323169c2fa919100554f1e0eb8e00a1a7096486953c5886211529e1c1fd015234029e0c0b902c54efe2e785cb05d94ef62428fb6a7771904060826ca77312cc0cdc41d21350416082819b05d94ede9838774a76b06240c3826aa76715f43c14e519f523cf41088e50a7634a0c1814c6984de31a413553af85ce4e3c0d053ad80d63f129d5c6f90eed4ea615686d30d8e392a8cec75923394e9e2598559274b10742695359a05e4d643a783d3206640bc5ad82ff018220240f7826ea7470f7c1d9840085ff0f542bb8cf905fe059a8a5c75722954e861378269273f17e48d4539d877e4aa285ac55921694e6e3588786843715841de821aa733475c8e58162a45b1bcc9165397897614e29cac3a107e14e3636a855d27194e4e9c7911905cd4e4645287609bc315dc1ed9033205e37829c7c2e70ba60baa155c2ab0b2d4dd60f89374a71b042481d538b8a9618cc3b147b78f921edc0a45389917a1dda9c3c61d0e8d4e1645e87cd19354a868178cf884334a8410c5383879e0fc29c0c07302594dfe30e8748a6fb40fc1f8537ba07e219a716c35b1c594de62ac8474a6ef189c1cd525381ee494a9bac64723694dce1f0840084274a84109537183c63dea731c7c31cc54dbe6fb8de703c637f29b5c5310a4613523dfc7bf0fce) (q (ReplayFast.packedGroup 6 0x21b2629c7590eae10349f9471f8096089438f47db80e61f6a267c145182906c602d875510e2199488581b1085e08d426f84cf1aca22446298c88aa3319ac61c5517827a33626bec0611af9545639487351ad11fce14787f30fee199443a8d250c1216e469755139a3e01a46c655118ce234fc2fb8d4aaa1f1d643ab8185081617542da550d8b7e130c2328414aa1716ec2dc8d80aa13129486b499d88ca17044ce84a2a2130834884550780c2074c11c8c6caa0b0d8c9935503893618cc61a5179a2f22d3c31d8b18a2f318dc31a8b1c8df7138c2f386fa85ab0b548bc550188ca170421680010831506616e915898db177c63653e78aee0f6487e864b0f9a4e229bac38f28314cb63228d78a63b0f342b690f2a55303249ba51df875e18d461a51318ada1504a4d50cb877e155495450b386864fea858c3e10efd3f4601a85c10835376616f93e690d7051c0a28dd88f5b4cb40ea81c91be50b0616082c31db91e9609f8de48ef3116c23d469b83923e0209bc73b0d3604dc2248e1a826f1cec898869b0e7604dc21d8fdc8ea31c2c09641378e7642947c5869b0e761de43ce8665221621b426f85eb0e7604dc7d781d10ea2465c69290b11d2d04de899886d09be1a6c39d84451fca48a42418e971fe61a2412f80d50e0a04da3bcc779106a1e942228fe48f4b21b426f92291d2e01cc0a191491d991de62f5805d0fc61eb43bc8e9710d63ebc2228fe50f4a395c5cf88251ea52e7e0198b9e9053089469047a5805e42cc04581cb1ea634841008fef08d202923bcc0730f5a1f8c3bc81d103963ebc7a984451a423f9410082251fde395c234802f014a022406747798286465c76682f321411a6e39d869b1f5e3f4439b8ff52196386c8cd88290f4a00d43bc918180b60744042469b8e76432c70d869b226304f478b4825844a460234dc69b219610dc227469b8e763f4439b8ff52196386c8cd881f22164c7430d8723087e3f7434d886d0ef33e2c09e90a51e2d1a6e70d805d0d1a466c4128899103e442c33285c51ad635b42f784df09ca3c5c8528f8b0bd644c47a9926b009e068c0d082b905c60b5410e86c307361a6c193872107ce1de47f9813723be3a5a935ce1b02863b32898c1cb1a7649ac0d850cb8e6e1cec98e8fd11fea432c2258fe4a1971714a8084df08863f742728f17214a3e2c865882d210644c420a50cb88863f7491490cb1d2d54062e284431fba44c420a881f221621b47c590a500de3c5c8eb813b1d9944c62328fee90db17ac898482788d600ec413886c9c4f078471354ffa4b6409a96dc3cf0ade4b6c9c1531da63a3fd2983d307254553f62a884d2a9f707246fd54f98af249c2a7bc5270b0d53d60f381e11e8553ce2ac84d2a7b3006c9ec54f18aa2495a5b3c63716cd52e62a9917f0b0d1d9e1dc8766a81f155c0b1535b8aa240ea9a9d357233e059a97ccd47233e326a366d40f06dd1b2614393948a130e941438635251a4e521f6c543297214f453c83ed0f7e2a021f6c54329e229cc284853d14f252e49ad876914de0e7c1a78a7707da4be453f43ed94e62a141e79279117e51543cd8a6b050e0fb2284c5430a7a29e4a5c853b14ee1d9436b854329e229cc1e6853d14f2230c46394b90d921b6c3668a6f15020e7c1a783ef102640cc87e850914da29ec84a9352a9e3150c29e8a79297251b428a8a80a9df0ee487354ed87ce1df297cc5430a7a29e446188c729724d6c28492f914f553ae30a844ca2830f6c93a4d598e9e07c48a08d58a9d30ea40a954e780ea4342a6ec3db02d54ca61af932882fb01740be4eb78daa3ada751c3d31d4549761ec925c8b130ef42c445b18b9616c297ec3a925f94ed61ca8383045d1f6e03487da98a701cc6294c91a76a3242682c3a71a094a461d29290a58b0f5496241c38e4e070a61ac54118694f961d194dca5f71c2c27b4cfd879633f28ddc6d527ca4bec06c91bb09b153961d7875e927f15042a1893ea9c70eb40aa54e183d2079c0ed8deca9bf0df41975221830e4882a6ed27b02a9536e70381cb1ef153663dd8cf2a9af174421354d5a1fe2bf2a69d06710b553461e68c9aa99f01e48a4502d99ea322c1c7902ca99b216c55454cb8032003c05a47c58f8a1602a64c5ff0b69531e54783591539531685284f69f2b07940e58f948a4314bc29084d6a9870e1c1be82e8a983016c39554bf8042004c05c40e581ca043aa5ec1c703ba37eaa5ac185296952ee6f482d11a8a308c9a3c1d91a214d169a393449cd701d473554b98a82150c54150dd877a4372157c4b7055d4d6e2a1853f14e933fe1d68cfea68f4d1c0f381eb1ac13dee9ad8f7aa96f0e8c0aa54b5831208aaa59c5410a7a28c29c1c3a527054b4642b86fa9cd74b447358f56a96314fc29e8b12a95f381c0ea8f78a95b172c2e782e8a957523c57f54a9a06a4e52365c3bf0d961db29add35b2952074c0f48df6a9534d6c6fe81cf1c29529e46982791199492e15683e506550abe157924aa4070f341f84783a4061e0c1b5536f8a8214fc58e4e5f8a2a397a895c3bb22554cde3dd8d288f070f943c147c58f8a059a168c2d905a149163aa82ad24894cd699b9335294e07340f2936ea94f37ac0ec8f30a94b174436f4f7ba94a3dd47bd81ed1be95296a528e0903ae380aa52c1d903aa3e9aa51c07300ea4d32a47cac304f2) (ReplayFast.packedGroup 6 0x20c6298852309a6232c2ee80a1064a10a45c48453008a1afc41891f70e5e21c4903910b17ef1b944068ca890631774665916f103e442c4184b89919602840be85dd1712130c6b38c3f0e6a3aec8818ce918a221c25c4c8cb0a62148c26980a1064a10a42298ebb085214ac29884f91712139466c87350e922e3244dc5d32a5520ce2e982e505be4dac37346fb987207ac6a440a1864a10a42298325008a02842e982e52a56438c0d087230df6226c2dd8833196a075c0f48caf196248dc1128cc51992313c643803b208d226e19280450142438c37d8d5703ae468c68c48338142438c0a28d6c8df73584406813f19c5028619285230a62134c05086fb10663aec6714833827e358237dc6bf19863aec09d8ce2814314c429184d3008a1774a8580a11b021bec418c6e5101a33a237dc82d1066420c43b8d2d19961afc6b381d703d21cd46978d4d246e36ec6438dc0814345a405086fb10621774372882d210614c429184d30d7e2ffa418c5dd0dca20cc43b8531085214ac08c84f90e5e1d5c1c6875507260cac39085f51062075c6b28c871ac520c609f8d148df702848b4872f2a1614c429184d3008a1bec4068cd303ae336237dc5dd008a1d643aa8bf71d76339435f8ca922de420c4398607190e19a48378ce6814345a4a8585310a46134c37d88310986131c6c18cdb196e028444d4831a2d21bec298852309a60c944184bf7901a336a418c72f1062391242bc4e31a6120c629584290a6213dc0368ceb09c62fda37dc52b085214c427b872f0bba148c269832509ca1b9441888570df6130c5fbc73f17ed1bee6c18d190d3a0c0437d516980de3912849c7570eaa17f418c87189ec320b48418bfe9a7b34f430546bf808a0b749f58112800b16ec34e87250c0e21cc8418895234a106c20a86bf000a30e26bfcebb08a5226e68c8d5700d2226a5bacd230dd60e341c98d61065a075417c8b748fbf32646bd80630b761f7a6aac7590eaa09649af4d3d988a300e0ec8d3497ff372c6c49241199d2f7e0278f609473358c0f68c3891970c946db48b5a35234d23b8c7251b950c9651c87712a4a22d42e7952b119614ac21485310dd613dc2718325105a420c5ff8bdf2336050c6ab8f65196d2f7ea9287710a5610a429886eb09ee28e445a85cf2a56232c2718bff064a20b48418d811ace2f7c7b284c519952ffe39681e717252f7e7e88bfe919714c429184d30a5610a437584f71a7a548c6a648b58b9e1d643ab81850c2a16d429584290a621bac27b84e312011dc651c95250b9e1d643ab8523030a22d430a85b518c2009400b941323761dc469e8d830e76300c6ab477181022f7c39b873b1aaa42943b888cb1806074468a47719a9a1dc40e24d55828e545a601c1e711952f7e5ef91a906be051c6b44bdf9a9e300c69848b5947254945ef84290eae14ac3aa85311a7a360c2f788b51aaa34625efc5310a46173ca9584d31472549421487590eae14ac3aa81851b9a17bc45a85b517be34bc6a68d5583a245a2601c1d111952f7e26188f8947354942e784050a461d4c298868d2126443430f935d0bae17bc6bf952b09a62ffc3108bdf180628e46c18dc71a62130c8cd817f17f22fec9cd881e980717042df8d809473188429584290a6217bc27b85d70eaa101427183251802300c51c88330dda21525ffc5310a46134c295842909ee36ec6bd952320392f7e29885230b9e54ac26995250d1a443430f85ef1afe175c9ae93f3080a18845ef8d811a32360c2df817f064a1a7493e4bdf8b9e1a3430f85d71b961d4c3aa84c32336207c8858d550c862f7c3198bfeaa571d5c3a982e526d61b7a6bfcd7f1b72370c01a85c1064a20b484191751a5a37041728cc8a1274fcc34685cf0eb21d5c2918753030a18542da8c61004a005ca0991bb121a54b4a9590932a5f246c31988eca1271d643aa9092aa5b1d4c3aa8a0514ce28dc3198d7b098a130c66282e51b7554ae32188f2aa5336248cd8dcaaa4f34d40e88d52aa4b112c622552389861c9c2718bf6a7e714d4291882508f9225e29a852308e91eae62981850baa38f46918d211a8a07449f940a58a6a148c414847a8017224c44b87870f56002c05254c98c4219ac31f54819b6e314e0c285cf18a51a2e345865c904334e46a687310c1e208443950d98eb21d54334866b0cba352a849c65d1b7138f63ac8757081a53223d4c40d1b39001631780052355035e33e86711a9502860279092811310343ac8535073214ac2918185011234c488785d31a4e34bc33c919b0e5e38f2044c5bb006a1d5c3a985db0e52035c9038873195e420c16e91a522ea12fca408d2e805f543c2fb8d2b0a56102c0c285d50a461d6429a8399221e34c4029872921b221cc3d4813d0286334c65780e100f60b7408690b7034a05440ac80890402315c01780a0aa371d5c3a9951aaa3f1cbc8814609aa1e175420581852a3e1822a90c72f1b0146962dd91a4aa2336643928d9a8c131824305867d2a2118263ac8535073214ac2918d431b1a369c88785f71b52369439286730c11547e2db85b91b7554762ef87570ea61d543ce8333221621dc43680d50cd2183c30587230de616e46e3951b85be51429f9c2012a1e016c6a285f71b6236b43fac66f0fe945a63ab87550e2e1c6426f82f322d145de3c59176a57315dc95c5169a2d2))))) (q (q (q (ReplayFast.packedGroup 6 0x163484185c10c5f051c6ab8d6722de0b9465a45c19b5636fc000849f04ca105462285c10b1b176433585b7030a21cc3058607132207b468a8e3d0ba61cbc6b34265893e10542ec8dbf0cd616dc2c6887310e2420c3328d530c7e04d43178c2b187e09949208c0d0dea3052317c63f210636fc2db862f1a82346469782652482315c65786f5844a5062317cdbf210618fc2e085b71a5e18bc11a88048c7f1d5c3a988328c5f360464f826500ee451463a45c1a1061abca94458d9b7e16dc30387232a3636fc2c6872f187e371c4c890931a5d1636391951b0ee1127e20a85d91b7e19ac2db80031ae234fc617849f0b1a420c43989910c0e347439190932a3654422c6c26518c608946ec91591b320b749208cba893f00d42ec866b0b6e0e141c98d5b03da45c4439908304ca441c6318463044a02ec9c99158882b000c2208d9c851f420c3978873190d00066d5832508820c942ec8dbf0cd616dc0008c2b03d6182c4388665051e346409a81471aad0a3e11d8804826b14ac29885ff23b601f48f983190fa900066d583250bb236fc33585b7104e10541478c0d1bb230fc000908310e646cc30381350e461c948498c408003100c2ec84c322ea00140008c41113e420460f428f8cd61d4c3aa803503d646cc439887521061fdc1474415882a09d43019345236621cc84185d91b7e19ac32085230a623f448c98c1505ca134c13a86911715105613a8603268a46cc4399083082a45bc2618c1505ca30fa20bc2350476220c60f4415a36621d43fb8873210636fc33587530eaa00d4147d107153e2a8431d8a930c960a3a192c0031b3907168ba90792a3d04d60e981eb0882307a050c62f0f0d000e001883080cf1d642f687550cb9000e6c481c50eb21d5c3aa8185082e019c2e785ed18c216d400b8ee70cba0e5c1c286690d1208bc6df84651aa6000c65288a92a4e472c62240679b1204d42328dad082e02846c4813508ce10542ee8465093e19a40e28d490df6019c0f481d3090a358c69387df1056438c80e87251b75028620b8d89026a119423381c50142225c3ac875512a636b46378d27044a392438f81d722b2174c64c8d6305ba3d84192449f8eaa36b4637849f20d2392209ac4171b12028421481350b1a1704065862d08a117066d687550b82097c06a45c19aaa348c2e08755192a41a49148e49105a31ac84182648b1b02842148451008a21bc0508135112e18fc20b858d0eaa41a45eb8e49090a1bd4624463f8cee36fa2c6c135082e127e20a80cb8eb20e5c1c687550cba03542fc8268800717040318485093e39cc4248847000621f4841910b0f5e5404065858d04ee18fa033c5dd1932106464285f903d607a46088c891056438c86a8ca1193e31f4392926700cd10560e288a9082a34440f5862d183d10560e281d903a618b4611413592a2105c6c481c50142225c3ac87550d32254c6db8415026a1c7c62b81d90c5a303209acc831892076409a8c10882b16ec2148325105a11448419107082a00f425f8ccf18f605649b049518cd2028434c8db70deb1d543ac841712a6362437a913d210621cc4a8495384b217e433349519b1216ec2ee8ca50c5a34f237ac063090a39da20ccc95190a074c64144179b8a02846c488970906105c20c89511b5a19c45eb80a1112e36242148417090610644a8845108ce31bc09a8e790de9106605088971b121a3c20bc4830eb21d5c0c285cf082e16d44f484651b7d105e2e784830eae1d4c2f9861312a2349c899882d0dea420c7248c6f0076119c20b84190c2a12fc2e286df1b751bd61cb838d04d61bd24a8c4650cda2f5a37acd271a9219d411d8bae8ddb2f5c4f486130b691afe234849e8c5b0114437432580c612148c741c59b12028444b84050eb21d5c3a98755030a1afc01e81c50b820c942e7883108ca2e0c4a98951170a10642da881f0bae18542f685ef0c262e045bf866d0c5a370c3768786864b071435f803d01de028444b85230ea614c419285d309b61bd42ee89591b4e13245c78b7d0c66464a4acce5920f22e2237acda11b6611942648b7c864b07142e086bf007a028444b84050eb21d5c3a98755030a0c944ac8da108ca2e0c4a98951170a10645bf862d0b6a207c33685d70cca36c43c3912d0bea348c6da86f5232d256619281c50142225c41884650cee2dfa192c1c50d7e00f405086691b6e0c947248698864b17042ee860b10e6420c72c826518cd07160508dab0d7e03bc05084290eb21d5c0c2936b038a174c44d84c512b20c920e2c6bf01de4dac050889708522d640e2844c96b303bc1c28523012e119c0b18b7d01ee2d6235fc5230a62333c17284d30d7d2e262ee867722e104d611281348d7f1afc418c0a11b55099601d82648d7f333c172883108ca119c35f81c58b9e1d643ab81851b7631bc7248d49038a16d42f985ed1a4e1e2671b8db88d7f1afc02780a1085211443c493eb021d1e2623382e5009e021c02a806b02b2317c63a8c6b18921cc424287889197472c63746bf814210a435f84509063028444b8a90864b53ac2da417d8c3a44d2050c0a11196177419282e511361c8c418817d2206481c4388c15221601142ee8bf690630c941728cb7106204ec66d4831864a0b9465b8ebb028630aa192c8cb0bba028419284292a1620c4a90860d10e2442c3728d7f19b5) (ReplayFast.packedGroup 6 0x8de1cb838d1846307c61b85ed04d630f4241823b0c262eba065c0cb046e308c60f8c3d03a638da11bc6030002015c757832502fe1e246a4417f80ae349a065c0570196349c0008eaf0c060c9402e950f0bea015c0188d5302fe4602018c0010baa00c480e8cc50e562f7c6b1417f8002543c2fa8d2104021e743d083330cca442c3fb8877232e349443682910c1e08d41a186f32a3a35a2065c0012a1e17d4320840500ae175c75782b91a4208042ea874b1846307c620817f03a601a43958c2705be2f7c61f8c150d3a1c9463985b90fe621cc4388237112a46ac88586c10d8621b48998547098213ac240862310a1015e1a38c45093e000402b950f051e09942fc862d019619a420c8c8f1b2234fc68e85b72a0d1066132800100ae18b406586692a1e17d42fc849f0bae17042428c831942325420c80690b6e182c438910b23151706000950f04ca17d42fc8057051e014c316880d071a0e5c134852b072614c428083350b822bbc37687dd04722c8c0938cd28ddb320c63e8301194117061c68393066a34446a78cd509c60c045e4426580ae127c24982650d261bb431685c1164d1bb61478d9700ae127c249869304ca00042ea85230a6210f46c88d3f01122e1c0f48d5b21c62f7c6cc8cbb09ae1a2e2638be68113000421e8053090e022224fc00100ae0d1ca8785d70c06314c2f685f30d16112424f45c1890a120c64e449f985e308c61e8c1f0c42120c11d88892265015e1a384930002543c2ea87590eae061441480a500ae112462985ed185e303461e84690cda120c3764057892614ac291858700023abc24980a521ae18fc02b84178daa1d2202bc0010926029486b88290dea18fc20b950f0b82015c2fa849f17c6301a37ac001082e124c02984552346124c000950f0dea17d434746fb8a560e343aa83930a62203419584f90e351bd60008493014a435c31f841710523abc861849f163611a46318c6b18ae31dc62f86bf83ae46fa24fd5151b6d105e0008493014a435c41483471d5e175420587590a6a0e642958523030a38f4887843d183e18fc6068c37184e430c234951503ae2e021a3c4930002543c75785d51a42102c3ac8535073214ac1c685230eaa0e4c0c28081082e19a424f82751052029414c861321ae115431f8e3d221e0cb486186bf08d22c6c5768b11163e2a4457f834727b91afe6358c5718ee530462f449f89260004a87849f18a617dc349449f8002543c30980810926115220bc0810926000469082012a1e105c24f87ab0d16115429585310bda17bc2f984f70d7e1bec37a8d3f1a9e120c2718bea8deb016c37a46fb8a5614c427b8d1d0906215c5f546f583a21fd235fc52b0a6213dc6a58d971b8634ac0e886b189c62e42345c67b0cda35142f68d4a893f020424980012a1e029486b863f0d1619b424f84550bee099224fc5ed093d1a2e0008493014a435c31f8829082e543c2ea840b030a1a2c62985ed00ad1a2e04087590a6a0e64295852308aa38f48878b751b69105e33b86030102124c0008eaf0baa061422a8e3d082e20a41928a9a882f000429185350102124c301867708f6435c31f9341082d18fe00085d500a6148c2988b648c7b2f7c26b462f980636da2e0c6771b6d105e5bf846918f50c96040839707320e349a281eb2975099633b866d1b61015e63d800508d22f5a002cdc509063672001c057010a1e7c841919a8003000c040832518a6000424984568007000c0028c531b3900160028324811321bc6474005800a099461c8071119618bc6bd81850eae1d642068db90bee16d42e98dbb0986170420b85bb0002124c44b875508ce44f48418873243a06143ab8759081a17dc2da85d31b7601c430385df0112349a317cd7b0bb2000433885bb0b82181c4399083227a01c446545c18e46226c3978dba882f148c298936b05ca134a132cdad000b0a3c0024089830a38f42e991db0bfe425c044872f24322f72044c52b0a6247cc4404005800a10340008493112e1d643ab8185186e30f461586770bee11942da85d3187e1cbc044925110e6420ca864089986e177c2ed8c1f188201f483091a7268a1a645bf400580021884336828f186e30ac2db85d908ca00146118089181a1ecc89e881f1046420c43f884b10e618f492882651822105c60f82571105105e615840302fe075c3c38c270d6218fc61f42658cda0992044c001185639242e98089187d0016000828f185611942018c370bb216dc3368641081a124c44b8397071a1d4c1c9853104ea105c4138693175a30345bf8be50b8209ac025934500ee47cc8d38c910c7e03b46208c3f05ba001435e8bbe8b832dfc13a8641072e0e341378883175a08f420c428f80e23912132c4870d7d0226147950c80030c94a408d891b5600040444135901a337a044c0031b3a11046224001864a00046d58dbf0b6e09946e287590eaa17dc333865d082a08d43348135011207ac9a340898b82022468845c180b631b2132c0011b56099420a849f828e359220ac7590eaa17dc3454265881a36fc3ac8757030a10542eb85b50ba6127c33c85c1210609922e0c60301024d14439860f0b1b1cbc39a8d66893f180c0409345006a436441044158c0602049a28dbf0b6e099484188730c1645f433c90d90bf63eb2132d19b0c5d00066d5800104ca127c20a8dbf188a)) (q (ReplayFast.packedGroup 6 0x1554a0f402f80a600046079308800314c429587570eb2000420585d52a1e00bc01880570112357405084bf21ae02946a180cb1b4207a406b85ff225a17f46c68da5253236a427b86730d61035e06b843d028e30ca06bcd1f03d23634a8991bf113a36a42fa8da4819700c40178001014212fc86b80a51a8602246ae950f18a617bc2f98d8d1b5208cc68f40a1806200bc0448d5d0002543c295838d072614c40508da118a617bc2f984f7065a04fc0a28ce1028e32fc6408c32814300c401780891aba02841728145197d0286018802f00ae0004a878eaf0572369c2dc80cb1b4a02846438da2814300bc01880012a1e3abc15c80571b4e16e41c2808907260bac3018d5d10e621c444a910b0d861a746d485fb0bfa363468f9513027e075c0d9886d19c20bcc26f8c8108a9022602b802f0062000475782b92a1e175469085230a620b7c5ef8da709ae32fc86b84c7014a46846a180891b4216e40658da50ce61a4c6a18337070a1d4c050836306be2e2c5fd8b5d17a22f2c13e83b127f651145d940cb8bee17e42fa8d8d2a26032c6d440a197f22e3433981d31b4a17e468f4089805e00c40008eaf05be369c2ea8bdf197e131c291853109ae015ca8787550bda184c30a8be91b49015e01780310002543c75780891aba0b7c6d3872f0e4e015a044c72d0e6a015e6d485ef1b4100c6044805700620b940a384ce80af0004757803105be0b9465a80570113111c00040578286309a018c0011a4200c42ea8bdf0a4614c426b950921ae46842398397070a40f411740318002111c22280570002348401890d7094e118c21c8445088e5424100950f0baa102c3ac87570a5614c40508c3f184e30bc61c87310112075c60f912d0bfa30f43a284f7188254642718c00811330fc2dc8c270e62175c29585312492022443985f510fa532461e40a1828e35b2044c74509ee2e345c98503172900c6000950f0bae3abc15c84bf088e111421c8031184e35846b38d5b0e5e16e402e80cb1ad217d42fe8d651a2a07648fb889d10e234e488581b10dca3362018c0010872111422383851d5e0e4c17581032a1e02242fa85fd006216340a38c3f185e30f460f85b9027e075c4488c170fb63042044c001088a111c01880011d5e1114861841d0872111c25f9515028e14ac29884f70002543c2eb8eaf05721d4c61c8c3f188230bc2db869d080a138c3618be1147a3014050889280af3584018c147186d00be01880570002543c11b80d70bfa04d411b80310c0602240008eaf0eaa099406b802f082e1c6a192cb7906822dca017c2370002543c06b85fd0e1217ec01780530df5099611b803100ae099439a8d6284cb0004a8780d70e0e2a7206bc237011200c430180012a1e3abc29585312186035c1329515172610c427b426581ae02240008eaf0062180c11b90c3005e015c295853104ca10f46ca901d1b7213dc3948bec85230ec4827897084cb08dc01880570002543c2fc81359a4e075c6b140d7826a035a11bc089005e00042ea85230a62438c31e4135805e10f400040d780ae3654271901c811300c4301802f09260004a8785d508161d643ab852b0a6210f486b80a5046e44b42fe80d7253213dc09a8b871722022414841358a5600042ea802f087a14c4a8782370bfa13dc01886030926435c052875908161d5c896929901ae014c132813517ea0c946a581e91aca438c5ef8dc1098e3322192c02f04ca02262418088826b0a442418d9b09ce04d2148cd9709c6370a132c0310002175424990d7014a08dc3ac840b0eae44b406b860325322c9a11bc4930002435c05285d5005e10f401886032a1e0e5c1c6823701ae09ac30092990522099469f8d111a96075c2418d3917ce438c5ef8d4d098e32c2148c6eb0ea61d545cd8b8716d20a44325870721122e5c3978dc084cb000401886030926435c05282372532035c2ea802f087a074c1328d1d1a56438c5ef84831a5e1a2c65742918e961d4c3aa8b8b17362e645c38b691722151c2b9864b07b212c46cb8777090248d211bc52b00021754017843d0a62543c2fa84f70926435c05280310c06015c1c68755072608dc1928cc505ca2f7c2c6832d0e8a0a441328b9316ee2e7437c901c846f00042ea802f087a543c2fa849321ae0294018860300ae175c75782b90eae1d4c11b90e30e8e1b7a192c001005e10f424990d7014a00c402b84c71b76438c14882651b2a358c69391bf20390a4669f8d391a221afc6a7426583a607a468a42379b7616e439782370cfa181c4388d951a4e40748858069231508de69f8d111a9e05fe03480cb8d3a462c89c86c2806300bc02b8001089236b2017c057019600bc6ca8c531b5900be06580571b2a08dc249800102fe061400085d51c7a180c13282371d5e0c94018802f1a2100c6000950f0bee035c7578265030a175471e8603064a14ac20585230eb214d41cc910f046e0b7c06580570926175c02d8031010a0ccc43b860884cb015c61c423780ae30e40a38d628197015c24980012a1e10a40658829187231bc11b8d6304ca36e47ad8a3903aa36b42f98d2684cb17b422a42378002124c0bfc0a50c7e435a065c42909260004a8780cb0be61152065c0cb00ae354c33e86751b720004132950e8197015c6a480012a1e032c11b805702fe09962f68dac82ff05fc02b81d10f11) (ReplayFast.packedGroup 6 0x10442c0885f114e134c35785228d1b0f6c64d463d8aba103c205847d02b21fd2291c8d112361504a724473a62a072c0f28f9a883341d420c81db03be071c7c34419883207249b8440d928e257c2b691df12c906c61ec8d5882fb0f843be4135875a3d02078c1db1ed100a61198907005203c409a817d0c7a368a09ac0290a461b62078c5230db211ca014c233026a12b4207840b0a4611f411980290926241c20880f1120206c40ac856d09aa23e429e887c83631a2c1cb838d093e005c8d18272826b1a2c24f80290ea604d43d48ca51b8a36fc24486f480530e5c1c6849f0052007c00b802508961a2c0d8868d04de488447641b1893e1a2c2258001081a23b40d885b1194a31146868d9d1b8a35b424481e112a906c62958523036123b6000849f081a32946228d0d1b3a371469a81cb112118f600b8025017200043a9840b0dea23b47b48d750c7a319a476c49511d91bd650b89e90c7625da239c7530a4611cc37a8da291af0e5c46b47af9ed252f4a6d41b183621eba4f8c3ff266926f60ee81c703be37f24c8c74d0961127e24f89858466241a4bfcf311e7a07446f544199eea07347d3417d82fa10624b9d11f29a1256604387ac8fe70ecc3f94953841a39324a8cf4703a73db40e98f3a904f299c4de87a3146d127e413849e926b51a4966490d879a1b2237ac6f514ae261431b89fe9203005c207840b004a02d423e48f394ae261452e92cb12c9239686f840091af000411545ad875a083c0aa44eb8b02143c275449f8b5a169c24f865c919700041cb8385052608aa360c2930d81127e119890710ae1034208849f0afa13dc119890710ae1034014801f0822127c27c87130259231e1d28ee0916b534481a8d72913f0ecc4244473881e102c249847508e5215e44988e507c24b9c42b489d8a860e8c98e489b8a820e9498e4897a8b6205244ac2ad275d224e1f49262900b0f9c4024889a66e217a440c4950b0121fe2a0853f13fd21f62c0885d20661e82413c8270a2a245243bcf731f9a071c7cf4827803e005c043882690e3052c2b0904890db0f5c97c48578a162402424c363080120ce41988ec908f0d743164833892a23ca418c49708b2470a416c10d09b5209e30e80f090470d341f74793881e102c3c9482183e203248da446f892e11ba408c55b25a9201632b826e8fef40fc6b944b18aea12c464b94d08feb102c208947e8fe70d7475247df874a48ca3ebc3b30fad1f762af939c867b0aa419e86f325051f6e82681528faf0ab41ae82ea8fab0e9498947c5855a0d743d9c3dd0655182630e86988363182482483830eda102c6c2814b0822134c2618a31036224d2304c40b1b120004686803f081a36742d3801f082208cc26991750986207c510910b0a2a142c5158a1f10da182445a47af881e10446e48dcb0a711eae08c86eb09f91e8647990fd11ad1e4e2b080b308f90c461f2932884670c4411947898f820db2303c0c91d4108ce11985550c0e0e0c8424607898208cc3a986068f0f1e1c24484831cfd1e1e7cb84851d011dc668d816e8e8b1554395c57b0b0d08ce39582330e63246c0d888c68467052c2ab82328e5b0a4c83d472b89821cac3038dbd094a54bc486472b894a1cb44f48a0f0e56285a396c5ad0b4e1974206801f004a36746e28489019e3292395c6331b7d1c962bc84f68e3f417c64646fb8dce1d2237ac6f513ea18ec4bf46f58c6618d44b946ed8af213e231fc20b0c7e46f2360c3df22290a2e88e828a8b87170c88446bf8aaa1ac62bc85868c7b084431e468b803e0094067463f8f260a2a31ec46b12e518b61d993728c47243448d863511a1181e20784110c0d182e2b683d30f891826206841125f5181e2c285830a710cce19993568bf3534c69445c18302060c1bd458d876654122b3c281217908de2a7881112e106ce447867e836306c40d98236898f4cbc4b84237846e23e2188c40d003e005c20584ab010e113a11bc2370622241a1a3c6af25590c46263854f0ace16341a381b10816217c3dd88a706224d5c645886701de025c35793cd11f116360d8858d10be1eec4538c8b08d625c22c6c4c70a9e159e2c085690ace145450945678aca17e21a3c4c70a9e0d1c2e085810aca159a1a3c1b10816217c188834713d9159e20684110b02159c2b589f10fae28120d8c58d098e06c42a7840b0c0e18241a3885f0c16241a304c60911f1182e2fc85808c13181c2c684c70362153c48385f90b02536442f4607898e153c2b286070b02217c3dd8cf308161594263854f0c0e160442f834711f1181e26381b1120d17e620684110ace15a42b58a0d0fae286a2e0c51513f516de2b48a088b1b245426381b10a2a241a0d8c58d0b0a06c22c6c40b1ff513ae2b48a12899f0f3c1f744c986ae4f92263c4930983102c206844f003e005c043449f8a2a142c520448187621eec45390911915106628a841888e711cc4f4849b141d11ce24a849913e910664fd849514250d1e3dd88a720ee4d5a199d06712e10c463dd88a726ae13244334237881610442a8823709aa099635780ef255908de205841129f908ce3aa857b209106ce26184c5255906c62058d851b12160c8244135894e44d2081c73d0dc1035e020918681970c4490640a580ba00cc5d440a1875e18d42a0876081134214957855502e5015e01f841a8063))) (q (q (ReplayFast.packedGroup 6 0x2542105cf4f1f52082c72a4a3992fe380c0e58f74944f1adc35e8a2692af0edc1d98956935f4fb43b149579186245c46c854f27da25c2490c015003a021a47ec015003a008c0a580b500111cc64d78a4f0d6e294a24fca47135a1adc52442c39222245c35b88d88543229c3dd83ab20a2500207cc7710b4200540c480270b66062c150816d021a127c373873107fe0ff41fc8a3907361d5416189b9135626d449383db0aee03e49a98119023e1d444d0473191b2127c0138015054205b40868771003a23f419b83f707f60d8404388c301ea1cc44b18957170a2532398c1870312062c0c28c2107361bd43988caa91fb009c00a810d003a021c5c08931124203e447e4b81802a007404380f5119223f60c3818506a225fc76281c71d7d127e0138015054205b4086877111b2127c0b6891711fa230c2a792f907b60f4c48e85c911bd1ece2a792f88ea3061c0c587b2893f15442bc84b30ea2161c21c84d485432e0447a8b890af24324470816f0ea2161c259814b0af216bc0c38189003a06140118439095613540ac815b019e10fc252844108c208c429c8755071a50ec13994a70542308c62d8d45190a344424f8d4a8ea315e400e802724e21d444af434781ea0d1a5c5c19b02b243125c4c8d911c21dc448b83ab0c7a23f25c3c2a920e52e1615492aa97031dc446c88e1122e2d761e68b5d0f452dfe2a8858681f303dc07c89268ee34abc3b84b7d86a24fc25bdc4a50b0d2de6255858696eb155466084a9252520be14490288c2320bc3084b7382324f3a533ca67004e0074096933c96db35b482c4b65875250c25aec8b10f36103a533c027003a04b45334b5986760d044d14a67804e005452e810d1472061c0c4818b028a299c1cd83c706760d044d183df07c2262c4dc811f0aee4c5c75387cd05f20fe445e8ea904761dda533ccaf05ee32a251cc015003a009c0a58a5d021a28e40968a67023e335c0a28ca694cf009c00e8a39025a00540a58a5d021a24a44d080f5196604fc6534a398716061c00e8027031628e252ec015004e062c0c282e905ce1b540874a5782961d4c1e2905894a32604520c96d0d6e260a51ed423102528e6195946f065928de1be832a94630f8c1394a2b8552512a512c49724d928865a38b4b0de22bd250fd17915562ad43198ab8943715046bc4a17816e4e82509c419128902de00c800f016d25ae4b58166941f0ab49524a0d8aa21074847852f09a928260ff8f58940b40d487e49ff8e221c342da49fb879e0d6493a8799081527d61d2928d07e127b62bd90b08fb70e8c3ed840a8323135c0c884d293d315f43bd4985873e153ca18487f87460d6432fd27b1e8117b62f786a90b690e762bd80d480cf11242f686410046062c00a85af0896197c033887f130a0ff423c839d04ea0a941e188ef121223a448b888d892e22324c2c38323120a941db80b490ff06240c58023073614940a585371b7a11d46058c6511d1197e12e82a307c2197a382c1d11ed5168e2d1835f055a16942cc887e8b931c1466840578b92131402b49778c3a1cfa4b2c3a50512480a3ead03f0fa9257e2bc921e92ab1c749228716802f005c89546cb802e1b2a4a3c01723d124fe00b949e81ff005c07f491b802e4fa248ac0172751241e00b90949203005ca0248f9802e4732479c0171c8d23b600b921691a3005c98548b5802e324243fc0171c9521f600b8d8a90e3005c6c94857802e42720fcc01703f120ce00b912c904f005c87b45b5802e16d2015c0170055208e2be87030ef5002e00586c28feb0d7c86047a980923d9a3d0c0e123f10b1e1a093c8858700041618cfb1a120b1465542c3a2220b0c1638cb48f2719b44b8477d80b62e7a0e1c03f03851cc60e381dd183d1bd60008d1119ee072c61146d98eae1d542f787168d17166438b463d869a22d2311c75329120e6a2dbc01707c607dc15687c12086053c9da93e30056528ca0d45a787c24eca0abc3b1013e055a2cfc59f06a60d345bd459f96d60d645b644eb802e315400444cf80264592260c6a32881127e0ec8d5e8823497481890fc802f26142bf801702ed103e1cf8822881b15ec3bd440b8746133a08bc3dd022d08ce1ae90c0804b0f64996401f9d1a51ac7e5401788161cc4205840d0466241c00b87930ada103c42e9033002e127c00f8025019e43bc3d0440f90661602206c0170466241c43f8793127d102e1199364802f08cc00b8170822f0d747ab4017802e00a62b192d4802f005c0148233120e1044a5984c10926127c2b6858110ba40cc30e81170f4100a61198907002e1044a5984c10926102c42f88a7094e2454468891b075e216c92a89ec802f10344688233120e130424984112966005c205885f114e169c2cf80290c3e23ca205c58109d616da014c0a1075e289492a8a50802f1b641ef82330982104448388570c7a00a4438849f081e102c2b0847d09261594a598581081a31a41c7868b04da217c453885d02b20edc2d3801f002e46a41b093af1bc2209a206c62308191b6631e84c104661044483802910e21594a59849310f918f611984ad0981148e2918f431e9e079c6f745238a46385c0ee8fa88a4753d40ed8e0a881b08cc483859f0982124c00f801707fe3fbc0d08087081a389c7b744118c7a4abc0a580290aba41241198907098221fc2b284930816) (ReplayFast.packedGroup 6 0x62c2f64995808620324c9c3b526c508ce1ee82328f4301243d0498f8aee53721cbc389072d235e1c288d6931b000460d42bd8002343215dc3a70579084610882ba85eb090417a423f87a208fa4c5c3e32905261e2fe919082c3052c0b0491587c624524c1c3cb258d26061a4922c91a30d7c468497faa1e3aca476c0011e890b4600082d0872f0e5c476497d8afa27fc3bf46ad856a1ab24bdc3c520aa02cc8d082e51b3d25e62a08a9e92eb0f84973496f896e13524b6c1f71ee1256e466827512b625a61da94b4848b09d41228ea104723e724b0c18903161d541f0839a92b72384466827523d60f04a5a495787ce0e6a11ecb5b047a4b324a9c54d27c925460c3895112963e040e68fc69297071c0ef8f9a929325fc0e381dd1bed198e1408663259d25061d194fe927715542c34931a0662dca1b3c2e106cd24a61f18334924f432c07c4925830e062451849238a8227d2490c499113922ce3218497116524468f589a291eb061c1da83f91a6a34cc82c48c1830e06144f845978d761acc2cb48b9831606141dd82e690931abc297482da5a6161a3a8c18b030a4792132c18b030a0ba413282e68e9715ec66047198af64b8a37ac1cd183d1bc62b690fe8d734dec1f7465f8746197a34dcb5b27764b32324c91d11a61044477452f81de4d6a26dc241047a3de224fc3bd281d098e2a0937c84074a84205417b96b226841a689be8063098c018836302f6080c1be83dd14ce062c0c282e90daa05b447a85111205098e10183e1123a16cc10183e107ba16a438c817b07be0f1c0c3801d004e04b41318577093e25244b086f1023e3c0411c823b2575127e0c38185093e1bc408f8ef3038e3c0224fc98104ee265a131c187093e098c37889970352047c77b449f92c21bc4131c11f1e0d06c60c381851e8e1a6c7d74115831e3d1a018c03104060f8448e40318062080c1ef811502f623344648187030a09dc0d48f2f031e23620bdc20307ba237a08ac96907ba0f7c4c6898b0e9e0074013812d023e04543e393ce822b0f741ef898d06760aa41d383c70ffe0dec6bb83f71e0902f632580c9257900c610183df07ba0f841e380bd0062260c53189b5139e127c4cc4031822a080c1ef83dd07c20f1c3a6856d006226e44c389d3133e0eac0f882a906f61f1c87f403184060f7c018898b07ba0f7c4c6801d004e04b408f833b07ee3c5a018c1150ada00c4391820307ba0f1c0bd801d004e06c43b992cd0d3a178432488d90d7604b413188c110a6142c9684263830e098c7c083011e11098e0c3823b023e3c0a122c641003e08f411d8e828363080c1ee93d311bd045601880f904060f7c1ee83e1078e25ec52689cb132a127c4d640bd8d5e00c468b80150046080c1be876d0abe02f429d802728da04541ef83dd07c20f1c12281b11372274c4cf8a01128228cc1d382a903e2485404f80fd0f72313440441b1804e005408a826313422694493809f0362538a131c3a70e9e136c4988993138e27ac0f8826289b70e9c3a7818509b626344e0892903e2485404f80fd0f72486c71744db874e1d3c0c282a9093e24944c793fd01fa027c3dc8e2f19ba38c224fc2a90e9e517c3e39316848b080c1ee83e1130e25b44b7897912464ff40d8d34b0f7100c6357820307ba0f841e381b1006209144c3896d130225bc4bd86f1244a4c6445c42458362080c48886af00620f7c1ee83e106fa09143b6855b093e15ac26d850f1355136e1d386b913261d2c4e3449f93721ae45194245949a272c4ca8751135906c61018a510b660f841ee85a90e320f7c24f8731048a0ebc2978635203a252c4d98a5f132e0aa42bb81b0848b298c4da89cf048a266224fc3e107ba0f7c24f83c709b514be4e686b71341127e51385590aa2157424f852f14c629644da89cf133215ac1d3874a8a5f16cc2d4871911fa18ec42d901d115e252c1fa8d291275136e51386af1092129c20e86f508f214bc26d8159105921262d985a90e3221243a683af11fa152c31d901d129626cc4e68997055207c4490494b8d6e26e437889a091fb27dc4d2484994c629644da89cf13321d461d385770e9707c496246f5894e43a2150c1190ea1080e42485a10b660a843a982030dc20b0c6e542038542080c37a894484070a8442480f911fa0d8437a874b0ea61d540c2894b12c6259c4ad894d0756150415483d51a1a354c101820d124320249c848fd85420e14200484985420e1442482a1070a100415088fd05421bd60c381850dea34d40e38d0c8deb061c49086f491fb0d744b0894d0b661d542d4871912ce1bc46e642a18312062c15083b911f90a861508189003a062c1fd895690ef061c0c28876854328b44a98a13054225f2160c7750cda1602150c983076e248c2a783b312da0614160898101f225ec150885f07e625d2160c983076616842d9872314821b841604a1394260ecc4c185a10b6618743708a510581284e0c3818514250b061d9896d076e248c0c292ad1fea3dcc07782c092a7254c51649f78d6e27da4abc39b029629240044953876e255c5248185149e254c7298a4f830a08441078f469493005401180b4948f393c6e781cb1c7d28b60c4818b11fb23f41cd4a27944e29644da86b9145920b600a80270ab2107423a852f1059289e51389ab0d6a26ca4abcdbd12ae41624a8c187030a)) (q (ReplayFast.packedGroup 6 0x3c2c2718f14802b00544be45b7802a27fa2d1c0150b4516d600a85b68b67005436540ff802a03fa2d7c015123516a600a89868b43005448a4473802a241a180c01512010bde00a88d08387005443e41b1802a21c20c4c01510ad061e00a8862830b0054413417f802a16d2015c01500550196032919880a7014c6144057831e3412018c64b1041009e0ee8e00804707446f94015804600544b48030803b073c0ed8de6802b0054464895b0506238200ac8c90046061c0c4818500ae00740d8801506da0dac16d8d511aa625449b3914f2382110c18984fc802b06c400e80571192008c0c38015004e06144a8936702fe1cf4224810d0226157492b401d80ae232401185a9030e062400e80270b66061484b81b105ee0db41b5812f05c20b6c1798d511e8e3e044a893671f6e21dc78489550bd611247e78fb309da070a17bc1b10b52007484b88c90046254402b88c90046061c0c2873d0e763d1c7c0936705ee3edc43b8fcf0bd6112417984e303863eca0d8c8c9004606c217cc4e31f6d0bde1b2817f85c20ae439183371192008c0c381851e8e3e044a89367026e21dc2e3844908863f3c7d98fb7098605fa02bc0231d9223240c38023030a4d9c0d889511f023d1c00e80270892110c7d98fb700ae01a42f5881f22161b94217918b1e12137c8e38fce85eb15e484b42c3940a42f2150d0ff206a4082132c6470c0d08467a88e1903963e220c5c0db006e003207cc7ad1f163d4c0e58e1a819f07247cd40cd9fd63e2c0e68f52816b152c4fa406788e64c5479d81d91ed9008e07c80cd00ce09d400e8023016a0e9448e88ef27060f3c2b98813205e1dd432080cf124a0b1c46f417b8af2330205ac067016a0a5c47040f980ce02d40c481870cae0f9c139801d0046033a066c623122d02d63118917019a019c0c3818901f202d40bd88e1123a0fe41499423119a2294050417b81f2061c00a801d030a276c1ff864912b2257205ac0f900ce242447083ff07fa258414989f1016903e644980cd80ce188c0c38015003a061448180cd01f20ffc1fe89610526021c60c8dbd12c6251431a895c81f3019c1f387550c46238400a8189003a008c8f582a1127e03e44668909122e18d416140cd923a188c48180cd00ce084413288c902f6062c0c28d0b0b5e16a42d085b3054223e48f580f90dc224444f089df0d6e3dca0c5c06707c6061400a801d004e021c0968df3027a3bd20bdc903019a019c1088187002a00740c5818505ea0bdc7c587ad101a475c8a688b902f50bde48185a90b42061c00a801d030a021c2398e010c3e1cf407c835f0ea2428409e8f0285eb019c10885a90b42061c00a801d030a07240e581cd05ea0f8c17b808708e6187c39e8c3b01f21d4471490a11bca0c0446f42f78b52168400e8feb1c36187c8eb88b901f10bd60e580cd00ce08441328015003a021c2d785a90b42061c0c284731886187c47c80f884cb019c3118275030e005400e838d057a34d413281cb144d09960c3818912c627dc4a74211854a03362d485a1002a00741ff83fd0199019e2d485a1002a007413289c707fe0ff40338903019b05b404382110c3e23044644067819a271c03382f511ea192417b899f12ce06a44e942f791be0be417b915c8c930ffc6b58a0080cf019c13280cd0c4609d4324873105ea061c00a801d030a26fc1ff83fd12c227ac4a6473184ea188c066826505ea019c32488e1003a009c1ff83fd12c223d40968d6b05ee33b2324c91723d60f34324854b11d202cc4e74649874a0fc440a88a723d64df435789cf02b202cc3a880f90e623b8447e406782ee09940c3818507fe0fe41fe89610a5a1e044648c19188e019c62542f584ca46b40c3801d004e062c32483e514250996066829904ca2382150c14b07824162132c2650eaa0334311827523d6052c1e09059078e245c1d283f1102640cc4e54265923a033414c88e10c4609d448b88d3217a204c817925d11dd09062a88b788423297407c40cd8c4616bc2d485a1030e16cc06689c707fe0fe41fe8a2d122e2334469874d075e0f5c05a89611402416448e8d3505ea090446f82a122b502d63a688cd002a0614011814b1a1635ac05a88c318f2099410888d8945b328c6529058938f188c13a891711c2234c85e88132066271a513c0871889284e196832b0e2604ba500c3f907fa2db24fbca3d270527c6311891712c236f431a83d7119a0a4c46949eb810e3062161c5a10b661b84161901a939f06240c289cd878208c24e5c8d3138f43f447749278af24fe2311c9272502249c0c4818b02ee0fe43114927924e232400a818500460ff41e183bf078a238415288cd016a2364461834b031e390404f88e916ea05e2493c3ff22da295c4938eb1253a0dac1f1829a924f249c75849c19a42013c26c49b9874a0b1a40dd1db2989157e2af876c8ef749fc96c877a86470f3c93c828910350c76191831d0735003602f808b001926d615992d6936717545ef432f8e020ad419749ad8c364ffa4d5c54b08b2146a185c29520ad04ce25293788027004c007813281db0c5c18580ec934b0ebc143948d0ec1268e1d18813102a40cc3dd90250276054a48ac35f1229260e13c89828c7b0e7c31e41578a9a055a081c5cb020526861c39374933309ec954499780024d0a358c5510d611c1602d87048bdb) (q (ReplayFast.packedGroup 6 0xddc6c38ccd284a1344a0f89e488db13bc0b984bf0eb6244a0b9c8c502a211b40b9883f89de23f447f89008f4323f441f87a111fa1efc48147a18a2a23f2277c8e311fa15ac46285430812101c97b885f0b02124c28a87a11202284444089f909de53bc52d47a187b61e82464c70b022d1e8646d87a10812101c47e88c525ee22dc2b587750a861d3c28889150f86351c42f850b11c616043fd88af123619b44b888c9107e51b452148c9918a23f42a1850b122a1f0c6a385110f42236c48d88c9120e281c36a89a8923728ec4d889f314461b549d348db91fa23142a189150f86351c46d47a191fa23142a189150f86351c3d088db91c6102420388fd118a4bdc45b856b0ee61bac9c3836311b5238e47188fd118a102420392f7122a1f0c40a83a3079e0fbc0a2902680170b142d6800a9233186434c41858ab606143b249178daa1f5a48ac8c511fa150c20484070e9e15ac28d4405880a2952489ca350f7e2992485c7070dfe05fa46fc8c50812101c46f48f78746049c2b8896a91d7153404f83cd27c915be2b793b6918b23f446288eb0a2223da41fc5110a162872057c5b7002a27a41f385f70cc102a605480af0055156650a8499107e156432090db133523ae48588eb25de2462488c51514b5242e28a89129207142c51f49018a22145451448ff8a22142c51a8975143923c631a89a491df0d3446c48eb91d623ba41fc3f3107e240a477c51508da05dc48f89130a1625d447f48eb8a1623ac2b585410e9a102420383db10161e3442e88b70f8e16043ba891116b523ae28885150ad615043a68409080e23ac73a858091d723dc4808493096623c424a8913121623ac9d3841d17161b1436892f111dd24462438a0a9213158c25986db0212135a483c9e7274e281a482ca4312ea278a202c57d08da292c202840725c6208c50a899b079a19042b480c90922429c0b44903880a101c2b4848a8ca7194c4114901893223c247ec46d12090c1e0d4830691f30a4c3f946b58d6a055a2acc3d70ab123d6966848716b523be22d817e91bf4d5c2a792649093229c3dd93571092219a46ac57922e5234636d9054919f4abc8f548cd892e122a464c74f0812101c2b988cc90a31bac941455981922142277c41d0ab212363578ee488db11b4202840709de1d1424984a511d623c42ba848d11aa4b7c9408641078a0f0c24588c5119e4cdc42048c1878a4a02428c405080e15d4854816889df13bc48f484382a205ba277c4ef118211b42aa85870a5213bc2bb874f0812101c47590e7078a0efc92388c511b623dc9fe854924c913be23685551086161c2bc88ff0aee0f6c3a7812109de23a42a68545118a4bbc47b484389561e86478890b0aee101420384972536190c42144ef8a1a244a236c4ef094a23ac27784ab094a124c48c846d0aea23c2236c8d108d913be46484ef12321e842a885870af6247a3d0c74d0812101c3d08851143a24dc2a38cf30f72202c2ba8a0a90a31d3420484070ae204842838a351266153c286880b11d228a43dc83d30b9223d23d0c74d0aae05b42c385650af628d452289e50a8e04841e688e889df2324277812111fd13be2bb83db0ede232448c874d279e23a43e6853b0a9e152c45e85870a4e14a43d088ef11f249d42778851125a24f449c841d218a20643cac071239513be2bb93cf0f921e5446489190e9a0f6c474854f0a9614ec2c385270a5223bc47c84ef0f9a22f493a816d1716237c4ea48f9926e2e2c4f744ef8812101437c84ee8f43101478f89190e9a15dc1ed88e90a76161c2948527279e1f3445e854b0a9e232409888ef11f224dc4969275083a066c862893d01b21e8247cc8ef05e64f3c3e688bd12321d342bb83db11d2152c464816d07b6100c2028ff9083a27bc4ea927511bf18f44fc88df134d23be48c874d0aee0f6c474854711ed23262bc85870aae14ec28f86b1123223244778575140e144c50848ef8e9a1024203880b0a361ee43e790ff11ea44044778933146a4d5c09d93ce91df1d34204840710161ee46798513127923262bc89190e9a102420388ef1192202c28d87b90f9e43fc47a870b09f604649e78a3519e6250a47ac92b19e62722477c57912321d34880897525ce1c0c1e384fb023223a42ba89d7125e281c4e283410cbd23a620484070a361f3c0b348e182124d6a46fc5891d6e270a46cc3a51ae52346204840711a1234e2a98b7a90a3250c94d892e88db1d342018409080e152c405883708da18cc4ee816d10a1234648588eb0a9618cc9484733874a1d3420484071016204c4528d730e664c42466d23524f123262ba857714312146428854f0a9624b2428c74d0812101c428879711e21014203848b0c8243c44858643123d230e3198970846f18cc11b48c1894a23aa246c575019210142038493091a21143e790fc91730ecc897487d963a12545954877855a446417748719fd638940ea8f9a90c707dc1bf82b304560c2c025802a90af351c9988a2a904f101c204878c8ab31564956886701de22bc99592389033187425384568f5b0cec1a08bbc8ea3530c9a64209809250dc087420586ea0824102925b02a91cc614389208dcb139c2718f0a8dc305146ea46cb809e504a324c1f704e5188e1c3905a8583206441e8813205e0f3c2b585410582248a0d9c1b3115902d631980b48c0f) (ReplayFast.packedGroup 6 0xf8c57942af81e60a86582826385062a5a125c3a30aee0f6c1dd9065152e22dc3e388150ee64f3c1f786eb02320cdc19f8eef15e503ce53d80f31682346c0b841a5a4862cea079c3df04ea0ec41258ab101e62b7c08a935915e61e4459f8361281504562a787b9114a16b44b840f387be09d41d98521080103765a180dd01e6045428188fb046a2b7c5828263167615dc1ed839f07e2204c81787750c8240cc5ad8815114e06941e08407162a3b8459e8295282e1a420d2cadf0f462cbc2ae8b05073e2ac442d8b15164648c42438b3d09522a5c0c78f69034a37e48ac923884c7001c2bb83db073e0fc4409902f0eea1dcc2f0903316b6098c49182c111361acc35d851a822b03cc06e8b4305421d4c1db8adf055e2ac408a8a9728e2063c1ff880e822b1d4c1578ab1076e2b7c54b947102290abe1ef83b7029607dc149931f1326032c15742a181e605cc06e8b4101e62d0c2a0838105422cf22c7c101033515260fb82931ee10e062a08297076e2b7c99382af06c20dde59f881d114e0dda157caf302624f6a155c2970a820f7c2bb81f712da42ac58a885d11022c8a079c0dd15be2d0c2bb83db11f629ec1d4924316760aac58283f110262054819902f0f764f3c5ad87730eea4ff402f85e1165e03cc5a082af0b1e2cf2157c57707b640bc3ba8641253a2ac46818b1521ce2824254868f06fa0e040c285f3284503ce00383a907e220543dd854f26fa27d464593570c42022c07985968557490c59d8a7b01ba2b7c5a182ab1a362d02155c24b15620aac2a783df0aee0f6c14b80f50f22351c9a98b3f0f72047c8558af3070250aa150cd13164503765a1857707b603740a583bd0a922cec2ab82a116821d4c8658b3f0ff22bcc1f182ad0f824674558816d160a32b41ac83a110261b349db896b205e030432081190ee61bac82e81b90b650a862bb83db02da2c149c183a5058e204c40a8af3206640bc45383e3055a4f3c3b987751bc204643758641066e0a8419a8b3f036e527459790dd055e02a458a885b1dc22ac459e81f7052a041c45a454981ba2d0c2a48b41261a397a2a4c549167a164458282c1270516462ac8ab101422294453903302a64c5c5794549800e150411a857707b623ec334818b160a226c4fa937d270616fc4099033205e2d6c3b987750d3a178428dc4870c99062e2c68e5e81bb2d0c53d818b15620eb49218b3b01ba2d0428d8b3d0a922c142c7d029164515268658b3f0ed22cbc3fc8f4115e61eec0a9451b81ba2d041df818b15620f6c10290e70a9103760c58ab1057223ec06e8b05040a0aae59e8859114a40bc94d8b22840b0ecc2c6851b264d0376003854f075a15dc1ed874f272a27d49be88130c7218c41029033205e20249e787730eea037417f86a10bc20aaa2c5c8891a0d152658a8d0316090a861af836315e60a84582418b846a15dc1ed88fb07762a5c2ac8b0507460fc44098815206640bc3dd93cf16b61dd42a4818b1676162c59e882f1645162e94e829520ca2d020c5c007113a409c243818a8a93322ca5b8b410a9a152458a88d1165d156614993a30a430d8c28dc35d167e1fe457942fb8a9a0f6c4a982fb296d143e1448a96880b1014281d2af168110161e683a5080a2cfc2e48af3023e0d04204896a880b101456f83a5079a0d64a4e8d73165e205477188a7162a3b8459e8719159213be54b827d08db0b0c5914405874a11b459f834f1ae6204c40a90330ffe229c202446d874a172457983391ae6204c81990ff081315d45914407a05e40cc1e080b3164643f49ef8ac906162cf2202c3c107561adc40e854b162a02cc8d080ef16460b3c87e818d159207dc118440386fa37821bbcadf0f2229ec40a94270a2a2c140b9c16d1675054e3e388b719f24f3c3758119022d002e14c942a800f23f42b688c50a861024203800b02a61d341d8851b0ff61f0c45788670ec2407c003883f13b1054e005837702e623f44628543145e143c2818a5b0806290a005c17311fa002c3a68153122205cc521837711fa23142a18403920a156420241538a1623f2005c8fd0a1605cc4628407081223f42a1856d0ff622bc201800b0d5e219c52184b3104e217c0cd81528807231447e856d0a86101c204851b0f860ddc0b980ef11be409c2858515120a296a005c8c511fa150c2b684070812146c3e7817300160e8c1d483b113c626dc3eb90ff13a1002e46288fd0a8615b420384090a361f0c0aa80970a42209c42f858109261fec45784bf02e64314005897102a727f44408a148017231447e85430ada101c204851b0f860554413885f0b0205cc23489fd000e275400583d313861f5c97e89a68017231447e85430ada101c204851b0f86054c09d88e8800f2314203840911fa150c2b687fb115e219c413885f0b02146c3e1815508d2054c3cd85950b26001c2c7858b0b220f341f792030e66002a1bbc17311fa15b427788c50a8610242038a650e9a0ec446f851b0ff6209c07787c3115e217c0aa88670b02025c84886af203e124c501928b146905ce3d0817306ee15f4259855b0ea61d9484286d706fa0e0c00a93010f010dde0b987690ab61e8447e856d09de23144dd846d14c20ddc077928f14064b5484289e507860d3c475898886ef2314277876913760ea42ad88fd0a86100c204840702a61ee43dd880b102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19044104543836e4172290c0ad0055146e37e8472896f12dc2c7450f8c8e2892281d06b056d13be05b8fc4880f41aca3c43f587ea101a264c5410b02213442d448d8f7640b2236c1ed278d102610e8223073510162df86c31132101216ac757218d00360b7814b078202cc8d0839b05aa08c2003c0070019101e0038854880b001c42943f5800e1e3a1f9c4ab0e550fb6908812e878715d4185400b876a002a1c0c29926e50dde255860886170f4c08f830981ee4d4a17fc553094a1caa17dc0b325d90b0622685fb222d0afe20e881885770a544b642ab816608b2062c29301890a868a5895484f3472c8eb8dae84df0d048924263891a1d7a125c2ad19e903ce1ae80f28467181434241a5822e533c119418b819239a20bac5750c8e032487e90a7144905ce2b58495026b116487e80c90c96497a06ed46121fd031e1b68330818b0d8c9d140c38932477a04dc0c3255e026c06183c325020692061c4091682026c06e80c316760314202816d1609031604d8a7b02e62c141e68135167a05d456480c7018a2c8a063c3b10f8e40cc3dd88a710264d5c645886707e20fbc162809704ea3ba456f40c581360f3410088fb02d2059c06280c702aa20544b28a9682eb0a04236417394f6026c06e83b502ea2b2414990650f8e05cc87f8b3f15e61e443f98ade82eb04d459e8a7b076205d43e387bb114e4d5c6458f411dc203bc04b8b2f141a2c520b9c5c902e504d653d80dd0e322b241d8857b164643f43e387bb1e82090459740c3826a2d0202fc05f018605520bad0fd164505563dd88a702a904d62a0809b01ba490c1e08135159207dc5918175160a0f341d28185167a1264a8190f3162a09d47b8418583ee0f9c32b829518d20c2a0bac0dd07ce026c1e0814b0eaa07dc1cd82a7164615041498993066e05d459e83f310ba217c89f88a715e61f04a158adf103a2cfa0bac3e70eaa0e6c184880502ea1aa48a7947a826b04d42a0818509de2c120c2c09b05322c8c87e903310ba397c2c0861d09261a6209acb3d16460f5c24c80c92261026e04d813516820f140c29281167504d63a68ab1026a2c141d083cd013603740c28b3b0aae062c59e82870d9218d42848815102e151c453888f165e1d741258ac90af64b7c32086810926161a125c1f113060aec04b90dd15bd062e0c28b3b026a2c1455880dd0e3209bc5644185a4c604d606e81350ed62cec04d83b70a22397c8768b2e826b026c0b68b3b0ada04d459e8ab1168218d41d78c3509322c8a09ac09b076e03745918575026a2d043b594ef1a2e2cec58a853f1102217481990fd15924c9c18487391cbd04d606e809b026a2b2438c8297167605d41258e5e82eb1c640c58b3a826b2ac45918575013643f43e39033114e21740b6885b16762c5428885410b022cbca7284930919026e2048263160a0f3409a8a7b1562037447d8175167a1b24409881520661eec0b4816704f22b2404d8b3b25024b7c1df86590cb62b7c9fe8185165d026e00383cd0d9220543dd828707da1cc44a094e301b6026c0064279956205d459e8999164505d61318b0515620374591827915921c640ba4279879a09e4a5490fc84c704d453d8ab101ba1dac59d856d07da1dac59d94ef162a2c8c694907f110104d653d8ab1168204d4582854f079a142459e80dd04de2b2438c8b3b04c6268c9ca426f84f211b209aca7b15622d042a78409026a2b7c13787e9167909be5a08a7b026a2b7ca198b2f0bf22c5406e8b2305422b24971852704de153c3dc88a526ae539407786af23dd0a863a683d721fa1f1c81982bf28bd09be591903321fa0aaa09aca7b0bf22c5413782a1167a216431a88af25fe0fd404b935701de0b0459d8135141a2cba160c859115e20f42a783f316450a8653d80dd16460a84155cac90e3205c2150c3b30e9a0eb411a83d703e243f406480d30f8e3a341bd83ff054e33d2137c0dd04ea0454819884702e743fc57940dd9686037456484111645055600383b10a9e4d5c0aa8ee101b600dc3d340fd87b61d3c819902f05fe2022079c3b3055a33d40a940dd9686037407e92af01e503f65a180dd168203f45588173167a0a1454b4173956205cc079827505422b7c0b68b3b0a820ddc125c3b715be2ac4a159327152e04c45798337031e0aa408f90731dea2cbc102c19d23aa27020b9c0f3040a2cf41438b050b2205ca102c205054103f65a08b4301ba03cc13a824b15be0eac07e8b3d04de143c582426f83ee0f7c85588a51dc2152458a40fd96822d0c06e824b15be0eac079827504de2c1407e81f707b60f8c8558a9710260d2c1f7426f855605ca125c0f3029609d42bb8559160a092c59f82af04de2bca157c3a5244e1e64859426f91ae1f02125c559160a0e94079814b05ee03f61638af281e703cc58280fd04c62ac207ec24b168209bc56f80f3160a29ec13a9455162a153407e8b2f0ab64a7a07ec0fd27fa1f6c3dc833706720aba137c24b168229ec0798b0504ea0efc1378ab10582439c58a42c187b633fc694809f05f60cdc3dc82afa8162bca137c24b16820efc0798b0514f60f6c54b8289167a4a741858c931676025c59f85430991092e53d80f3160a0e8c13a857707b60abc55881f704962b7c83e87750c8209bc832905106fa102c855881284df0f6c3e3881516b60fbc060833904de) (ReplayFast.packedGroup 6 0x498c1fb82d701aa00941ea920b003e0fe628a8ace87ab12cc2c9819b274e0b84172940900cd0b5e2be910112221e0213cc57f0fa2087493183f9045a0f541ff83b505ae482c13c80d50a06089472289130a52514c132450389660334225844908861acc417819b29e626544914279a7d615f488089130b6e391413c42d7a4c6169c16b43d58a2a2a72116c733043b498c4ba821d07aa51b411643d5a4c625d406a83b52856140c905801f159a2afc5628ad315a20f5424c86431435140e931897501aa009438385931206140a2c9c57f095a20bc47e450381aa1b2437e850309262152281c51116664394590446d8d76019a10ed26312ea0874a2a892c843b498c4ba80d5043a1c1c481892c85af009493183b50afe164c9dc84ad105e388447d8fe4843b498c4ba802501aa0ffc1fc857f0fa20ed410e85030c36110c16b908d0cb2242c387931b09f90b5e364882f10a908769318975004a0ed407c846d0b26000410e85cf07360b5c3a1886b026d0096012945511d1140e3a480cd0a06174c16b92ea927343f459648e995362a245488aa10a7e23a2116c57f02e208b441794b102e508b68d080b304591c1e21886150e0d009654d8a89154225e48898024926f2afc56787f915a5099606a882f04c924b6494882f02e509960b9853f16322b0c1328b10925352c4a36936e82e724b44948025164e05cc58c49338a42056496b492f87b61fa2387c70f288124b6566892b958a344c569492996a22cb40ba8b1e8e0f1c1c30048558a222152366c1eb03a23e6a2f0c1c318d21782348c3df052607dc36683691196437a260c1eb03ba3db21c7cf5502e108a60fb936903ee130411440158c9e0052155c8d7076a3dc48d082ab071e0e2420090b91eca2f7c1b486910b32440433349018c8e30222d3d1010b4e11b473e80f88b2711b448080f8848b164c78b401f848a007a2dbc77f0b6e1e02492cbef176a192c60448fd91fa3efa472c8d7076a2392488c3b501aa1d541f0840112220da40fd90de802b0f8400a491181aa30b41384863836e218c275839a8d9b0a4c1da86c120ae06dc488404b852607dc1da804a823b13f42fe811d0d99248e08e84fc924314748bf422da0aa0b94116491f8afa4c3a48ec455089e1734886491b910606f40fc84fc922b07a40f68e06903b2074330491380da01c4938491182e2241e2908159120b04a44da4833a2ce02dc482404b8e5a012c115459b8b36068a117d415045d1066281841890332064a5781e710652416a1b812c90e33e047e381cd1e8d140e3a385030e911a964388f6885af1a9416b86e690e321c470981cb1f0921c60f094fa819f011ca6b40cd819a033c0eb81e31e7511b6438846d1c3607647c54903a74e42342d749018d96087434246b39ed23f947cc81c90d6523fe435926a819f033c7b642299c8a08a2370d495028e1b8223ec51d0a5211f23ecc53311d519e609f8ddc829b3eec0a690050ce6402a0a6c66f0cf2401a080c14d0fb10256083855d096610cc218843909a613542d78101012916b6259861d101a021c03884fd0e7216b434c46fba26e1bea419c1cf1bf5140e2e9890a865f0f7c1da90ef0d82140c8359069233a20ca095c14b0e160cbc3a18747020e1b1432c92eb05660254095845f8866476204ac1fb0056117c04a450387be07dc9d090ef0036140a197c70b065d13069b491ca865f1d0c3a385cb0dce1694260926f065d23f67cc81d11c4123ee0ea8f9889bb06dc09584dc91d714c4a21839a812b00ac2908094859b0aa407a82cc912316bc44840d989660362474c49b0049238e226804708a9237e2be92e2832f0eec0cb48db84fa2b4a0fcc12b025207e21e5c3c907962afa468d167017d23162f79420916b1eb424a889d8a2a2ca244dcb1f092a2cb244cc5fb0bde1152448c70312ed222638983308097012c89d4765a24e1d92433d0090cd640323b2c765166921661d283a31505215659c8b33004a2b1a429d477069521360e69206908f05349cb41f983f202ac015483f98b229e407a8adc905f20bc24c8495163120be593849b1621209e56090fd1601208622a844f0b9a109a40ec1fb045d0d2e3aa81f712ad0ce61a5833915150d2e1a5833f15a920667098f8503a23e9240bca93151205d454847fb86b252422dbc70d0eaa1fec15b92eb0b6d1fee2cc859d0b360adc88247e98ada526a1a4c7fb06921fa45e1480f985a1e023fdc3490ff52016095812900551fee1ac834d17751fa61a98bb88f5b145458d47a79642104456347a395a2104459547a1881e2b52333c3c102960e6c97581f70ccd1e662888b368f1f147c776476596a61af457247338a22145459a47318a222c8237ec51116710d261a487ac8daf0ab419a46cd830e114a0fcc1f900551b262a0853d166d117622e81888d87504c35dceaf08a511b623688708d673a748078fff11223e62350c73f05c21d1a342c00126651a0671081431da9196e85f804308a5196630a861b02fd195e78b813d1c35193625c84fa8c733abc79984d28c633c8c09e8e208bf3166437341f983f23402290c0a70a4117860fb8295045116fe0d483028b4f49fc96c85a68b5b111c269459786762e1a19cc3391519009e0138f3a8b2b3b540a28fe48b2704e4766459183861a522c7c1b91251156e8bd936c8ab3129420e844e8a93)) (q (ReplayFast.packedGroup 6 0x24a42b5858110ba40cc2e9d0ff15d9162e00587ac86eb18dc14383748ad312bc405453f87420e7c55244db8c82247a1bac3a11a060dd410c44c9874e28ac154818f0dd6518c165421ba19e50aa005c21b04ca15fc00581770afa25d4971851517b10ea64ba81768017086c2bf81770ada14fc2c0885d206643fc2be826525c60ea4005858b0992126c01484ada20229c224dd10115f5002e0059101154d0ea688087068437086c41783a90436126c005856d0a7e1604432879b10be229c5a884db15762434587946d0df9126e2bf817704360ea4005856d0a7e16042bf885d095a126c817929b0ba651b4398449b90be229c3dd85690e0e18a4986836115c63f941a88a9a8753086c35d821b24864abc2b6885f114e2174817800b09b615a494d849b0ba5086e10d9243001614fc2bf856d0d360ea42c08aad02ee15b413283df052e0edca1592af10fa216c452903329aa216c45283af26b22bba34dc21b248609942bf869b02ed1e06a668b0c8d3715b442e903321fe40bc14b83b728562bf49e78cf90d360464375930484371e042bf821b02ed1e2e1f1912e8437490c42e90330ada43fc0148265052e0f7c42f88a710ba40bc819800b0436136c34d90ab036e07f439983b70aba062448281630056013497a47818ada0ea444e46858caa1a12155c00105551d061af8eee8e1f0d7c203459f8b3e0d448ab46c98d922e8a383c85d206643fc57b4233850a08ca364cd1317411aee2b68d07075214545f746b9823e0f4c1c74691854e41c22dbc8470055125613d81f107ae11643239200843334a404f821885a30d14183426584ca2b0c931849505a114ee1ff8e96892b14ec96a936e85a30994931849505a2226c4ba87ac892b104458842d18ada0f5c3f48581019221745ed903321fe0b42132c265105e1a4413285b70d7212545958b2d10b6229488090330de22bba35cc56b0d22099424a85b724c62cac42d88a5116a40cc81790ff19f22bbc359c6eb06c24e1a348c265092a002c5564569969e216c55a4265801616dc1328ad1154613242b48ac484cb16dc132926312ea002c3488b57157615b42644691801614fc2b583d91af2192c2e9caad09922caa10dc21b10b62a9a26dcb5710b62aea132c53f07ae09943f44245848a386a11dc079025908e611c84db1d0e08ec73f44618ba6118207cc3ff01f11a1630986968c5329fc6948ab48c1329dc6948aac832b065453645f9950a027c55d45e18c862b322e9c629073508e67de8f9704723a6a2dbd2630ac74b542b192428b6b0f4c47b45ad8e9a26aa1d4c53f11010b361d482cc85c70b8c34240c38ad2030a2d3c3dd1171168e1d0923082671074099459b8016026a2c9c2932745140e1f185a2891b16ec79c446d87461ae220cc3cd12d508fe1a2823e880f0eec2da43d580162aaa197c32f10450e3e07a9352865f194c3278890863b0a2473342d1a2022f12145c0db000d09e61dd848c845b09f47334229964e2b143228b2c82572c4431d8aac803f4d54369817e801715fc931801f0016019614983b503ee0e3a005d263003e15fc3e88293076a0f7c200806511be04ac00582790d2104ae00f806524c615fc3e88293076a0f7c20081f70256363c168914b0bc104ae095801f065e498a095c01f00ca498c2bf87d10b1a04ac3c5933f07be0a4c0fb83b5119608ac85d839a8257007c03292630b1a0ed42bf87d105260f7c20081f721de1b049d08655001e0c74295839b045a08aa032d263003e15fc3e88293076a0f7c20081f7046a0fa4100812b045212b44178dab1f7e0e6c065914f061a3e6447e90111e460a2c032412ba4c6007c2bf87d105260f7c0fb88e502560cbe14983b507be0da4200412b85260ed41ef840112ea0d8c197878b02550c761ef836311d643548ed84f8855707dc431427987be0a4c10e931f036e3f14396422d9d264e82095c3df052607dc1da872d1196101c634409198264ed2012ca6d082229da00fd263003e04ac14c857f004a1fcc048827909661d542be90eb02e2058486e4091a71a05c2012d263003e04ac40882990afe0094048821d045a05c415588b504ca24ba048c299076a4dcc8808368804b15fc0b892630256024400f89750532009204acad301922cb2012c1070aba18740698025012a16b420c859b0199025630e8609012a11b216bcb7d153d09e649b821d08222bbc3fc8b2884cb14540b9422d8a821e8a10ec51516a9086e5ab8afb0ff22d4a095c12b0dfa07e628887a6838324e456941bd8a222b1a0b9cacf01922ca2095d263023b25d439940d1959e43f4594402595122a4c2088aa0803f498c0128811004a5154417801f296206f48808172804b034c00f8025037a220c88080d50afe09949d3908d02e2041c8d181f90239024644181bd23b21c2c1b0807928590096012873280eb07947a34025803e15fc3e89263076a25d401281c1043a0f74a15870b025601d4a73809101a104ae10e870b24c60f740e08975003e0ed42bf8171125a04ac10d891a843b06f400f41c1a4c6007c1b081bc812346dc735899701220c72068d163038217e43a0401f8afe1f4493183b5043a09e400f9455095a20bc11680250e661da4132920b01a251f43d7422d87c20b5a00fc279043a498c1da822d08020f841ee80d501a6007c49b422d845a087413c857f0fa2) (ReplayFast.packedGroup 6 0x22e4567427b87aa24aa0b5c94502d61044593859b08220f5432280d5155a09ec4a5416b928a1044593864502d5252e14f8fca928b0f545a8850b0b362aec4cc8b2c9287201427d494195f6231c576405f8b82017a49fc511155d0f561ea9262927b14545a9485583ee0a4c42a46ab94fe1e445a642638926098a1eac6ab00ca0f5449bc51515c90f561f083d5220215f43bf86eb0ada145406e8af8896f29dc0648a6c88bb129c23d42bf894e24da054c61d094e0afc20e84b7089a01c405490c508ba501a49cd1591bf2058a379c6f316a924de30e841d05824e1a329c65315a124be5808aa914e62bfc4238b08925b01b4097421383e234a410987b9031e40cc87e8a9292530a54836414983ba052248dc3a7031e0d44167437f86fe537a2e2c3d70b89245621191168c9f193c5e7405f8502017a1d6c3e32445084e1d6821284870f4412144098002102215bc3b9264d03ae07582b68cb7196c089479995761e6455a483d8ada22944579033205e20f45ad92cd0b02121c59048f581de4d4a448c1df03ba387a3eecb2d16a2030c5ab47999a262ab2315d033205e23d22fcc5f9163d178679084e51ff916a6114864b0bc1140e2cc889088070e5c315424b8806092a188c0a902c50a868698310829f053c28141fd8b5207f41504733922a3ee40f38e1e89333c8c2739010823b0a1c1428a8e80cb15fc0bb849905720474264857f00c9126624c84c88d9306e436b4499a4c6126415c811d0b1a1cca24cd26307aa490c3ee8929057204744ba938d005612642888b3289331e642a0849912361b2224cc11f0c16144424c47dd89921f74494c7330991248e8ed93230bfa13f248fc3e708e6094c8a547338afe1ccc0b8810927720f5248dc0c315dd24467d18e0503da3ed2438c1210135074e438891103a52466319846e9223252c438490d9e4613947ff4903a1ae240a485d19d0b41130680b900109da3c9203ac07509824d4203acfc700ea383a366d34f0d9a51d47e3490380a20bba480cfbf277a3a32440c4a71102164217cc2f91f9d126624c8b2091f716742cc872091ef0894176411d8a160472475c7f305ce000420493ae91d33c241ff8f16823b047404d43999a520e623e8d0fd0e63467c679411da4c604740de4025804a2a1208ec57f02e204743e8938d0dfa104439847d180161ccc08493b8823b002c2bf81710fa215f43aa811d096642d486e810908e2426a13bc6dd09ad090e0f882770485237e1af942e847b497445b88bb117a1fb43e6823c8ca70324595464f88222f5200fd3550e06194c411864f003e05fc30bc6170e7d232e0648b2681bf032406f48b995a251b456348b59a522b0a0decabd07f20f542bf81bd02e121ae0a2813f26a506f69c681bc8d5725d41ea43bf877e439a245c79709150ade35582b6848b21ac122489b9e123edc2768fce912318649174881894e246243ec4370e8d1bce3798afc90cb226439046f98dde1be457c44e185821cfa245c4e1091521164808bf2896b1c0425a48419e2649fc77c4839879a25ca3f8d03529a111fe15483d128be11fa34fc3d724e5171615481a91de2049c9d8405f879a42f44098815206605a402f81668b830f342a78508891f152c478440ba32a535a1fac07b025d0f6689191d10dcd0dc60a38dd685fb17d40bf401380261ba2126c00f02190926a279316847b0f6c3a781f10c9603241bd82fd0499086645b87c7047907d61bf8a3683e70eb410c41358aee04d20d6c3d9049106ae259819081b743fc06e87c70e4e036a0b5c12122b5036e3ff82cc813b07fc83740078aee0e8c1e7874f08164edc40a86430b8215dc1d1854d079e102c9f284190fb6204c04e80db2066001c0b440df84fe191c24b84590c66152c3a6857507ae28942478841108a0dc40f981f51072229c3c687cf0fe211bc944938b02d6091c01d85c50d3e037c0d581ad07e90cfea338289067e412a404c4972511143e064850e83070ec435e93fd20ce4e2a0c0c18103062022431c64312691c7e1e7871f24e90bf617e898e892b125c2ba849490bf0a6404881f7076a415c27788cb131515a62bb874f0ad2343a42dc55109ad1aee35d8ef08563185c34c40e58e020ab436382b1252a4f54072485598d21cb20c2c3b50309084e04f82131a51211e2a68637013e34a48fa846e905f0db43c5836a9023115c2f8844e90170cdc46c47eb82321c4c46a440d8e0610323f4c70b279e1ebe08c88d48f5b1fac40382d08f4f03bc48b424b86be092a183c7c9100e0c1a3a0c3b10c7607c410c4381876a0e0226ec2a909b91c3e07f81628e0f0cb4159812e8d771f3445e93aa8d37351c57345d386ba39c22dfc1231e45162e0908f2289bb0f4426e450383fa1e2a080c101022513761a285be8993002c1eac50b01350e6642d8a8282531bcc7964115902604549ca410585ee0e64387402b8e160f8c0a583bd06be140c15693550e8213748ce817f025216849c7810500560ba40fe82e284df190c8ad4265879a09ba005c57f001605da10dcf411625002e10d858b12ea002c58f421b8016086c2c58b19162224a4689421b87aa086c13288df11350f5692183b704ca0a5c005858b28564c9c19b858d0ad60f6c1ea8aed0ba62b64548811f0f8e1f243ff88070c3a132210dc26511be002c58f857f0b16099414b821b0016))) (q (q (ReplayFast.packedGroup 6 0x30414b85610526146c6908001031a09d431a8dbd075e25c445288ad205e1f9c10b8215290a025c0f785410b4e11e423e856b0926228c320850b27ea4b74214438384ea06341d982970ac20a4c28d90e7255e15041bc8514860738cc0a28e5482af03dc0ab42cb8a7a0d4428842c98592051c0a28dd28593377c0a18eaa850b3e4c78184ed1f41061650f8d1b0a82146c31b856082930024275839507062e9202bc39300020b9a014c0570052030207dc5070135015e29e856b00ae0f842858575050a052402b83b70ad614f42cb853f0aba0cec08f89750262144407d851b1272063c77a40fb8a2225d404d81850b8a158a02bc149076e15ac29e85970a7e157419d811f07560aa41e984290aee4f3c06e80fb0f8e1f24005809b0ffe201c18182c901de058c81d80970d5e1b1436882cb034e14f419d851109ba071c2b1805707be070c49442c98552047c1e9833b279e1f2440383030f8e1ffc3db82c9039614420a4c56b023e15840a4842904de142a19ec51924ed05261f0856b0a7a142c2ba8149050b132406e833d04e31bac138809a829315842b5833b023e0eac1548975026211fc3da87fd114a50d42888541050a03bc164814911d10a168d088e9050a146a23fc57529410cce2b080c10c661502146c5cd0d310a2e06083330a2905a63198332806f0ec4461833325fe229401b90330302059c145816883273cdc0e88dec814b00cc0e5877d0b8e0a34052879f0f3a42bc33281931a4a11fc8cb458187c61c5436443098ae20484184400b801628822bfc00b133915b60058bcc8ad7002c57a456380162b2a24ec00b093915860058b448a87002c583454180162c5a251c00b0945128600584a08a2f002c28b453f80162cc229ec00b15c1146e0058ab28a2b002c53e451180162a62285c00b164913260058b468853002c5a543a787b615dc42488b70f8e33e40b386eb0f5d0dee1bd83a7039a3c3c2728fd4857b34d46db81cd05790fae1d883ab14dd0f5688b843308990f2e03d806d08a10e9e7c184e51df10dee75a8f4a867f1c4c4a14311917a1f34346427d8f9a15dc9c442138eae1d640bf41bf9df23c140e88dde8353525c1a28aea832b172430a861b041a06fc17f861d032a084c0b681a915122b0c5688acd157e2b042a5863305120f4c4fa4213832a172430a861b041a06fc17f861d0425098e1d2827d06aa5072109c20d0b920c440d4c21303522a6c0ba8a9283531724109833f0352098c151829d1f010cfe46e8afb15ee037c5774311841a17245448ac315a22b345368abf0a960ec431983d306220cfc5604311841a2b445618acd0c66172455f89ed12ea1cec04d812705e20d14788429d84fe09f458442638b9243c44f689750c821cec131809a8427034c5488aed16322c440d4827f0c8e032473d824705461fbc4ba87cd1d46026a0cac5c90c2a186c10681bf05fe1874865929d0ed61d14957829d0176067c2258b61125e14fc19c83cb07d6204c40a90330f76084c523827b21fa0654561427b8c122c42109ca8b14d22a4454382131511098e1788123068a2102106c20d043b0f9c8a8420d8a364b7a105c5cf0c3d06f613a820b041a083c720405780161ffc3f28ae11566015c54c4189885213e20b5c5470a11030e38086ac8183002c5a440bd8df21bca050caad017a2a9a032c00b16622c0c59b876b1671002e92180c30afe15b40bb806507aa0284574800b09920aec55283df076e158c14b8ae70a1615041d7809b0a222b74060885d114a098c2c040c181824d6456a40c381861504050806507aa2ba413d8ae2818715fc99080c30142019456b8ae728da24da061c0c3014201945718add0a7a09ea061c0a100ca0f5457440a1912605ac00584c90142498c06181bd07561454288829707be062405485410992002c57c811f26b2182c45282628313002c14b84c921f62cd20b5c00b0142498c06181bd0a16026c1d585150a220a5c1db942b0a8213242b0800b166a030425988a50ebe1abc9d240c3a4c602842b1800b09920aec55c83a7052e0f7c0de874f07b6030c57d833b05521bc408f87c70f92456c1bd88070c8207bc90983028187498c1db80a10ac6002c14b942b1279030681790330ac22d6c9e792cd19f2030408c86410dd64f0c2a18189120a0c42050c4c90a16026c0de85110b361bf43cc83ab0a8215ac0508b27274e1abc0b5875e81431324285809b0b361bf42a081bd0a221e6410e80a1018622ac9dc93a7100203bc357891b15251e662a08b33127e20f405046fda4c61324285809b0b3606f437e879928da2d3c55c8b2b27724e9c94d80ef0d5e22dc3ff891b153d1e66285859b0a2a13245a68ab716524ee49d3929b01de1abc45b87ff12362a7237ed263099214442b092d5166d0fe63218b20843b0f543cc41f9a70a2c2a0dec1bd0a220f542648b39015207e20dec21d0eb6142c0de421d87aa2c3c5ab8511167251b410e42ab83ee0f8c16a81c3052a07dc1f18929055608aa0b5c8a502d622ba13dcd1315b506f61ea87dd0b362aea0b5c62b2931002e92181bd02d6002c28a84c901522b3a005c1bd02d6142c04d800b015207e4208889c83f30f5410e41bd83f20f5437e416b87aa05ac5698acd037a166c551827b0a7a150456285a3158222e41fc41bd87aa2b4c0de827b0a7a150431e93851582) (ReplayFast.packedGroup 6 0x2741364609842623ca2f5d33b0d19071e7e0866d1f85009e3668ddb0047009c9b381c7004506f60de8e508bcb05942f28b671705179631a863316c517662f291fc85170a2c433866d0ce2404a2e3c6e3022220fc2e2c7651db9166e2cd85e30bca3bec09f8f828b37166c2f58eff027e3e222cdcf1d027e3f622cbc5d90bba177c7c7433d8ff60cf4585434787825172121c7ad0485009e0138f80836706cc4b8403787620d1c01b40078cc6001a01bc5770e9e153431983b110c600da2b0c8110c3d157e3278baa82733c9471281391dad14be1aa835b17a513ae7f084eb1fda19dc7f444eb9fc213ac3388fe68a2b04849a944eb8cda3f8226ecf0d027a384a23cc47901a9131e71084851ba111fe7b48f9528e637ea23ec633098d0aa61d282a888f347440ca8f5c815f4c0c05740c78dae031a1c1c6e51fb50d1e2bb8802864b0c941aa834517810cf61aa834116ed0c16319883111850b265d88643176d0aa644b89648517406480a8677201d08b62b88264840715ec1c481f703f6203c8a841a7879e4c1a0b2c1a702ca026c101863d1611080e0b2809b0ae2069c2b0820316a227b437580dd15ee1724116420382ca026c1018b4f034e0f6c14587b314fd0a2e0b6856082cb15840b28b0908fe0a2c57b811f07a605945848203169e069c2b0854f01ea215c9a986eb0aee27b45a842a1896612ec089428b82ca2c242b08203169e069c145870b06c205b43a1834714fd0a2e0b28b09034e080c5a7856102da1aaa0b2c5610af2080c5a781a7079a0d340b28af7081e2d744098b330966343c5a885c90e262d3446a811904c505960d38203169e0d3408f8263169a0aa41d5874d058e4c4c5a8881325d2059456642638d6e0b12101c203011305bc1e28088845b14345a642039a3615820d3c20315ee069c5a8822d0ff22d32101c20316122b8c0d38b510ac2346c5a780f308fd080e0d38b5107b615dc1168b4d0ac2098c53f83a315360d5c10184190dd61bbc08c809b11aa21fc599426395c60a2c5a78263045a0b245a6428b8ac2069c5a8822d169a4e1404d857906b20f6ca4e88d91666204c2598d0e84c7158457183bd0aae0a2c3b68b4e834f069c357822d169a2b8c2b0826314fe05b41de8b0906b20a841628b4f05931b6c2898b32858b0e9446c8419067a2052150c359079a158408c811f02422bdc04d8713250223545a7949d1665098e0d385610af608b45a68ae3060a2bdc8f68b0921d627b416286a3159a11cc28986dd1665069e57182a11612069c13183050261098e57182a1161215840b68a7f034e04641318b4f045a2d348808af7164e0f4c2ba851326a614bc59942a18ac22b8c1318b4f05170f341168b4d15c615841d291ed14fe0d64919949d0542026a131c55527ad08b6571856104c617241af822d16a20464090809b0e163bbc5668411164d098e57b838305162d441318a9a851715848658b4f059226e4584426385922c242b090cb169e4ba41458acd2066204c13143838ac2432c5a782c916120e9404d8571024208b41328af6845b0b24584835f04590b2623c838316a20f6c2bb83630ac211f4164847f82da29fa164c56121962d3c9a980ef01ee2ccc36a84d90e921124164447d823e048457b88c9013511e608c838316a20f6c2bb856121962d3c23c809b0262141c599816d122e23d453f447987062d449e787c70f760f6c2bb856121962d3c0b68a7f26a633cc0778b33072b1b549ad43838ac227b417881a6845b0c145a893cf2066204c2b0822d07062d32116c30516a24f3c81988130aee32b41ac8275083223641d08b4f156a1d4c2038acd045a2a6a1c1d0cb169e23641aa8a9a860b15842e48b4d04a74404123c50d0135069e2b0857b21d619041f08253159a0f5c1628af722020ab41ae87f30656026c13a81a719361f2c3f688cb048d0b162b089ed0dd6047c14587c9100e0b4454d42538ac205b453f876b169e0ecc593857504a61fcc57b83d3023e0a2c18593530f8e2ccc07787bb1916025c5068b1920ae18a2129c561153627b437583e10af643ac1d9875507fe0964129924b15ee0f4c08f828b068a335c3e4869107350a864708b32851743fc2ba8b2684e303dc35a424ba1e247744f640378c6600da10ac3cd206d081e1af82ad1026092c40a41ef8dc64afa005c56307fe07bc28882151b7a002c1ad82cb068a13242b580fd87be0ecc156890b05d1002e288800b0a7a0a4c28d83ff03de4fba005c0fd001610a41ff81ef07660b9c1538e710ad60bb410a8dbd07be142c10384c907a6047c2ba90ff0f92201c4c082710609081e36992e7123e026c42894ec801707bc1ff82ed0d5e0ecc738856b042a0a4c28d8511052e158400586cf01820ebc3ae934b1149002e3b784c9001618147fb88c51fd503f616284c919260ffc077821503de0304145810902b214fc2a382930a360ebc1ef8f531cae1d8410388a5114e40cc150842901fa054c2b542a1a5ce0a8404d8ef10ad50b160778215058a144c29f810905150b163b485130a7d0856149851b052e15840c2863529de03020f7c3ff052607bc8ea8297042a085e28d8561030a18d406083b90abd08560f7853d052647546fc8fef1db20b1480d41ef852e0a4c1c185610a22146c060863503de14547f7834506b615ac2648589005603ec29f41ef8706)) (q (ReplayFast.packedGroup 6 0x6c12640af899e1ba200fc23d015e4abc00f40af875215f411e85570b0e17244ba8154803f0ea4974840d003e1c0c0ca873f015e0f6211ec97502dd02be1d492e707164ba4206857d0e060cbc2a8895f09664744057401f803e002a0b8c17109b9074ea5691ce803f1c0c00f81950d41007e17f870312ea4ba400f92e705460e240e981950e8e08f4815878483a70e54973838906fa0e1c00f92e9219617242be87030e460b7c17782e70e7a1dec81582e3019e0bd40e985e485eb3b1c80e8f7d1f823d0c7d885e910990b8e6f485e51d8e050c70542df8e0608f40ca8746847b0b7c0ca873e81b70f4c08f823d0a32036a11ec2cd0e4e215a114d2b92599084637f864c835707dc1da83df073504b61148164821b118429c40fd932a21f4096874881b303644ca80fd021a04b62298455094a1ec2086c0e1086e01ec3a38361025903f63a4836106c606aa06cc0fd0c36187461d8737032a05b406c870b064206c426783dd01c204341d987f305d248244c9840901aa14dc79f40d982da004c09888d10aa21ac422280d881fb03f41b083630e7a06ae0b680138222004c2a881aa81fb05b41718329017e08f410883df02da0b8c1948111113e1d0c2bc82e5001e4cfc8b382f50b4203f483085330a4a14dc43d43298d6210fc4af42f58c2a186c109944121820cb432c811128520e4431186251ec50b8e26782e2847b234c2bc823c84231854937874305ca26540ca861d01aa059411488170422051c6ff81c91be10b8e070813102da0694086423d82620d840b684cf032a129446991770a3e08f43a182e30daa1ba40cd423d91a614b440684a502da0f7408c81950c36187421b832106521cdc0d8844f083a02fc3eb941305ea03540b2883f04520dc411e42f5813a0ff48ce42e3a9de04c41b0861b0c3a1d0c17a899301aa0b8a17ac4cf017e04c41ee81a10b221b9ca2092ed00f20fb2171c36107ba18544c9908d24de510432c42cb9526190c55041c787f22ce20a6c14d0596071a0b1c3bd05c6058a165c14d0ce219dc7e442c98bfe01f417a427796360d6457f42659ed2384c0ee8fa4845316a4114864715a5090e16e915e847b3b6c7688cc71d823ae40528dd6842f3fa47ef86751f4d07be090826e831f0b2432288448317158422b417d828e19e20b8c14702e105de0be81771f4905f633e86731fc505de3388faa82e304fc6f1415d851a109a094c685212d03065508a95153e2a3c38f8a9c805301ec92c400b82ee05c401480c106ba0f741de812900161002094c12901360574310842882bb4404060412982521434264412982e200a4060858903dd0306060817d013503062b5815d025225d42a1936501820e942e9826482fb15ac9b280c109be048c0c786eb042e04a40ae817100520ef41f0836302fa04c4200800b0a162e9c0c542178d6a150a107c7d5118d063e0c781ef8a0e14fa0c7c56b0246137c0949365005205dc1b18131031e07bc793412982ee04a426441ef82ca030401481710c6a0ccc771851a825314442b5811f02ba04a4123870d25921bac0f787c90ba643fa0f7c56b02ba00a40b8880705a2144c2b1853f08e604242ae84b304ed04a60ae83e10ad61dfc2be809b0ada04c4094418f82ee05740b88029077a4c9c1c0851b0a1615b42b585630192090c288415d885205dc9b280c102e200a42b5818f099207bc29f8547262e1f1c453815d0a360ebca7287610d5e085c2c68563047a142a0aec029031e1324062815c83df4e3499c809a831f1fe42b5402982ee12a4214802902bb18842b14029805205c41a98165052e0b2c26483dd076e14f4254932708524e1404d936501821adc107851b031e15740ae81ef0a7d083e82b931f2586241a0c7c2cb099214f49b280c10d6e05c41a98165095210a49c2809b076e144414b8201031e24e47a38f730dc63dbc31d820f0a82393445093b8895300a4165825309910d4e1a9853f059618da1a9c4a90a8205c428585750a7a0b2c26483530aba0edc9b280c107561adca1a854b114a22ac456908b100220ec28789190ac6025c0b180ef059e1cb4288818f0a3512a6285853d059613241a984a9001608d406480d30a7512a628582cb0952158c06980c90a16158c32386690992144413f86051d16193c74444a982e215741db853d0a2225b428d8939290d0b2e0148171076e50ac005823500520d8428580d301920b2c74b446d877a1c3a20cc4a929711016a1c9446855f1ac404d4291879e103c409902f069a15dc31e8cf90d8a10620d3c341079e0e944c2865f052211b415781a7080a4eda368d38501351b3e43c87c08d9315dc1ed9033205e4f3c3b991410d8b0464493809a8d6b0e94116451f8a3e53da356c579105906a60d48a8e8d57141c54a469d86a20d145dc4687a10a15562aa936488171dc49b242158816445a0c0d3e7155905e6957876724d205e20aac7031046007c34383650e8d049605a8164811715c41e683a50e9a08541f88813102a40cc0c087bb02ce322c092808b02a91a46585851316051a2e5908513165119960bb90c90e55198e04380710899193e8e8910c8c43104428545d38aea142a2c8c3b30ba5101634e86210dee1012182c54f06090ac615885908127024c1cd42cd8f7a0b3231bc513099100a601481708c53047c0908bc68c171674345409d84d2) (q (ReplayFast.packedGroup 6 0x236414b8b12812705b456c800b06b20ef42ab814b079a1d542bd822d15da0ab41f29281163a1f7ca4e809b162612cc049416d82da2bfc162800b071e29d41e48b130a8e2c7c1168aed11822c743ef82630fd6026a1e4c51305890e3e421816d801605b453a838f1a362c721c7c791058b0b142058b1c858b2c6c005838f163e172400f8aed013615c435c8a75058a05b457f438f8756002c1c78aff16ba0a44589438f80160e3c04d816d14ea0e9ca198b12871f15dc1ed800b02420e3c0b68a74858b29d4116d2af163a0e94162822d01350b169578b1d07920fa4179800b003e2c6c19e949d1626047c16282630d5e238456c454fa53a2aaa2a4c84300161c6456189ed0dd62c4487e87c9023e201c1688a908a873c7c27390028a7f0d4c554853f01362adc00585492926153c55783590a862aec1e7829707dd150e8808aa72166204c81985428a9f144c55b454986a602222a3c297284d150635f800a86a70d4c04f8ab886a715045578ab7001605b41a945418a7e026c0058541157605b48808a6b154e21243e38543a1fe15d45564541801605b41d38a6a8a7f143455b453d917a1f34a68453b90be264a064caef01922afa292ca8d150e29a454893e11541146e5368ad10d722af228cc71900150d061a0835915de172459441999622032456140178332005a28ac5070a1a2cd2288c903084d04362b988b28127024c08640df953a2ca44878acf01be2d4a287d3df0c861a0a0d4d49703510ce619c833a8a17236c5874217842e0a240b245039c7204fc72a44e983a2016c3f0870489bb00cc0ee808489932c2c567828102c912a62a388f0886f10dc442832c894f166430d891489430e8c901449d8af2476c40d86ec89234acc9014093812614e2245c70b0fe911e61af86d528ad11862029152885715348e9410183ee0f8c3e0810085f30be404d437d86fa4722214c483090a3a52206cf0909ca3eda202c4ab00150fe61ef885480970ed446b899303ee012c4c542df8cf60b7a17ec5e3090619d417e43ed87c607dc9b443d98af24bea1dbcd8f05550ea62f084e709c63c6a1b9c12106e50e560ac824486771a745b8833b16d50e4605d81f7142d0e2e35487168713013422842fd85fa10b21c1c063090a0a64215432f8a3e1bb217ed11b09410afe0ac84048533446c24e42978d92204a146c60709ca0e0a13dc7c7206609e4409880a84e3414c99241f3851a41a20f8c4ab0d7d06060c08ad0835b002c68d8b56814305b4005409f9a36002a018c00b052e027c294857b0af2026c01894ef02ae02840058ad316ae2ce41eb830902da2a120abc4ab248d04ae33184568143002c04f85790136048405080310016027c2bc809b04ea055c095938516520ffc28382bf1641055e005809f0af2026c14b8157270a2b3a0abc297001600c404f857901360ffc28382bf158d04ae0f8869f256a06b2050c00b013e15e404d857b0aca0a6414b8aad15462aec09080a10d3e0f5c32587cd117a49d43bb86b3156d00c6005809f0af2026c2bd856505320a5c205803115562ab45518ab91576048434f83d70192192c3e587cd0f9e1e5c45e82fd0eed00c6205809f05320a5c13a800b0af2026c2bd816d065e002c0b6868d0f8e1eec13d8031116a29b2067c0cf0135027e00584ab1276027a067c507158d027e14b800b01a60ffc0b6838504820a6413a80cf02ae027c0958ab70a262aba095c29705320604005827503e204ac0f990f100620cba0f9c2750a9106065638a6d159e2b0c1388aa282af007c30e937f0e8e0cbc35786eb071206045368ac315a2055c5514181830207c4018812b94ee2c44595812b03e50e265578b2100622b1a10ac2450f62115a067c00b0956026c1c4861d26fe1d1c1608215019e22621c4c09f0a0e2abc5898a790e822b1a04fc0bb16a62c7455c8a83153e194c04f8e2c870b330400543818aee0c2a1b8c4cf29960fb21a9d25314d50cfe09884cf22922252199cd2124990cbe58f8abb150a2b4c3a08b5686532d4c58d8a81166a4ac455b431180160a641bb41ef86220ccc1948b0303de0cbc0548a7283df002c2bc809b160215ec58781ef02c90c46005857901360c4419f834f8a1a2c2a19fcaff06522c0c19f800b160211642bd8b0f0e9e15e404d856502ca190c24b929b116e22ec245878c867f152c2a68b0d25de29ca188c31106672c2c0058579013615ec9c28b0e8623002c1948b0309561874188868e865f102c586854f001615ec58783db0af2026c19792f915ad0cbe0058329160615ec58783db0af2026c2b2851d0a4e32e40778514865312fc00585790136141c5814311801615e404d86410af62c3c1ed8565065e0ca43758310865f002c2bd8b0f07b615e404d85650c822c2c377831186221dda194c00b0af2026c320857b161e1aec5758b01081612d4586832f15820ca49f3432f8ca219540e185af0c2d0ca6005857901362c042b286411582209c06487cb0f9e1e5c17e8aff083a52e217ec4590b5a13a4248429d8d460bf20c3c5f5030d085e547829d158103961af80e482c7052c0b1417782ee085a158c2950561098e1a7826285eb1a2423c42ef8afa0cfa173c3cd26a50b8e253850285bf00d42bf406180c21762105c5f3041509362aa85b280af0e1402b423da10e002a07cc0f90045005e109801682ab) (ReplayFast.packedGroup 6 0x59e00583c10aae0a8431c8230824f0f040fb83f50d8608c200ec01d1e8e049c51c401d9292079c00e4127839207846fa411d88ae34846f44115890612147d588a91d09042e14c842c81eb14fc1cc805e81d714fc08e81648193063c49240c5818a059402f88c3114a40cc06480f715e20f4c08f81670aea2c82064c0c502ca05a402f40c58096031406880130192144c59c40c980161c64069800b0e320324075811f15e22bbc3e88abe8193054441f87650dc6044472e80f501b6032207ac51315b903ae00589ed0dd61c64018862d066e144c5788b21158e2a5418390fc81a3002c20286b1048d0316025800b00262d5457c857b0482004c59483c31669012e025809302ca004c20285770016031457c830b26720abc59a40c580161fe49299385055e2bc2025c09302ca00c4005801302a21fcc20283db0096171c9c282ae8097002c20280310fe6004c02f854d02a22b94a0192f90f72026c81986b10652024402580d08127039402f4013818a51b4032816500be1534005801301260f6c072801715ce03d4a7492f90f72026c81987e8802f12d41b083dd07661b5415687f3122e11e408581a50e920ba438489ad1dce005c0d889930a6e0bd479f409380260d8400585c9018a51b4032816500be15345ab83b10c66024c04d945708f21abc4d78ae88127017c0328165018a51b400580130b922d5c31983610a9a05442b881210126264c56983d710da4d4c3d38ae8812702ec2fc830301b2140a009c00b018a51b42a8806502ca004c02f854d15f6039457e90f1003e024c04d8ad50ae221b407a94e9157e1f0c106830115de108c94385ac818b01940b280130016017c06280eb15e22b540c18d1b15f503ae005805f00ca0594062836102a220fc68d80ea81e7211c55d40eb801617242a680eb022a141c1ed809b006e15e43858ae70e861d1ca7485cb0dce1ee4498821081d72ce459b80e587b600da062c06502ca002c0a8805f07660d8c64980eb0b9250ac07280c5013603cc2838b36818b0ecc15683dd06c61c2c24588df03a6045c2f9807921a2031430481851b7903ce1ee83b301e618cc1d88275055a153459c8cf30f8622c43b186af252a0ba40c6814108120de455d40eb992601940b2801300be2bc423e8afa81170ddc0054065824e002a009c00b024e002c075946d02ca019402f801307660d8c36a87490e86022ca7884450d61022e375805f0136022c5ab86bb0c862caa009c00b0aa20bcc2a6815107a6047c0b6803715d24be4166885701361abc375903b002623520b6cb5704922b9a075c16501d6019402f854d16720f4c01b8b37262e324c3e3904115b90456574818316ad03ae032815100be03ac64980f702da0c440628165022a05d459683d1006e08fc54f416d85e614941a2811f06c6002c09381851e220364765412780620dda08acad307022b42075c00b1a36019408a806500be153407582cc822b2b9c1c08ae881d71af416b8b5680cb019400f809b00161dac02f854d07a603ac97c8ae681d7045400f809b024e15c41e98065001627b4375876b0af61d54179805f0a9a05441f592f919364d4c56e87c70f9203bc2a88b7f0f76229c40384051a520594552863327161abc54584d71b7a0b4407581ab0a35045600f809b07a60c24032801f0136002c3b5948b15cd019600f809b00161dbc1f4805f012604542838064822b0f84005889f006205941b183b3003e026c4f686eb0115024e1b186d5032a1d22045c3b102460f4c2b88ef126a61f1c07788a727161abc17582a710d64a0a02fc05f0aea2c4202fc16d15b2002c02f8aff01162c7c3b58b1d13da028453a809306c6172400f82f115da18a478b83d310d5024e0458b1f1636024c1298aec8127002c02f8aff01162c7c0508a750ed62c7458d9253162643fc3e38849048d022e0b68ad901162c6c6498b1d01262bb402f8aff001615dc0508a752672026c1d3830b1625022e0458b1d01261fe4576409382da2b6402f8aff014203cc53a408b80be027c57f405f87d205b456c808b163a324c13b805f012629d40b68ad901162c746498b1b0746002c6b98813102a1b243dd821a8117017c2bb809314ea239c04581a715d9022e0458b1b00be024c53a83a3079a05b456c835f040e0fc413a811504f2041410c8ac2822b024c53a83a3079a017c0458b1b02da2b6410383f104ea0d7c555948f28160452045c05f07d21c8c13b826280bf024c53a83e902da2b640058b1f047a2c7402f81650e322b0c58882c321fa09d413d94aa80bf002c58f805f0b922c6c0b68ad9047a2c740498a750b822a441ab82890332022c04d405f963e024c53a816d15b22bb402f8b1b068616d404d8199047a2c720ccc09314ea0e8c6b98815079a002ca4e88491625017e0498a750a9205940b68ad911ce002c649801f163a026c2e08571024e2aac02f85b505ce2b0c19b80ef256e0832049c00b01262c6c0cc8b1f0b9208b4576419982da2b640498b1b19262c741d282c715da0ab41af824d206637845ad83e3033109360b68ad901262c6c6498b1d102623641aa8a908127002c1ac8093163e098c58e824d102635cc1d0854e849b05b456c835901262c7c1318b1d0ea61fe4576938501360ef40a59033279e046414b878b03fe1604126429781262c7c819819916b5098e1e6800b293a))))) (q (q (q (ReplayFast.packedGroup 6 0xd06540804b16a50cee1c686d9065d0ce601985c30fa61372199c3e301390cbe1b686d706d5029677a8f1f1e06379467780a51e550ca623d845b0cb90c963e28eae863343240d3431182fe070c201430b82ca2a8454385a315250c263d18b56860f017c0b2849716010c0e25982d6823b2d8408e4017879e02d49538b2a8017005c00543018a8e002a17fc34100150bd624e800a85e753e400542f1865e002a175c3330015055e0ab800a85d3106400541f183e2002a173c6ed00150b5e927800a85a30f6400542c98592002a06cc0d900150b36364800a85230a44005417b82f6002a07ec0fd00150b1642d800a857b234c00542b18a3e002a157c6ad00150a9e17a800a85332dfc00542038406002a125c24b001506560ca800a852f0fcc005428585fe002a099c13300150906120800a84f7127c00542798e96002a13bc5c9001509ce4f6800a84c70e74005425fa9e2002a129c745001509369ad800a849352e4005423fa81e002a116d183001508ae8a1800a843b4554005421b8ed6002a10cd0f1001508462bc800a8403154400541d38af6002a0ddc4a50015069e2c3800a831f161400541858b06002a0b3c5570015044e2a9800a81db1ac400540e18906178c08540798e4a002a02cc00b0aae052c0fb83c101420164070806f273201e4a07852102260f8c16a81b9056618241cd8531247603b48528d6d2822167a089c36502620e5203cc0a100f20db4070806f2292026c2cf945880f3016405081d306ca0f040fb814b031e032a037c113014201640db833906ca06ec037807900fa038404d83c102960804030828d034e1c8496087572159044e02c806f00f202840db836504890386005805901420f042ab80e1281e0d1c8d18113036e01e41b280608227002c290890709761272070c00b00b20384007807d00f20a8437640e181c207dc290818502ce044a0c2c3c101c214840fb8184840f0d5458041a78782415a070c05900364fac25d80e1034e46a410383190419081e005857909f5069e00585790bfa17fc2804061a372091202cc061034e23fc02c821122ce451c10380a103ee46e40b34211834e0184106c657028e1e92103c0590262028404d81a700c20f040a582450402081c99c868d07b640cc40987a115d5081e574863d161d0806005821d25820d2a0d3c05901420d92047c06b26923792035c143027a3ab2030c00b00b202841e0855702964c6c047809b04020a541b293eb2732003c02a806b00e20ce4146885306ca069c04d828d23f623ec0d181211e16166c1468ef91e263984244842d106a1f8c030813706f5080600580a1011e026c02c931b078207dc2ab8365273209c4035807107ce09b40d381a9051a47ec2fa861d230906be1d4867d02c9069e1a48182811f002c02c931b0aae15e40478043054213e42208586811f002c02c931b015a02841e081f7281e46840478275052a472c03886ed0fb20f1c1b28165034e01fe03f8ecc834f0cec1928355069a02d45b7416183520582047c00b0782503c2ab93ad234215e402c931b015a02840fb814b04da09a40478387071a0f9c499853900e2244c25c84fd20c60d94005832f089612ac83486fa8333026c05ec1310e3602f20c1c09b02621c6c146416189d6059209cc05f02ca125c54940bd817a048478a40ada53a002a02cc00b00b20f042ab908480b3002c05680a100b2167c1b683c1281e029c2ab8347029604e40b088051111058600583c1015a503c0a580a10aae0d1c053805906da167c09c834b01365164005832119a104e60fb83e305aa3b3409c8161101a050c70d416187c60cc4122871710de060a09ccecd100a01fe09d8f1680b3002c05683c1281e029c2ab834700b2241c402845e80b3002c2e483c1015a46840fb83e30142026c02c9417052a040402f816500fe1fc418e407f95ae2c3458794352846229202cc00b078202b4a078557068e016404383ed044a01c440680a1013607dc0a5807f02032a3c31e8a8a80ff033415e914f098218440e6828480b30f0405691a107c607dc0a581011d5e08ac14a8059087201fc02f8165092e019c549407fa87a0fd4159839b1866050c65f405982023abc033800b029607dc1e083e3015a46842ab81011d5e503c053822b052a115404d85830e460d1c179823502c20e6c15981990a420e5402c813900fe453c12f8611050a165c0d74199801617241f1917704e64384834842709960c343a44161999e050c62241018782052c0fb83e305aa040420282b08203002c2e480ad0aae0d1c1e0940f07c6069c229800b078207dca0780a70456155c1a3812b02960f8c16a810116be09ca080c00b0782160c04d940f040217dc20a909f02c2006c03d84bd048a12fc26c873900ce0404273813b1dbd04060cc8ef4815b07dc1e080ad0201066669d8f18820304040cc81d383a602848dc81f71399074e36582e50e9106be0d785bd240906ae1bd81e303923bf20d3c1f7044a068c834826a833307dc1e0814b033204048a780a12372273461486cb0e7d0666050818f878207dc00091b9046106364c686f5186d04060fb83c1020202b60568185809e08c20c1c5f504e5049e2ac800a820302841b6814b03ee0f8c1e091b9024e0cac1c9810102ce167c1b69459013505b678b84e51fb9049e8a380e1132a02848dc81f7024e) (ReplayFast.packedGroup 6 0x468c49684bd035605bc0d780cf053e01041ff908d013605fc06b818d0c01033e0a6827f019d06be13181a68357044c0a5809b01420a8c10b889b029a098ca2641938a1a141c5fc404191c6113415183ff00821d2404d822b01ad0636192822c82c7184c30c821c82c30bb42cf40cd84220af2023c1bb02260d240dd8347008e06340dd8039089a238c8d181610526348406641618072011c0c693eb125a06ec22688e32346064c043841f0226026c15280d703ee3abc7248a0f02de058c12e816083270a5469080d7013506360dd804707fe0cdc13a8113057a0d24295852d03a6026c0b7818d052a25ec02c87c103de0e641c9418d808e0af429481bb07fe05bc1588b8b02260d2404d80a9054901b625d82f48003000475790431a41011e0c680470072046c0dd91a3010e21bc20f826d00da070c23981af0136064c0d5889a835f044c1a4419384da026c0c981ab86664b920c9c1af0981063601c81bb0236113208ecf7709063dfa08dc1bb068d03e61a4809b10ca226a06bc37b01ae078c0eb811b1e69035e06b81ab039213947c640d79ebe139477540ab8376115201cc039061d014e089817f08b61172020c529057900e63ca803901f2063405581bb00820a6c22b841f03861a3a020c03901f2063405581bb08ae107c34981c31106047201cc1bb031a00e405580f90082115c238841f01ae044c0c9888500fa220c0298fc5278605ba0c9c2a5032501060dd843d008204aa07cc79500720af416480f8843b044c19c418d88760d2a055c1bb01560922058c62f031902ae21e80390876044c0dd80b10156107c2388053110a019a029c211278a10cc10985b68073044c000821d084234841878471015600e410884330b6d00e610e8d21061e08844148377051e014c75782d91366108420f802f000200e40d091f1062a43e43eb83630d82092c06a40398156468421a8039128e0fdc0b7431f82261de40bf430f83760c7a10ec3770376087421a8e4508ad08760dd8377043a0f5418743778376044c2f8843b0b9e0ce6811817e844b089410e428f851e06ec22b802f083e3dec193ce49063f4bb415e41a182fe42340d04315a34205ba0c9c16508fe37a44de867d03250c3e8e5845683bf077ca708f4703c2078c70441df83be37ac7a381eb1e99077e1878e1503be380a187c1dd28190b9e82b881c859b0a84173405b8bbe016c306808590d20212120c5a5212d00de02f8a9f14d200dc550421f8b56512210ac59d279506c621c80788347068c391850d0362080434541b1880a0e020d1c065165104d62498ac1026a2c02071d18901c6478a0c3c0231e123c9c6f283391de904e67c18fa303a23842065c4871d1d022e24184891d2100560e9808b0c32005404d82410153019428a4015880a0d2486480150431022e202869900621992032c065071e0a5a032c06510860e3420282b1059a03b414c84a70a5614b40b7808b26fe25dc1628315061e06c41ca815b26ed022e202829902de02a41c685890a5a14ac076809b096a129c30e840b072a070c069839d0782041c095808b0346061c37587390d3207ec13a831f0196085421e80a306ee0404736813f0355032e296852b064e0c841cd408b82de0f0430e840502561ec411f852d0a560e343a38c290116087c06591af011e034c21e80a306e60ea426080950272121408081cd1f22139c77d439d8536022a1cac4050c3a1a3a13ec3db04fa1a3219ac2c9212e01ec19a42cd880a0b341ce8a72859b0b340bd809b072a141c59c4395870a15940bd809b0c3a10141ca86410d1d0e561e7853d0ee90b361d0839505990e8602f840b080a2a140b383490742026a166c16f0816017c1d1840502ce0d24166809a8747152c2a28b3687432d5c596899116710b3602f840b0e9e0b3459b84b116550b369c1903f05990e760b380a103de069a1ccc3a510710e361c680a1080a059c0d381ef08160d2404d8393074a0f342b2812109220e5613a808a87272d5c99c8afa871f059c1c6c06502dd0e1e28b884f08350de620282fe8657203422a42ffa1920d22115c5d104563ccc724847b1c550b3630e83a5080a1d7c357937f0d1e0cdc320856e840f1c6c2fa87170d520caa09cc207027229dc04f804b165504e61038a7700be094c58081391652102c5958481116e205496684a10c8209d4230413980be29dc58087230a9a0f6c5b282cd02722b6a103c49302ce0d2410342cd87b62c045958b29074a0d64a4e8d7316420b34409420781422c04205809b0d1a40cc4098b2b040e2362129c0e5016a124c17f825316590bfe072805f016a124c1ed82ff14ee15342a0809b0a0e4be4590876915b50bfe07280b50aaa124c1c0938516524bbc2838b2082730f3c1ac89fb10fe153404d8b210fb61b6c077824c81cb0de402f40b580be0de4249813902ca2cac53b80b501ca0c1c596801303a62ca49298299164104e624981670702017c1bc82ff01420c1c5f894d12066204c46c835502710bfe02f8379165602d40508306816b18cc2a583a5118e0f3445880b50f3619d446c893505fe2cb21c0c34901350de624b816486ef194c04a92db03dd0d964488e0703ca3ee2103c20715250d5e54a8a9f0d7a2a2a1a6c013096d0d061a08b54869706ec12443498422069a1a3c44904910d1654e850515290d0e15286490545)) (q (ReplayFast.packedGroup 6 0x3c9c235805e8093012403e8f03110a06ec21c804f1e5a13c403a818f02b2134c104404982b2180c22b8de51e46012403580831e06016c066841d27b2044484c8f2724b21a8479686770d1e1ca40c98c0080b737943d8820d1e561cbc2dc805b006626cc77a408382b20b240d382bd0402082203ecde503b2177c0dd84391e3200d40e28f2b00eb083417082be80d733b40f281ed03b207ac77a8f171e063c2403e88ec809f110421c843f1e4a1ca40478de519da01d403581e503da07640f58ef51e2e3c0c784804f11d901ae21f8f25030a110421c8f19011e176c3758de5006a071479580831e0622143c784fb041a01ac17082a08107379401a85bb0e52016a03acf251e3216ec01a807d1e06076402d406b887e3c9421c8f190b7611046f2803503760834035840519da33c4008800f0092013c71d8ef503ca01d404185391e5a176c39481c50c1a3cac43982e1099a42bc088842510c202847218f08810713cc84c4075880a43847948f270cd60592039ca71018a2bea023c07b229100e60de853e805f000410a859d0072011c0c5802f08a9011e0238001042a01d2023c0390002085415182a504aa093c023810f0776452c0cb809917fa06dc1b540478b3a044c1128e4904463abc23d8537229500e600082150eae167401c82a3054a0c9c0234053867a02f2023c1f718ba4cd4020c16f078220ba01cc001042a1b32006c0b3063d000602080390376113c22a85cd00a6011c0b280ab023a190c000891d26ba0034041836b1f96085ca1f80ea8003014c0b2804700020a2409e400181c6010401c81bb08aa1854055805302ca04743218285089e17340898149029a3eac7d18fa51a6e03541948485022a3a1400e808d04ce34847578001216e0bdc03980f8829b014c02080e30156059408e864302fa04e608c915a81c7010401c81bb08aa19643ac861500a6113c2e68127008e0a8c152908d063e0974412822710f2038c09c833703520d541a88e7115ad04e60dd80410072115430a844f0b9a014c02382a5063e02cc0b29455023a02ac09c813d83de0af209cc859064504760298165050a010401c81bb08aa049c0238113161e2ce41448355023a185409c8329027a0a94059855b150904f60dd8041007211541428139023a185402981130652011c587835502ca0a24055844f0b9a049c0a48e031f463e94370813d022a46340df41498376044c61d834905f104e602080390376115408e86150cb20a140238b0f06aa014c0b281271672113c21085cd211a06841528abb290e2ba464984a916ad047614280410072049c59c851316a902ae1428b2d00a605940238b01007215dc18e8813206640bca6893cf25461eac04d4053880a044c1a4803900ca09e40238053067a0dac0c1405380ca010401c840508aa184c22785cd00a6049c02380ab077e52941c2840502de46e41de82fb10ed02ae1c280410072101422784210d86011c032859f06da09e422a86130e2e173402984710622026c0b7828d05f649bc14d801c808f010401c8113015606ec22785cd023a019413c86130062014c0bf83491102026c34a87170142034c313804702620dc43f983b5045d04760668041007206ec22784210156173409382bd014214b408e865929de04e409881490222023a0a4c363041904e61ee8149113e0ecc156813882930d841ee80a10d86044437382450e864294190801d07fa04e68ce92eb053d047601c8041024e0334078c5150135035e0b281c722b62ce2055c041007202aa058c3651ed1020e006836b06da06ec089887905460f8c15690450a56069a006c041001a020c15182a501ae03c420f811d183a02c208ec2a307c60a9430f85ef2182043e02c816e81634cd405887c11d5d03c602080390376113a06bc1bb008200e412c81b9211a05fc20f844e810703c400681bb008200e4231810f01ae04740dc81b7029204e49ae820b083e148c0b18f4703c2020c0a6416383ba079c7b482df1e9104e6228897f03bd04761f18f7b003a0eb413585cf0bde0e5a087c0410376043c40c80d701e200e42318163027206bc0ea811c827304e402e814c82c7079c09c81ab0319043e06b800d008200e409381bb08c6058c9ae90d10036003c02a810f0b3e085c0a6cfa3029a3e92087c2ad277e52b41de810e82c7035c0788041007206ec2318217122201740b2817703da1ccc0708fc281e3003402080390376058c0d7891d0a5e167c07882a3054a070c3678c2f090630f20e1cc3318621f02078c1c3039220643998e07041603c20e4c4830cea38120e1ce0d03b607a40e78df11c46082c6ff41af86aa0d6c5e741638082386a006c0d7067a06ec01c800d1fa63f640b2866d1fad003619e80411c360cf40dd846300ba06bc7f1800d08523a5408583830bae179c26f871d1fe1003619e8d6502c60a9415181f704b600320d7c05d067a06ec23180e11fc906ae40c82fd010601a46fb418d9c3207ac0ee81d11fd23d441058f8882c70cf40dd804102c6059406b8177031a20641058264831b19d47f941638376010401c84631c063e8c7d2805d01ae05360708faa81af06ec01c80411239033e1aa835b0abd011e1b9850d02e5010602080cd008e00e40dd80650136113420e8514808f06ec22481628083033402381bb0072044c08d844d11c6107420f816527d6) (q (ReplayFast.packedGroup 6 0xa7410386671a2e0db49e890dd00ce103200cc03d001e01dc00a806506f2014c0db801b0032026c0a58519080a45dc49683cb06fa186415592af1dce008c0604077880a0572029c09b002a14640294045880a1a5201ec379080a00f402286970136048401984cf00520caa022c09b002a0aec01e8065255e068c28c840506320ac42948b8b008a019c20691771201019e29f81ef05060302022c43b124100f603280150576101403e852905d60844022803d059201dc03393eb125a00b203bc07d042214a4957807680ff46e404740778136005428c8157018100f6022807d0422101403b845527d624b401e8454808b01f4108809b002a0aec202852905d614ac2938077255e059c0a581a30d12046c23d892117160b8c309815f08760c44022808501020ad48568083039601fa042c40506d60cf402740838f0e3e4a040d1211ed101de2028319080a4bb47e28077042245dc04d8015057614a417589210a562e9c1288f5904ae096c82992af029611542e687a902be0e6c2f68065083a0cbc8b58161051901fe00a8519018100160028daa8097059c236401583460054025816f255e021403f806501060202042caa116ae2b4c587850b0585020e06794c6810300540d1808108222b02040c1a300ca10443158acf10264e1446c809b03e22b4203fc0650096005406984051d3a0bfc04a86d102e501f62028318809700548648296802b005403e809f0142101407681a302f601fc012804b16ae07043988b3880972d6c02587cd15a222f492e407f812a194c02584b680fb102c050809b0a1a019428a834100eb10741744071824200ca029c36b00a501be86e836d040a167c01c406b847e09ec1b681f480d30194129806b00d201bc21e890d013501be016844c80d30194129806b08ae1154a1e82c91366026c23f806906be16fc546406988ae0194129943d0136115408080a100d101ae032854100d6033405a406b85e200b431840698222055426890990e7d018e5638281160501761858a8e80b71164466405582624e04074807880a3167c027c1a3009e3f4c0458fe2809f10a40658fd8809313d48e24045898e3872021c02d11c621bc01ec033005a0bc422680450086013c024809b09ca3e4c2ef813b0246143476989b3014616f40e6803c809f04fc019404985e205b404d4045805a00cc80084e50135010e737802d805a00ee4388032805b1104038843d088600cc06682af23ae04ac72291cb007600b401a882b02763b547678ebd1c6a3b0c12984670bbe0734334848c806b00d4019404184a6126201fc241000100f69029160807704ec76b4035827e01fa019c0491e4606ec001c0491e46000c79280331bca111c2208f191e3e16ec2ee80351dea00fc01d8f2b0e5e130c0e2838703c607342718f171e0620ac796403b80923c8c0198de5088e3c6401a8ef5007e000c79284411e3e17742dd803b1d5a13148b7814521063c5c439803d22060e1c0e684df09c63c0c8ff8f2c807b00cc6f280031e4a012479184471e32051478b916f103e442c2208f1f0bba1434394842f1e5a01a44158f02807700d477a80491e4600cc6f284411e3e111c78c80031e4a010c8d18f03039a00ec286873501363c5c17082cc807700fc2ee85bb220635bc43982b921060b3407d841a806b00cc6f280351e56438c78b814505ca3ab201ac0331bca01140018f2500923c8c2208f1f0bba111c78c85bb19da33c4357872f098600d475684d9007a45bc1c3881f09be138c8858185031e021c9f5886f1e5a006402a86a71cd210b429c848921c23ca201ac0031e4a1cbc0248f23006637942238f1909861abc022844127d6468c78180350cb60b7478b874903ae2e3201ac0031e4a1cbc0248f230066379402291a31e06111c78c886f1cd235f4784808700321abc2208f1f0bba101410084d3236238ec01d81c503ae3c5c47482dd0486479c03782a28067020404780031e4a01247918081009e3c7c02e84530f623cac01a8ef50066079404291f6806b000c79280491e46020402784530baa051c5ef8f1680070124791844b1bca0124791840519da33c421f800304ea08340a388e9054a0a8c01a81f70e76010201ac0511e3d000e0248f23080a000c7948f091bca111478c8035011e08347b28ef5030a07740b284e905963c0c10c92dd032a1e0a028cf2d09fa138c04d40039bca3c240248f23041a023c7b28ef503ba000c21f8f1f00ba061a001c0491e46111478c8035080a16c44548f2b000639a2024c06304a6016c78c804908763c7c03184491bca068c2418485011e08340a38f291cd21ec47b288a90149012624980491e3e11544718075034612144378e6880933c9403a805b1e3210f46f280630cd2023c02887b1009201ac7958e3b0e5e183c43a884b094611a4793407584a6018e089846300b63c64249807d1e4a020c6f2843d1e3e17740318e6920724eb4907406380c601d2041c2bd00fa3c9429481130926020422a847b010201240a18eac80fb016c78c8463089210ec6f28f1f00ba01f40708f2880fb016c78c82bd03a6033421d8f1f0136138c796923d02f23cac793849325da1074054816520d603540da91fb0cf6000439d8f0910520d5c12c875080b7016c2098493049101d6242810a80b7017c2328f26809f37940a18ead08723c640dd80491c76) (ReplayFast.packedGroup 6 0xca00ac1d30422000404d801516aa141c59c801901422a1200cc0010a5204cc00940158422091a006c00107ba08442968117034a0ab41d9835d099e23aa000c0050032003400a80010422026c99c8af8801b0054108809b001a17aa00cc01504221b42006c015001a0004108809b03a61bac377801905920cc408c83f505660cb41f180c902e608a200cc019023200548ad80150422026c377800103a613fa00cc0150422026c37786eb0032003400081d30036008406a80c902e600742768e9880433bbc2cf401d83a6035406481731cc9006e375800d04220a3404d4019842245dc01d401583a60004108809b0a1a2d52006c015000a06141088131062e0c34189800d0002026c296852b245644a41a2802f04a623f200ac01503761474294847b08ea46e40478449008500560c280050422026c129858a801b00140c2800d0422026c294852702de2e2c129801b005a2432006c185001a115c20e8014801b0614000821103a60034305800518750036108809b00020034002851d0a4e00642f8843b219a134a00cc3a9089e1074129400d830a003400ac00102de00141b6825302121a02006c21102620c4c186831b001a049c10885f106690036006841d0031003600c82110a4e0034162914900f6005200cc2110a3a149c26a804708a50036268800d002b061422a400d88721a0400282528003084428e852700020b2400680150032019400e8021026245dc03d83f5005230948a4831312de066c1a18eaf0872094c058826d04720a2c5b440218002003400a8019003a06146388068803300540008211003210f422082c10e8d006600a800d000221f43a4824509a2061422b4015801a000410885290a3a149c2f884430876425c032843f09a601ec39e806102e24314129400d8002084400680150be2110c39e843b212e01ec00c40158002005400ec02d003708449154015801a084404d81850002115c00a84cf00f6535c01f86aa802b084401d400d800200341088065030a00542f8843b212e01ec00c873b00fe084404d85290a3a11dc020401980ca0614294851d00c205c423b8252802b0004108809b0e921cfc0248070801b06141088443087a1382000c1850002005400082110136003401984e50a8500360008033027e04da000c16f042248ac00c8065042204c4267801b0042208422a841f0c2a000439e801d234200343639146803b019410884cf03a63b9c152816503de0174144801d299e1b82000c1d30a4e030c000800d00b900860dd844529ae1cfc18d8748803706142274019842248ac1088131096a4bbc2938cbd0a3a006426b818508aa040c47f401980ca049c1298527197a084409884cf299e0064108809b030a03f4a0986a50201006603284b50a4e32f4108809b0a5a14ac189830d030a056c22a839b0cb207fc0fd82a3004e040200ac04308a90046098803a800b00140bd8065003203c2002c005014200640328031002a1fcc088883f00221b8c2e240158036005400280a1003201940d18021056e019411e8368804301cc2ba90ff0f8e1eec45380f48037006c00a872d0009006e00a800507be028401880bb016e07dc29d83f9273e3f141344019802a0014050807500ca004428c80d10681004604f8004801f4d84106400582de003c0088004801f019400c836b06da0ab41de8015001e0a54002803d02ce0de484b90990b1e008c1fa4019800a0194202801905fe00541f18885003645dc0148623086d006e442801507c61464063914d0bf60e2a00cc065067a005428c83790331003e002800f002301ec219803a801f001400a8167080a0d24094400580ca00f40b3814b002a0de400c800f00a6001400d836d077a4e640088fc5008a00e41db4011877a1014342816708da4374008814f00ee0084109404580ca006c1b683bd000a00541bc801900a6059c0079399080a00f47e28039017201342274039880a1a1428c92f3029e084c0f980218c32114200dc015080a0014342806506f2014c00c800f007a006c010803900b2167c022837f099e04bc0ce804a808b005400c8053004200e402c809b007a059c02280708073052c1de8f5722920cfc02b90f48037005420280050d0a01941bc80530a32182c8f0838b0426006c1de84072411006e03280150a320de420280050d0a0e2c38b860b00a60064007803d029601642cf819f0d2a006c8a6826105aa057c01c404ba97e00e200dc167002a45dc0979149214a0df49e0400580ca0de40298019001e005428c8405003600141b6859f009e1a2412c8021040e133c043845480431c1c0634005802a0a540298019007a059c28c8405077a4e640108005008b04bc011d1492781001615683bd0296068c00a8405018e096400290ac80430ef40a5860b004203fc0258877017248f41c44021802200840fe401b80ca0de40298019001e00f40a580150a321014829825104ae45dc7e280c700d6182c00d836d05a6470416d90dd05c2144419d84508037019400a8519080a453444c838a803300541f18052801f003c1bc803a801f00f400a8019052a4f44007801b06f245dc4968065007a101422a88210d1243741b6805080330de4032803d002a14642028685008a014c18c852b004645dc4d080190cce4f440374023880a0c64295801500a606dc328809b007a1464063838b0c16)))) (q (q (ReplayFast.packedGroup 6 0x2b9c28680db0936026a00ec0050dd6003402f816502d229bc2ba80dd0a1a29c4389809a803309341234017802a028410d80110b8e00640008005002a43ac1d983e1002e10045d380a104361d54008800d00be05942c9820301be448c8e882a70dbe0074118801f0b4e050494a401f8142086c0068e9f0ca6031425b401d841223da00bc01501420f8400683ff06ba005c00c872d003713bc1c84019800a0054050800d0022017c0b283530016211c2898a78802f0004002801521d609cc2fa80a104360034008805f02ca1984313801702ea060200bc3e10122239200ac011000e2c3c0038015069e026a00ac005001a017c0038089161a2c0422c830702ca0054539823702d2104c00380ef060603dc5814015800e1a44002800d00be001c0448b0d0a9605943198b01096615d400a8107002e025c053846f05de20dca508aea802f0014003800d00be059486e805902ea2b0200ac005000e12cc006805f16160224586854b02ca18cc580830715521e041d78495115622b4400883b111e11bc4048233012e104c86e825f05ae2b5c2cf86af01de0b3c942863f15d6136c4464011800e000c58782770021001e00391ea80270014006805f02ca03cc5424007a55e001a007c005001a017c0b28175159d002e002800d00be059454088470a7d001e1f48843002e00140058007074a0594006805f118e229481988b10f36004c007831d153a00140b2800d00be231c458879b114a40cc2a583e90ace006400d82770012103c28480151549006e0028165001a017c46388b10f360e9498988ef15a900669c694d10135004e002800f07d2059459a8a79079a5344901840f2626026c0318add00562bc2003c00b001e2d4c59b801315f609dc5ab800715061624573839f0521001e002800f16a6004c57d827716ae0f3c006805f02ca054401b8355000d004600f8010801700140b2800d00be002c9b687c31162231c3dd8815063a2a7a005c00b002f00140b2800d00be2a0c1548a688017006400b801b000a0594006805f118e229481793df11621e6c81983a50a8a33f4163920329a233e446c827501361bac19b800b28162b1200dc005002e05940a5800f001a017c5a98b2b06124b841378ab9023e016417b8afa8033006c1e680188037003c5a9801f01f5006600287550296003c1f4800d00be05941d288c711621e6c00d827702d60fc418e853f0032132200dc00502ca003402f88c711621e6c1d2949707dd005e002816516ae005c00d82891541006e002800d024a017a00bc3e90011003e002800f001a0d640b2805f002e006c1d287f7118d00663e0805914d1005e002800f001a0594391805f0a2602b4343853f078a0dd453c400f848e000400c84b3001e10c427b87150e222bf400e8001001e12cc21884f70e2a005a007c3e910f2233c0078017800a00640b2800d06b22bec4a088ad1076017c2a586330e460fa4577880908260c0c12f83671fdd003e0008005119e12cc10083592202008c00785390eb236fc32e80271b89003e002800d06b21c8c1f4805f02ca14d4010800f025a009c3c4853f050e005c2478b56804f0014006825300be0594319866f0cd62cac2878b56801f0014006835902ca017c80c863316562d5c9ef88bf0f36003c1b74021800a0082011c001000a003402f81651ada3fbc29c863316562d5c3218ff30043189432e401d800a003400c835900be0594003830114e2242456a4019919e006200dc513166d0066002800d02ca017c1078013801e408440990330025003e002800e802b29bc02c8abc80274984595400f82ca0a2454f400b800a00042bb874f001a017c0b2800b15de046422c93df247e13ea006c0010579002e002816504de2bba004c3db079a2c3a001c0010012002c1b08131057a21c40014009802a02840058363001a04441b0800900da08ec04740098002002c1fd83ff002a003c1ef800d003e0af4032836306c20024a32801909fa01e402a916701ce14cc136919d20d21964009401980160ffc00a800f07be02841b1800d0222007c0328361013a221c04740098002002c1fd83ff002a003c1ef80a106c60034088801f057a01941b084330862023c4438833214609b4004919d0cb9005600783df003e002c032836107fe4c6c8298271124607fc04e826d18fe13f2007c001057a02841a680d30016019400f80a106c6003406a8111025a20fc72d400d8002002c14c800d22e60bcc39c843904bd003600084b3053208040058363014203640c883030e7206c2005c001001e0a64005800d02620364181844711fd004e2138452801f003c0058013263623fa009c035001f0364050800e8017002c38587470026036400a82b105a2110c47f401580161c2c3a3801301b2112c47f401389fa10fc157400b8016003601a80a1041a00349b0400ba45623fc26780a1015e002c05f400d80020a649f5844b082e4fda000c211013600140388001014200541088527099e04c4009801d0a1a2a0428383db04fa2cd4375800d0dd22b9497c854d0336017a009c119000202840c28165002a1a343e387cd114e22f400980192536456c53b87930035004e283800128da0ee40508a7921ce004a00cc0010142074c54180130a0e006406b401d802a074c9c284fe8037162c1088001026203641b0859480330004293819b01b2) (ReplayFast.packedGroup 4 0x4e1457d809b16560c2422c88470ad20d4c3dc88f90d350046007809f1505003e002800d0016017c0b286330126152c00783eb126a190c53b400f800a05940058003001a1dbc3ad834101261fe453881530f76229c07a88f90049002e0058015035a00140058165001a005402f80a1150a230c4529033165a0c1400981c1012e1cb2005c001000a003c005801521d61904050821b001a017c0b28253165629dc31981b30c0a2a4a007c0111652002e00a80a107c20044006801707660064007801b001500660028015002e0ecc050821b07c20044006805f02ca05d400c8a8315a2211c1a9801b8526415c47c801a80330004002800d00be05942ba80e5002a43ac32080a10c66006453486050cfe222c2869033013643fc25640198002001400a80170766003402f845901ca43ac32082730bea00440b283b108560c144468353012e09d417340178002001400b801521d6190405082730436004400e80190d5e087c3519451185a08d40108575003d0086002800d00be1164072800702ca2b9c537863307d6398c11b81b3111a3dbc302863e803f09cc37580a104360374286809b220229c43c88afa803b001400a82730dd602843aa800d00222b94007800b0aea03741da82930406264c048914f15f1006613980a104360064077801d1506)) (q (ReplayFast.packedGroup 2 0x5940048b030a8a15dc5808459253609bc45b8119023e04843c68aeb013612bc94b4009800a000414c800300161dbc003800d00be05943df8b0d0c66152c58086430012456c09a8935021a047c1d583af04ea2bac56b81051551000e0028001001a017c05080110a9a003c001800b0ede059404f83410ff2) (q (ReplayFast.packedGroup 1 0x1c0fc809a80030014000800b0aee1d3c006805f02ca1164321929b027222dc45d878d0f2e12bc0c4805a80130014000800300161d3c003800d00be) (ReplayFast.packedGroup 0 0xc0038b01000e000c006800500be00042a580891619001600480030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31608 : (runProg 6 (evenMask 217) (s31608,get4 s31608 0) p31608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R (R Z7786 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R Z1654 u128 128),Z5857,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2626,(R (R Z6817 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1210,(R (R Z4765 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1978,Z6118,Z1978,Z1978⟩,⟨(R Z2864 u64 64),Z7103,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z492,(R (R Z4028 u8 8) u72 72),Z492,Z492⟩,⟨Z1380,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1380,Z1380⟩,⟨Z2241,Z6368,Z2241,Z2241⟩,⟨Z3029,Z7330,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4358,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5387 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z4656,Z1127,Z1127⟩,⟨(R u100 Z1751 100),Z5982,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2682 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3866,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1251 u72 72),(R (R (R Z4798 u8 8) u72 72) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6164,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u49 Z2902 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4126 u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1402,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z7375,Z3051,Z3051⟩⟩,⟨⟨(R Z932 u84 84),Z4422,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1502 29),(R Z5446 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z6608,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,(R (R Z7632 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨(R u100 Z1851 100),Z6024,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨Z300,Z3927,Z300,Z300⟩,⟨Z1321,(R (R Z4815 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2146,Z6210,Z2146,Z2146⟩,⟨Z2968,Z7223,Z2968,Z2968⟩⟩,⟨⟨(R u12 Z579 12),Z4186,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),(R (R Z4892 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2332 45),Z6462,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),Z7506,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4478,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1534 93),Z5654,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z6692,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R Z7673 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z4727,Z1187,Z1187⟩,⟨(R Z1920 u103 103),Z6062,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2836 u103 103),Z7057,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4006 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z4833 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u44 Z2191 44),Z6264,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2994,Z7307,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z712 80),(R Z4302 u84 84),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1446,(R Z5316 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2364 109),Z6512,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),Z7535,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1003,Z4546,Z1003,Z1003⟩,⟨(R u93 Z1583 93),Z5804,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),Z6770,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,(R Z7707 u118 118),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7807 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1105,(R Z4624 u103 103),Z1105,Z1105⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2650,Z6823,Z2650,Z2650⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨Z1219,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1219,Z1219⟩,⟨Z1996,Z6128,Z1996,Z1996⟩,⟨Z2873,Z7112,Z2873,Z2873⟩⟩,⟨⟨Z504,(R (R Z4034 u8 8) u72 72),Z504,Z504⟩,⟨Z1385,(R (R Z4855 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u44 Z2248 44),Z6392,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3034,(R (R Z7342 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4367,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5397 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z7584,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,Z4663,Z1142,Z1142⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2726 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨(R u29 Z1255 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,Z6172,Z2070,Z2070⟩,⟨(R u113 Z2934 113),Z7176,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4142,Z554,Z554⟩,⟨Z1406,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3060 44),(R (R Z7394 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z941,(R Z4439 u103 103),Z941,Z941⟩,⟨(R u29 Z1506 29),Z5480,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6624,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R Z7638 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨(R u100 Z1860 100),Z6032,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2802,Z6956,Z2802,Z2802⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1328,(R (R Z4820 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨Z2978,(R (R Z7237 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4258 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1423 12),(R (R Z4896 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2336 45),(R Z6476 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7512,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z991,Z4487,Z991,Z991⟩,⟨(R u29 Z1554 29),(R Z5681 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R Z7678 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1195,Z1195⟩,⟨Z1940,Z6078,Z1940,Z1940⟩,⟨Z2840,(R (R Z7067 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4014 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z4837 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2203,Z6284,Z2203,Z2203⟩,⟨Z2998,Z7311,Z2998,Z2998⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4314,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5336 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2384 45),Z6528,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3207 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1007,(R Z4592 u103 103),Z1007,Z1007⟩,⟨Z1606,(R Z5820 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6794,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3538,Z7719,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7817 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1114,(R Z4639 u103 103),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2654 u36 36),Z6830,(R Z2654 u36 36),(R Z2654 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z4790 u8 8) u72 72) u84 84),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨(R (R Z2888 u118 118) u128 128),Z7120,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4038 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1391,Z1391⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6404,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3042,(R Z7348 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z906,Z4388,Z906,Z906⟩,⟨(R u93 Z1494 93),(R Z5404 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),Z6580,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3327,Z7603,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u118 118),Z4668,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u100 Z1799 100),Z5998,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2743,Z6905,Z2743,Z2743⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6188,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2947,Z7203,Z2947,Z2947⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4162,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1410,(R (R Z4884 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,Z7490,Z3067,Z3067⟩⟩,⟨⟨Z959,Z4455,Z959,Z959⟩,⟨(R u29 Z1510 29),(R Z5563 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z6660,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3384,(R Z7647 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z4712,Z1177,Z1177⟩,⟨(R u100 Z1867 100),Z6046,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2817,Z6971,Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R (R Z4824 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨Z2986,Z7261,Z2986,Z2986⟩⟩,⟨⟨Z671,(R Z4277 u84 84),Z671,Z671⟩,⟨(R u12 Z1427 12),(R (R Z4900 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2356 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7518,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z995,Z4507,Z995,Z995⟩,⟨(R u29 Z1564 29),Z5734,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R Z7696 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R (R Z4756 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2846,Z7086,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1359,(R (R Z4842 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2229,(R (R Z6292 u64 64) u128 128),Z2229,Z2229⟩,⟨Z3006,Z7317,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4334,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1470 29),(R Z5352 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6536,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3233 u64 64),Z7562,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4600,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5833 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6802,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3543,Z7728,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u65 Z24 65)⟩,⟨Z1119,(R Z4647 u103 103),Z1119,Z1119⟩,⟨(R Z1735 u36 36),Z5974,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2666 100),Z6835,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨Z1242,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1242,Z1242⟩,⟨Z2038,(R Z6152 u118 118),Z2038,Z2038⟩,⟨(R (R Z2892 u118 118) u128 128),Z7141,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4043 u8 8) u72 72),Z512,Z512⟩,⟨Z1395,(R (R Z4872 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6412,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3047,(R (R Z7361 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z927,Z4414,Z927,Z927⟩,⟨(R u93 Z1498 93),(R Z5413 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6592,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R (R Z7611 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,Z4677,Z1154,Z1154⟩,⟨(R u100 Z1845 100),(R Z6012 u118 118),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2752,(R Z6927 u118 118),Z2752,Z2752⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,(R (R Z4811 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6198,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,Z7211,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z567 12),Z4175,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1414,(R (R Z4888 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3082,Z7497,Z3082,Z3082⟩⟩,⟨⟨Z980,Z4466,Z980,Z980⟩,⟨(R u93 Z1530 93),Z5587,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R Z6676 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7661,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨(R u45 Z1873 45),Z6054,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,Z7039,Z2828,Z2828⟩⟩,⟨⟨Z406,(R (R Z3998 u8 8) u72 72),Z406,Z406⟩,⟨Z1344,(R (R Z4829 u8 8) u72 72),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z6252,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,(R (R (R Z7286 u64 64) u118 118) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),(R Z4288 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1432 12),(R Z5079 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2360 109),Z6498,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z999,Z4527,Z999,Z999⟩,⟨(R u29 Z1568 29),(R Z5793 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,(R (R Z4761 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1973 u118 118),(R (R Z6098 u64 64) u128 128),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2853,(R (R Z7094 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4024 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1369,(R (R Z4846 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6358,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z7321,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4342,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),(R Z5364 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z6550 u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3255,Z7570,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z1076 93),Z4611,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u80 Z1640 80),Z5847,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3550,(R (R Z7740 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7796 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1096,Z4619,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z6818,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z149 12),Z3817,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1212,(R (R Z4766 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1983,Z6120,Z1983,Z1983⟩,⟨(R Z2865 u64 64),(R (R Z7106 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z495,(R (R Z4030 u8 8) u72 72),Z495,Z495⟩,⟨Z1381,(R (R Z4852 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z6378,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3031,(R (R Z7331 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5388 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),Z6564,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,Z7579,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,Z4659,Z1132,Z1132⟩,⟨(R u100 Z1752 100),Z5984,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2705,Z6870,Z2705,Z2705⟩⟩,⟨⟨(R Z269 u8 8),Z3868,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4799 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2056 u8 8) u36 36),(R (R Z6166 u64 64) u128 128),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u113 Z2921 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4130,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1403,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R (R Z7376 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z933 u84 84),Z4426,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1503 29),Z5453,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R Z6612 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1169,Z4687,Z1169,Z1169⟩,⟨(R u100 Z1854 100),(R (R Z6026 u64 64) u128 128),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2795,Z6949,Z2795,Z2795⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3978 u8 8) u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1322,(R (R Z4817 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u44 Z2150 44),Z6212,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2970,(R (R Z7226 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4187,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1420,(R (R Z4893 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u45 Z2333 45),Z6464,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7507 u118 118),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4479,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1535 93),Z5660,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),Z6696,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z7674,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,Z4730,Z1192,Z1192⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R Z2837 u103 103),Z7059,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4007 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z4834 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u44 Z2197 44),Z6272,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2995,Z7308,Z2995,Z2995⟩⟩,⟨⟨Z722,(R Z4306 u84 84),Z722,Z722⟩,⟨Z1452,(R Z5318 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2365 109),(R Z6516 u118 118),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z7536,Z3183,Z3183⟩⟩,⟨⟨Z1004,Z4547,Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z5811,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z7708,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7808 u118 118),(R u1 Z14 1)⟩,⟨Z1107,(R Z4627 u103 103),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2651 u36 36),(R Z6824 u118 118),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1222 u8 8),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1998,Z6130,Z1998,Z1998⟩,⟨Z2876,Z7114,Z2876,Z2876⟩⟩,⟨⟨Z505,(R (R Z4035 u8 8) u72 72),Z505,Z505⟩,⟨Z1388,(R (R Z4856 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z6398 u64 64) u128 128),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3035,Z7344,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5399 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),Z6570,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3320,(R (R Z7587 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u118 118),Z4664,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1787 u36 36),Z5992,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2731 u118 118),Z6887,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨Z1278,(R (R Z4804 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u100 Z2073 100),Z6180,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2939 113),Z7177,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,⟨Z1407,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6436,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R (R Z7396 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z942,Z4442,Z942,Z942⟩,⟨(R u29 Z1507 29),Z5539,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1173,Z4703,Z1173,Z1173⟩,⟨(R u100 Z1863 100),Z6034,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2807,Z6957,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,(R (R Z4821 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2170,Z6224,Z2170,Z2170⟩,⟨Z2979,(R Z7243 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4262 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,(R (R Z4897 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z6480,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z7513,Z3105,Z3105⟩⟩,⟨⟨Z992,Z4494,Z992,Z992⟩,⟨(R u29 Z1555 29),Z5689,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R (R Z7684 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1196,(R (R Z4753 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨Z2841,Z7082,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4015 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z4838 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2206,Z6288,Z2206,Z2206⟩,⟨Z2999,Z7314,Z2999,Z2999⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4316,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5341 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2385 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7553,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z1008,Z4594,Z1008,Z1008⟩,⟨(R Z1627 u16 16),(R Z5824 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2591 49),Z6795,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3539,(R (R Z7722 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u65 Z21 65)⟩,⟨Z1116,(R Z4640 u103 103),Z1116,Z1116⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u100 Z2660 100),Z6831,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1229,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1229,Z1229⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R Z2889 u118 118),Z7122,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4039 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,(R (R Z4869 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6406,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3044,Z7349,Z3044,Z3044⟩⟩,⟨⟨Z907,Z4394,Z907,Z907⟩,⟨(R u93 Z1495 93),(R Z5405 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),(R Z6582 u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3328,(R (R Z7604 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u118 118),Z4670,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u100 Z1800 100),Z6000,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2748,(R Z6912 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u93 Z1292 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6190,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,Z7205,Z2953,Z2953⟩⟩,⟨⟨(R Z562 u76 76),Z4163,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R (R Z4885 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3068 44),Z7491,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z960,Z4458,Z960,Z960⟩,⟨(R u93 Z1527 93),Z5568,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,(R (R Z7651 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1178,Z4714,Z1178,Z1178⟩,⟨(R (R u100 Z1868 100) u108 108),Z6048,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2818,(R (R Z6981 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z3994 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1336,(R (R Z4825 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z2183 u108 108),Z6244,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2987,(R (R Z7264 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4280 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u12 Z1429 12),(R (R Z4901 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2357 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7521 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z996,Z4510,Z996,Z996⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5747,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z7697,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z4757 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1963,Z6090,Z1963,Z1963⟩,⟨Z2847,Z7089,Z2847,Z2847⟩⟩,⟨⟨Z465,(R (R (R Z4020 u8 8) u72 72) u103 103),Z465,Z465⟩,⟨Z1360,(R (R Z4843 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨Z3009,Z7318,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4336,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1473 29),(R Z5354 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2396 45),Z6538,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z4607,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5836 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3545,(R (R Z7729 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u65 Z25 65)⟩,⟨Z1121,(R Z4648 u103 103),Z1121,Z1121⟩,⟨(R Z1736 u36 36),Z5976,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2668 100),(R (R Z6838 u64 64) u128 128),(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨Z264,Z3854,Z264,Z264⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4795 u8 8) u72 72) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2044,Z6154,Z2044,Z2044⟩,⟨Z2893,Z7148,Z2893,Z2893⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4044 u8 8) u72 72),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1396,(R (R Z4873 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6414,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3048,Z7362,Z3048,Z3048⟩⟩,⟨⟨Z929,Z4415,Z929,Z929⟩,⟨(R u93 Z1499 93),(R Z5414 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7622 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,Z4679,Z1155,Z1155⟩,⟨(R u100 Z1847 100),Z6014,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2754,(R (R Z6931 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z297 u72 72),Z3884,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1309,(R (R Z4812 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z7213,Z2964,Z2964⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4178,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1416 12),(R (R Z4889 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3087,(R (R Z7500 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z981,Z4467,Z981,Z981⟩,⟨(R u93 Z1531 93),Z5595,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z6680 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R Z7662 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,Z4723,Z1182,Z1182⟩,⟨(R u109 Z1905 109),Z6056,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,Z7049,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3999 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1345,Z1345⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨Z2991,Z7287,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z709 80),(R Z4294 u84 84),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u12 Z1433 12),Z5093,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2361 109),Z6500,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨Z1000,Z4538,Z1000,Z1000⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5795 u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2577 49),Z6766,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3806,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1205,(R (R Z4762 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1974 u118 118),(R (R Z6100 u64 64) u128 128),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2856,Z7095,Z2856,Z2856⟩⟩,⟨⟨Z476,(R (R Z4025 u8 8) u72 72),Z476,Z476⟩,⟨Z1370,(R (R Z4847 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6360,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3023,Z7323,Z3023,Z3023⟩⟩,⟨⟨Z830,Z4350,Z830,Z830⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5370 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2411 109),(R Z6552 u118 118),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3258 u128 128),Z7572,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4612,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u80 Z1644 80),Z5848,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2615 113),Z6810,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3561,(R (R Z7747 u64 64) u128 128),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7803 u118 118),(R u1 Z6 1)⟩,⟨Z1099,Z4620,Z1099,Z1099⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5860,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,Z6820,Z2646,Z2646⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3820,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1214,(R (R Z4767 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1984,Z6124,Z1984,Z1984⟩,⟨(R Z2866 u64 64),Z7107,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z502,(R (R Z4031 u8 8) u72 72),Z502,Z502⟩,⟨Z1383,(R (R Z4853 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u44 Z2245 44),(R Z6382 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3032,Z7332,Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5389 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),(R (R Z6566 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,Z4660,Z1133,Z1133⟩,⟨(R u100 Z1753 100),Z5986,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2719 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3873,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4800 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u100 Z2067 100),(R (R Z6168 u64 64) u128 128),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2928 113),Z7174,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4134,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z6430 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R (R Z7387 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z934,Z4434,Z934,Z934⟩,⟨(R u29 Z1504 29),(R Z5473 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z6616,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,Z7635,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1170,Z4691,Z1170,Z1170⟩,⟨(R u100 Z1856 100),(R (R Z6028 u64 64) u128 128),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2796,Z6950,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3979 u8 8) u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1323,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨(R u44 Z2151 44),(R Z6216 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2975,Z7227,Z2975,Z2975⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4254 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u12 Z1421 12),(R (R Z4894 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2334 45),Z6472,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3102 u108 108),Z7508,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z988,(R Z4483 u103 103),Z988,Z988⟩,⟨(R u93 Z1536 93),(R Z5672 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z7676,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z4731,Z1193,Z1193⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨(R Z2838 u103 103),Z7064,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4008 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z4835 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u44 Z2198 44),(R Z6276 u118 118),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2996,Z7309,Z2996,Z2996⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4308 u84 84),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5323 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨(R (R Z3205 u118 118) u128 128),Z7537,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z1005,Z4551,Z1005,Z1005⟩,⟨(R u93 Z1592 93),Z5812,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,(R (R Z7711 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u1 Z18 1)⟩,⟨Z1108,(R Z4628 u103 103),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u36 36),Z6825,(R Z2652 u36 36),(R Z2652 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1223,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1223,Z1223⟩,⟨Z1999,Z6134,Z1999,Z1999⟩,⟨Z2885,(R (R Z7117 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4036 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1389,(R (R Z4857 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z6400 u64 64) u128 128),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3037,Z7345,Z3037,Z3037⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨(R u93 Z1492 93),(R Z5400 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z6572,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3321,Z7599,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R Z1144 u118 118),Z4666,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1788 u36 36),Z5994,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2736,Z6890,Z2736,Z2736⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6182,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2942,(R (R Z7187 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4155,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1408,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6438,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3062 44),(R (R Z7397 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z943,Z4450,Z943,Z943⟩,⟨(R u29 Z1508 29),Z5555,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z6656 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3380,Z7641,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨(R (R u100 Z1865 100) u108 108),Z6035,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2810,(R (R Z6958 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3990 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1330,(R (R Z4822 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2172,(R (R Z6231 u64 64) u128 128),Z2172,Z2172⟩,⟨Z2984,(R (R Z7247 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4266 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1425 12),(R (R Z4898 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2338 45),Z6484,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z993,Z4502,Z993,Z993⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5693,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2551 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7686 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1197,(R (R Z4754 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1945,(R Z6082 u118 118),Z1945,Z1945⟩,⟨Z2843,Z7084,Z2843,Z2843⟩⟩,⟨⟨Z455,(R (R Z4016 u8 8) u72 72),Z455,Z455⟩,⟨Z1357,(R (R Z4840 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2209,(R (R Z6290 u64 64) u128 128),Z2209,Z2209⟩,⟨Z3000,(R Z7315 u118 118),Z3000,Z3000⟩⟩,⟨⟨(R u80 Z819 80),Z4318,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5349 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6532 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3209 u118 118),(R (R Z7556 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R Z1628 u64 64),(R Z5825 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R Z7723 u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7839 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1117,(R Z4643 u103 103),Z1117,Z1117⟩,⟨(R Z1733 u36 36),Z5964,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2662 100),Z6833,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨Z1231,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1231,Z1231⟩,⟨Z2032,Z6148,Z2032,Z2032⟩,⟨(R (R Z2890 u118 118) u128 128),Z7124,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z510,(R (R Z4040 u8 8) u72 72),Z510,Z510⟩,⟨Z1393,(R (R Z4870 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6408,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3045,Z7351,Z3045,Z3045⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨(R u93 Z1496 93),(R Z5409 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2504 49),(R Z6584 u118 118),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3333,Z7606,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u100 Z1801 100),Z6006,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2749,(R (R Z6916 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6192,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2958,Z7206,Z2958,Z2958⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4164,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1412,(R (R Z4886 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3072 44),Z7492,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z962,Z4462,Z962,Z962⟩,⟨(R u93 Z1528 93),Z5581,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,Z7654,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨Z1179,Z4715,Z1179,Z1179⟩,⟨(R (R u100 Z1869 100) u108 108),Z6050,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2820,(R Z6987 u118 118),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z3995 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1341,(R (R Z4826 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z6248,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2988,(R (R Z7271 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4284 u84 84) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1430 12),(R (R Z4902 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2358 109),Z6494,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7522,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z997,Z4519,Z997,Z997⟩,⟨(R u29 Z1566 29),Z5751,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),Z6752,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R Z4759 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z1971 u118 118),Z6092,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2850,Z7091,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4022 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1362,(R (R Z4844 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨Z3012,(R (R Z7319 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4338 u103 103),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1474 29),(R Z5359 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6540,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R Z3235 u64 64),Z7567,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4608,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5839,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6806,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3546,(R (R Z7731 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z26 65)⟩,⟨Z1122,Z4651,Z1122,Z1122⟩,⟨(R u100 Z1749 100),Z5978,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2671 100),(R (R Z6855 u64 64) u128 128),(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨Z265,Z3855,Z265,Z265⟩,⟨(R Z1249 u84 84),(R (R (R Z4796 u8 8) u72 72) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6156,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u49 Z2895 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4046 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1400,(R (R Z4874 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,Z7366,Z3049,Z3049⟩⟩,⟨⟨(R Z930 u84 84),Z4416,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1500,(R Z5416 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R (R Z7629 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,Z4681,Z1158,Z1158⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,Z6946,Z2755,Z2755⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨Z1316,(R (R Z4813 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2133,Z6202,Z2133,Z2133⟩,⟨Z2965,(R (R Z7214 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4179,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1417,(R (R Z4890 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u45 Z2330 45),Z6456,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z7501,Z3093,Z3093⟩⟩,⟨⟨(R Z983 u84 84),Z4468,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1532 93),Z5605,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,Z7663,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z4724,Z1183,Z1183⟩,⟨(R u109 Z1906 109),Z6058,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2834 u103 103),Z7050,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4001 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R (R Z4831 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2188 u108 108),Z6258,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,(R (R Z7291 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z710 80),(R Z4298 u84 84),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1440,Z5174,Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z6504,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3180 u64 64),(R (R Z7530 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1001,Z4539,Z1001,Z1001⟩,⟨(R u93 Z1580 93),Z5799,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z6767,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,(R (R Z7704 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R (R Z4763 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z1975 u118 118),Z6108,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2859,Z7096,Z2859,Z2859⟩⟩,⟨⟨Z478,(R (R Z4026 u8 8) u72 72),Z478,Z478⟩,⟨Z1374,(R (R Z4848 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z2239 u108 108),Z6362,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3026,Z7326,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5383 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6554,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),(R Z7573 u118 118),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4615,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u80 Z1646 80),Z5851,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3563,Z7774,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7804,(R u1 Z7 1)⟩,⟨Z1101,(R Z4623 u103 103),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2649 u36 36),Z6821,(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3823,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1216,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1216,Z1216⟩,⟨Z1987,Z6126,Z1987,Z1987⟩,⟨Z2872,Z7110,Z2872,Z2872⟩⟩,⟨⟨Z503,(R (R Z4032 u8 8) u72 72),Z503,Z503⟩,⟨Z1384,(R (R Z4854 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6386,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3033,Z7341,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6567 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z4662,Z1135,Z1135⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨(R u113 Z2720 113),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1254,(R (R Z4801 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u100 Z2068 100),Z6170,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2933 113),Z7175,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1405,Z1405⟩,⟨(R u109 Z2318 109),(R Z6432 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3055 44),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z936,Z4435,Z936,Z936⟩,⟨(R u29 Z1505 29),Z5474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,Z4698,Z1171,Z1171⟩,⟨(R u100 Z1857 100),Z6030,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2797,Z6953,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3980 u8 8) u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1327,(R (R Z4819 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u44 Z2152 44),Z6219,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2976,(R Z7233 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4256 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1422,(R (R Z4895 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u45 Z2335 45),(R Z6474 u118 118),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7511 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z990,Z4486,Z990,Z990⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R (R Z7677 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,Z4732,Z1194,Z1194⟩,⟨Z1937,Z6072,Z1937,Z1937⟩,⟨(R Z2839 u103 103),Z7066,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4013 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R (R Z4836 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u44 Z2199 44),Z6280,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2997,Z7310,Z2997,Z2997⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4310 u84 84),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1462 u76 76),(R Z5325 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z1006,(R Z4591 u103 103),Z1006,Z1006⟩,⟨(R u93 Z1594 93),(R Z5819 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),Z6793,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,(R Z7718 u118 118),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7814 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1111,(R Z4636 u103 103),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2653 u36 36),(R (R Z6828 u64 64) u128 128),(R Z2653 u36 36),(R Z2653 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u8 8),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨(R (R Z2887 u118 118) u128 128),Z7119,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4037 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1390,(R (R Z4858 u8 8) u72 72),Z1390,Z1390⟩,⟨(R u44 Z2254 44),Z6402,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3041,Z7347,Z3041,Z3041⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨(R u93 Z1493 93),(R Z5401 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6578,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u118 118),Z4667,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1789 u36 36),Z5996,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2742,Z6903,Z2742,Z2742⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u93 Z1286 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨Z2946,Z7202,Z2946,Z2946⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4159 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1409,(R (R Z4883 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3066 44),Z7489,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z957,Z4454,Z957,Z957⟩,⟨(R u29 Z1509 29),(R Z5562 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z6658,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,(R (R Z7642 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,Z4710,Z1175,Z1175⟩,⟨(R (R u100 Z1866 100) u108 108),Z6036,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2815,Z6959,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3991 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1333,(R (R Z4823 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2179,(R (R Z6232 u64 64) u128 128),Z2179,Z2179⟩,⟨Z2985,(R (R Z7256 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4270 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1426,(R (R Z4899 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2339 45),Z6488,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7517 u118 118),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z994,Z4506,Z994,Z994⟩,⟨(R u29 Z1557 29),(R Z5729 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),Z6719,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R (R Z7687 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1198,(R (R Z4755 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1948,(R Z6084 u118 118),Z1948,Z1948⟩,⟨Z2844,Z7085,Z2844,Z2844⟩⟩,⟨⟨Z459,(R (R (R Z4018 u8 8) u72 72) u103 103),Z459,Z459⟩,⟨Z1358,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨Z2215,(R (R Z6291 u64 64) u128 128),Z2215,Z2215⟩,⟨Z3005,Z7316,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4322,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1468 29),(R Z5350 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6534,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R (R (R Z7560 u64 64) u118 118) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1042,Z4599,Z1042,Z1042⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5832 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6801 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,(R (R (R Z7726 u64 64) u118 118) u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R (R Z7842 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1118,(R Z4644 u103 103),Z1118,Z1118⟩,⟨(R Z1734 u36 36),Z5968,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,(R Z6834 u118 118),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3845,Z247,Z247⟩,⟨Z1236,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1236,Z1236⟩,⟨Z2033,(R Z6150 u118 118),Z2033,Z2033⟩,⟨(R Z2891 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4042 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1394,(R (R Z4871 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6410,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3046,(R (R Z7352 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z926,Z4410,Z926,Z926⟩,⟨(R u93 Z1497 93),(R Z5412 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z7608,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,Z4672,Z1149,Z1149⟩,⟨(R Z1817 u103 103),Z6008,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z6918,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1304,(R (R Z4810 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6196,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2959,Z7209,Z2959,Z2959⟩⟩,⟨⟨(R Z564 u79 79),Z4167,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,(R (R Z4887 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6450,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z7495,Z3080,Z3080⟩⟩,⟨⟨Z979,Z4463,Z979,Z979⟩,⟨(R u93 Z1529 93),Z5585,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,(R (R Z7659 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,Z4716,Z1180,Z1180⟩,⟨(R (R u100 Z1870 100) u108 108),Z6052,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2822,(R (R Z6991 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z3996 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1342,(R (R Z4827 u8 8) u72 72),Z1342,Z1342⟩,⟨(R Z2185 u108 108),Z6250,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,(R (R Z7282 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z696 u13 13),(R Z4286 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1431,(R (R Z4903 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u109 Z2359 109),Z6496,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7525,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z998,(R Z4523 u103 103),Z998,Z998⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5792 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2575,Z6760,Z2575,Z2575⟩,⟨Z3495,(R Z7700 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1202,Z1202⟩,⟨Z1972,Z6096,Z1972,Z1972⟩,⟨Z2852,Z7092,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4023 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1368,(R (R Z4845 u8 8) u72 72),Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z6356,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,Z7320,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4340 u103 103),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1476 29),(R Z5360 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6546,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3237,Z7569,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1070 93),Z4610,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u80 Z1638 80),Z5840,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3547,(R (R Z7732 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z4652,Z1124,Z1124⟩,⟨(R u100 Z1750 100),Z5980,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2676 u84 84),Z6857,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4797 u8 8) u72 72) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6160,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u49 Z2901 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4047 u8 8) u72 72),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1401,(R (R Z4875 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6420,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R (R Z7369 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R Z931 u84 84),Z4418,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1501 29),Z5422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R (R Z7631 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,Z4683,Z1160,Z1160⟩,⟨(R u100 Z1850 100),Z6020,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2757,Z6947,Z2757,Z2757⟩⟩,⟨⟨(R Z299 u72 72),Z3886,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1317,(R (R Z4814 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨Z2967,Z7216,Z2967,Z2967⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4184,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1418,(R (R Z4891 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z6460,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7502,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4470,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1533 93),Z5621,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R (R Z7666 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,Z4726,Z1184,Z1184⟩,⟨(R u109 Z1917 109),Z6060,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2835,Z7054,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4002 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1348,(R (R Z4832 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z2993,(R (R Z7292 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z711 80),(R Z4300 u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1443,(R Z5313 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2363 109),Z6510,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z7533,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1002,Z4542,Z1002,Z1002⟩,⟨(R u93 Z1581 93),Z5801,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z6768,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,Z7706,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨Z1208,(R (R Z4764 u8 8) u72 72),Z1208,Z1208⟩,⟨(R Z1976 u118 118),Z6114,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2861 u64 64),Z7099,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z491,(R (R Z4027 u8 8) u72 72),Z491,Z491⟩,⟨Z1376,(R (R Z4850 u8 8) u72 72),Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6366,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3028,Z7328,Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4356,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R Z5386 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6556,Z2435,Z2435⟩,⟨(R Z3260 u128 128),Z7574,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4616,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1649 80),Z5852,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2617 113),Z6814,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,(R (R Z7775 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31608 ok31608)
