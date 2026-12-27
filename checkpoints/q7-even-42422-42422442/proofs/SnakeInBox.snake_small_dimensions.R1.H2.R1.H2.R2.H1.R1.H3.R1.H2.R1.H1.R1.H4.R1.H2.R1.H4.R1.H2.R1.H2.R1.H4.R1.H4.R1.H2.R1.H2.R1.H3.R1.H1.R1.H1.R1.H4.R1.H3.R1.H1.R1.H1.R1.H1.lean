import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 14362673238) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929188018558074372242) (lf 137998775836694) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1908945)) (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002857885867424645268) (lf 16913072252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1130493676490096662) (lf 1810643) (lf 1810643)) (lf 9372063017957162926262)) (node (node (lf 46732801187861) (lf 1008913530995081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 136351120162862) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 1130537660848177232) (lf 843843) (lf 843843)) (lf 3326211)) (node (node (lf 15101075615) (lf 100066832859152) (lf 15101075615) (lf 15101075615)) (node (lf 119311039013001) (lf 1144050656471924782) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 972891874627551270) (lf 136904835915977) (lf 136904835915977)) (lf 3342661))) (node (node (node (lf 1597575) (lf 95668450738192) (lf 1597575) (lf 1597575)) (node (lf 131403384971407) (lf 138550008840236) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 1130512367248523272) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727329169461)) (node (node (lf 1155085) (lf 136352529350684) (lf 1155085) (lf 1155085)) (node (lf 1107989974287310998) (lf 16644735060) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369941) (lf 936838887815544859) (lf 8389369941) (lf 8389369941)) (lf 136905641238713)) (node (node (lf 1237015) (lf 112163272900684) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 16644636840) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 7674476113383164837896) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 10773348927598900822020) (lf 864791188308672528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162635) (lf 136352865108022) (lf 59928820162635) (lf 59928820162635)) (lf 15772246187) (lf 3178841))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 112162266251316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415255) (lf 1130517865075179532) (lf 135804250415255) (lf 135804250415255)) (lf 134705544077493)) (node (node (lf 918820095354028164) (lf 112161461657676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1116994424628740264) (lf 7822338307344378200092) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510338127) (lf 138005084799014) (lf 6510338127) (lf 6510338127)) (lf 68727329366077)) (node (node (lf 963870386419851410) (lf 136354475565152) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 565315) (lf 1144031964371599446) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 9076464695083194810382) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 10846928735012479320070) (lf 100066027552796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132620) (lf 9372081002112122585152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906676941) (lf 3162467))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740181) (lf 138550679928886) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 1130534357884059662) (lf 123709622509769) (lf 123709622509769)) (lf 136905775538359)) (node (node (lf 1140973577) (lf 109964250415148) (lf 1140973577) (lf 1140973577)) (node (lf 2056363) (lf 1008893184392675358) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 138004547862596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089209)) (node (node (lf 85837127663780156267462668) (lf 14227767312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736546106338197510) (lf 1135043457082949676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 7674584206371291693076) (lf 16577798375) (lf 16577798375)) (lf 3211577)) (node (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 9298113888429124780108) (lf 53331750395921) (lf 53331750395921)) (lf 13503584176538450182222) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 1062952877763674276) (lf 17047027838) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 138003205521435) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691)) (node (node (lf 900812293645844612) (lf 2031683) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772698647) (lf 117661435084876) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1130512368188047382) (lf 1827019) (lf 1827019)) (lf 136905775554777)) (node (node (lf 117108525670547) (lf 136351656206390) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 954862088324022324) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 1130534362850115672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 123158188507292) (lf 138549740404752) (lf 123158188507292) (lf 123158188507292)) (node (lf 972891882211819656) (lf 864790089736650804) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241449) (lf 8560226100085774745656) (lf 15638241449) (lf 15638241449)) (lf 3293511))) (node (node (node (lf 1335443) (lf 112161125400592) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260750) (lf 105564793733166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 1130533257969762312) (lf 48934106587159) (lf 48934106587159)) (lf 136905641320629)) (node (node (lf 42334217707533) (lf 107212987547678) (lf 42334217707533) (lf 42334217707533)) (node (lf 171527639580724) (lf 16644751446) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389369885) (lf 1130533259848810532) (lf 8389369885) (lf 8389369885)) (lf 16711884985)) (node (node (lf 10256777031044682629126) (lf 136353133649996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114341567) (lf 136353133428812) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 99517145063557) (lf 105558351282192) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 1117009268034928694) (lf 44535388872717) (lf 44535388872717)) (lf 68726792478765) (lf 3391835))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9150688575524852891828)) (node (node (lf 43432789811215) (lf 116561320149076) (lf 43432789811215) (lf 43432789811215)) (node (lf 516123) (lf 1117015863359963164) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 1130517868027969592) (lf 8523604055) (lf 8523604055)) (lf 14020088513050138345532)) (node (node (lf 237595) (lf 1144052854756982908) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 138555109474428) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044913185855160334) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 88859811120685952352403462) (lf 10469621788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523106831) (lf 117661166649422) (lf 44535523106831) (lf 44535523106831)) (lf 15906480301) (lf 3309923))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447573) (lf 12885540928) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762026697) (lf 1130493676355878932) (lf 136903762026697) (lf 136903762026697)) (lf 136905775308983)) (node (node (lf 5435957261) (lf 810743601377476654) (lf 5435957261) (lf 5435957261)) (node (lf 4362575925) (lf 1144050655398182942) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 1130517868967493702) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2072801)) (node (node (lf 8117414155484147122316) (lf 16912449552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023044231) (lf 900819992709611566) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 936838887815561252) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 15101206729) (lf 136353803845710) (lf 15101206729) (lf 15101206729)) (lf 16040911023) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 105564659515436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1130480481410842632) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 1006739467) (lf 16913031292) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258007) (lf 139651667968076) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 1130533258909286422) (lf 2056395) (lf 2056395)) (lf 16712130745)) (node (node (lf 117110136348821) (lf 13423108174) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592311) (lf 109964049055808) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 319523) (lf 94563234840592) (lf 319523) (lf 319523)) (node (lf 1044953874766045320) (lf 1117015864970575924) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16712016041) (lf 1107999865461932100) (lf 16712016041) (lf 16712016041)) (lf 3490125))) (node (node (node (lf 872488965) (lf 123158389325840) (lf 872488965) (lf 872488965)) (node (lf 3154485265) (lf 116559910174766) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254295) (lf 1130481581190922252) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028053)) (node (node (lf 95118293049483) (lf 94569274638371) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719529) (lf 138553498501216) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 138001057775654) (lf 16980353237) (lf 16980353237)) (lf 1024123)) (node (node (lf 118208171532435) (lf 116561319460942) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 16644374606) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 125906229502117) (lf 138555109113872) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 954873085050912832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676) (lf 3539291))) (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 137998239055886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975260759)) (node (node (lf 96217938911371) (lf 16644595880) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 774706002561171486) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130534360702631992) (lf 8523603999) (lf 8523603999)) (lf 69826975227999)) (node (node (lf 1286299) (lf 11543085072) (lf 1286299) (lf 1286299)) (node (lf 46734412128261) (lf 9297942734051098345516) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 9002839848374808018958) (lf 7047274535) (lf 7047274535)) (lf 3457325)) (node (node (lf 128105521160329) (lf 16644276252) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 139651399532622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127393965) (lf 3228009))) (node (node (node (lf 891795199122014343) (lf 639043) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 103915996881045) (lf 16644571200) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117012018962530504) (lf 1130512368053829652) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204310323415)) (node (node (lf 1543675923) (lf 107214061289518) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 918828893258481708) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1130534361642156102) (lf 1843421) (lf 1843421)) (lf 2040001)) (node (node (lf 10551960982613777399822) (lf 136349911056400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 1116998272381616174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 197919140266084) (lf 7969930278730879074340) (lf 197919140266084) (lf 197919140266084)) (lf 3408193)) (node (node (lf 3020251173) (lf 139648580960286) (lf 3020251173) (lf 3020251173)) (node (lf 7718215763) (lf 138555109113934) (lf 7718215763) (lf 7718215763)) (lf 1144045712696983726) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 1597456) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269854716114) (lf 1130493675550572552) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727329415253)) (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 855785096552530070) (lf 2031694) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510321741) (lf 137999715450916) (lf 6510321741) (lf 6510321741)) (lf 16712114409)) (node (node (lf 954862087519248530) (lf 16644636867) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309039) (lf 13423149134) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 1400995) (lf 864786790262095888) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 9076770976141740277840) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 10940022812) (lf 1409392645) (lf 1409392645)) (node (lf 167128854790160) (lf 138550143057966) (lf 167128854790160) (lf 167128854790160)) (node (lf 65426780905495) (lf 137998104838156) (lf 65426780905495) (lf 65426780905495)) (lf 136905641074869)) (node (node (lf 112710479093893) (lf 105564391891008) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184565) (lf 139654889193596) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 138003205521446) (lf 16980353181) (lf 16980353181)) (lf 2056435)) (node (node (lf 118209782210711) (lf 138551552344142) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 136353670299732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 666610812726706190) (lf 6778560549) (lf 6778560549)) (lf 3473695)) (node (node (lf 8412490009117514285188) (lf 11275567132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629901) (lf 1135012667535769664) (lf 130306960629901) (lf 130306960629901)) (lf 139104127639757) (lf 3473761))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864341) (lf 116560447045686) (lf 64325255864341) (lf 64325255864341)) (node (lf 189122443157590) (lf 1130517865209397262) (lf 189122443157590) (lf 189122443157590)) (lf 69826975162423)) (node (node (lf 95667109314694) (lf 139649252352126) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056383) (lf 1116992773749653534) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 114359611818052) (lf 14967038111) (lf 14967038111)) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 12885426192) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 109962706141228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 7969930266636251168782) (lf 7986798663) (lf 7986798663)) (lf 3277107)) (node (node (lf 1044936279962452104) (lf 94568603549726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 138555109736572) (lf 1712209) (lf 1712209)) (lf 69826438324271) (lf 3244397))) (node (node (node (lf 145136138895364) (lf 14362632278) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002857885867424759972) (lf 1638478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 1130533258775068692) (lf 761931) (lf 761931)) (lf 9372063017957968363734)) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 864786797241565230) (lf 8389107757) (lf 8389107757)) (node (lf 1843409) (lf 1130522267685158992) (lf 1843409) (lf 1843409)) (lf 3187075)) (node (node (lf 14966579343) (lf 136350045290512) (lf 14966579343) (lf 14966579343)) (node (lf 128107668906183) (lf 136352865042478) (lf 128107668906183) (lf 128107668906183)) (node (lf 24160051300) (lf 9002947946860493013028) (lf 24160051300) (lf 24160051300)) (lf 3178821)) (node (node (lf 7315234853) (lf 12886278208) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 9372081013107238862932) (lf 14295916691) (lf 14295916691)) (lf 16040927441) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 15033761888) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 16844636187) (lf 1744981) (lf 1744981)) (lf 130857723298000)) (node (node (lf 92368171745412) (lf 15033983072) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 17047289982) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 137998775926806) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)) (node (node (lf 10182981046450943836164) (lf 1144013272338382900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058221) (lf 1144009974139043886) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 1130538760359821392) (lf 876611) (lf 876611)) (lf 3350935)) (node (node (lf 15101075613) (lf 105564391079952) (lf 15101075613) (lf 15101075613)) (node (lf 128107132035209) (lf 900819993112264756) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 936849882932084792) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))) (node (node (node (lf 1204363) (lf 107214061027344) (lf 1204363) (lf 1204363)) (node (lf 104465350082702) (lf 139649520484396) (lf 104465350082702) (lf 104465350082702)) (node (lf 1098999269854716052) (lf 1130517864806744072) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 13724936101522781798484)) (node (node (lf 42333143932939) (lf 1135014318951071772) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107989974220161174) (lf 138552693194836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 936838890701586468) (lf 6241820701) (lf 6241820701)) (lf 136905641107641)) (node (node (lf 47830836371475) (lf 954875284275494988) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341855) (lf 138551888248956) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 7969624018563054534664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 99517413531813) (lf 1135007169977434128) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710789) (lf 1135017069474971702) (lf 59928551710789) (lf 59928551710789)) (lf 9224444023324234301610) (lf 3211609))) (node (node (node (lf 9463472261) (lf 1376419) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 12080234548) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 972862741059141644) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618513108)) (node (node (lf 918828891447050372) (lf 112163273637964) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116998273120780456) (lf 9371864809538799108124) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8523620447) (lf 138005219033126) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675347548)) (node (node (lf 963870385950048390) (lf 1135030262339436640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 136354475606112) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 7674584203072756809742) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 10847144912193109418018) (lf 105563585773596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1062970472097464460) (lf 112163608445004) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15906676909) (lf 3195235))) (node (node (node (lf 4765048839) (lf 1638563) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 1130537656418992142) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672215)) (node (node (lf 5435957263) (lf 918828892922937388) (lf 5435957263) (lf 5435957263)) (node (lf 2056347) (lf 8265105202209998159902) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 138004682096708) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089185)) (node (node (lf 10537312397) (lf 14362001424) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504384708614) (lf 7084360467899201519662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 7674584207470803320854) (lf 15638257863) (lf 15638257863)) (lf 3277113)) (node (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 1513254010252525584) (lf 1117010369022967884) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 13503584176538450182190) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1062944631225090188) (lf 95669054717996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 138004279394331) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547)) (node (node (lf 109962438189190) (lf 2031811) (lf 109962438189190) (lf 109962438189190)) (node (lf 65424767508519) (lf 123158993305676) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1130517865746268182) (lf 2056415) (lf 2056415)) (lf 136905775554745)) (node (node (lf 117110136283283) (lf 1144014371850010678) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 1008905283852566580) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1130537661385048152) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 15033958558) (lf 139649252048912) (lf 15033958558) (lf 15033958558)) (node (lf 1044949476249747592) (lf 9298077846437966217268) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 9003056044246666379320) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 1597587) (lf 13086867472) (lf 1597587) (lf 1597587)) (node (lf 130854635823246) (lf 13423198254) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232775721031) (lf 1130534357481406472) (lf 52232775721031) (lf 52232775721031)) (lf 139104664576213)) (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (lf 136904835801273)) (node (node (lf 10256777044238822162438) (lf 1135019267223158860) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 1135019267558703180) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 7969930263337716285448) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 125906229469349) (lf 138551887888400) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162573) (lf 1117015865104793654) (lf 59928820162573) (lf 59928820162573)) (lf 68726792429613) (lf 3440987))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 16644472884) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 1130534357749841932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298262528114529304756)) (node (node (lf 43433863553039) (lf 117660831776854) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558540946620442) (lf 1135043456009207836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130522266074546232) (lf 6376054815) (lf 6376054815)) (lf 114852565098911132447113276)) (node (node (lf 253979) (lf 10469212176) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 139654621102206) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 828740401325604878) (lf 7449944167) (lf 7449944167)) (lf 3260711)) (node (node (lf 101716168319113) (lf 116558702215196) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 123158724870222) (lf 61028331806735) (lf 61028331806735)) (lf 139104127590605) (lf 3342691))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 116561118134336) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930377) (lf 137998641709076) (lf 136904298930377) (lf 136904298930377)) (lf 140204310421719)) (node (node (lf 5435957257) (lf 819750800632234030) (lf 5435957257) (lf 5435957257)) (node (lf 4362575917) (lf 783720904437121068) (lf 4362575917) (lf 4362575917)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (lf 2072769)) (node (node (lf 1302559) (lf 17046683664) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 7896026214343152943150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365787996358) (lf 7674674287159932289060) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3522875)) (node (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 123159329734856) (lf 1144031961552699470) (lf 123159329734856) (lf 123159329734856)) (lf 17114718383) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 116561319460899) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 13423181868) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1130481580922486792) (lf 119311307530389) (lf 119311307530389)) (lf 16309182643)) (node (node (lf 9597722763) (lf 17046683683) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 14227767374) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1130534358420930582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775456473)) (node (node (lf 117110136283269) (lf 13423370318) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592303) (lf 954868685393788992) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 352291) (lf 136350984929296) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1144050656874577972) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 7969930297422576746566) (lf 15638012073) (lf 15638012073)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 16644333584) (lf 1409359877) (lf 1409359877)) (node (lf 4362461201) (lf 117659421818926) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003847) (lf 1130484879725854732) (lf 65426781003847) (lf 65426781003847)) (lf 139104933028021)) (node (node (lf 112710479093899) (lf 94569275613228) (lf 112710479093899) (lf 112710479093899)) (node (lf 136902151184567) (lf 139653010145376) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 16844881958) (lf 14832803997) (lf 14832803997)) (lf 1040507)) (node (node (lf 118209782145171) (lf 117660831105102) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 139649252048974) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 828739301008523276) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 125906229436549) (lf 139654620758032) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344237589254090412032012) (lf 9371864829330008408128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980484331) (lf 3318163))) (node (node (node (lf 1543577607) (lf 13087653934) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412517) (lf 13423263798) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1130504671069667342) (lf 1777753) (lf 1777753)) (lf 69826975260727)) (node (node (lf 96217938911367) (lf 138549740404771) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (lf 69826975227967)) (node (node (lf 1302683) (lf 11677319184) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115702338) (lf 7084369473998944649260) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986864231) (lf 9076626824669780443150) (lf 7986864231) (lf 7986864231)) (lf 3178801)) (node (node (lf 101166412497032) (lf 138548935098396) (lf 101166412497032) (lf 101166412497032)) (node (lf 100948774286038799349235726) (lf 136353670561876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298226494919463764140) (lf 3260777))) (node (node (node (lf 1122313) (lf 1597518) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867454570696) (lf 1130517865612050452) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204310323383)) (node (node (lf 3422724115) (lf 954870335063883822) (lf 3422724115) (lf 3422724115)) (node (lf 4094074909) (lf 94569274916908) (lf 4094074909) (lf 4094074909)) (node (lf 15101272273) (lf 1130537660177088582) (lf 15101272273) (lf 15101272273)) (lf 1843393)) (node (node (lf 10671546511) (lf 1144000075715018768) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140266084) (lf 8560226089090658467876) (lf 197919140266084) (lf 197919140266084)) (lf 3506497)) (node (node (lf 7315234859) (lf 11544100908) (lf 7315234859) (lf 7315234859)) (node (lf 102158438002440724053245970) (lf 1117015867118059604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16040960233) (lf 3309943)))) (node (node (node (node (lf 1138823) (lf 107212987154448) (lf 1138823) (lf 1138823)) (node (lf 4228243471) (lf 117659287601196) (lf 4228243471) (lf 4228243471)) (node (lf 990910679573217428) (lf 137997836402696) (lf 990910679573217428) (lf 990910679573217428)) (lf 68727329415221)) (node (node (lf 13624270987) (lf 878296495806578716) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287311026) (lf 16912449614) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8389402717) (lf 1130504672546062372) (lf 8389402717) (lf 8389402717)) (lf 16712114393)) (node (node (lf 954862087049461892) (lf 138551888470140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 116561655693396) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130537662861443182) (lf 1990891) (lf 1990891)) (lf 3244303)) (node (node (lf 1466531) (lf 109962840096784) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 918844287360794678) (lf 15772246155) (lf 15772246155)) (lf 7449976939) (lf 3293523))) (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (node (lf 167130062766096) (lf 139649654702126) (lf 167130062766096) (lf 167130062766096)) (node (lf 103367511432038939215151126) (lf 1130504670935449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664461525)) (node (node (lf 112711552835717) (lf 13423149091) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614280873) (lf 8264916049926136627228) (lf 136901614280873) (lf 136901614280873)) (node (lf 9298167940976408625308) (lf 138004279394342) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2056427)) (node (node (lf 118209782145159) (lf 139651063988302) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581247) (lf 1135023665605214292) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 6789068429939049660430) (lf 15906709733) (lf 15906709733)) (lf 3490079)) (node (node (lf 8412526037914533249156) (lf 94568469331996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472298815690) (lf 1144019866924728384) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104127639725) (lf 3490145))) (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 117659958689846) (lf 64324987297813) (lf 64324987297813)) (node (lf 189122443157588) (lf 1130522263255973902) (lf 189122443157588) (lf 189122443157588)) (lf 69826975031351)) (node (node (lf 95668115988618) (lf 139651064332414) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466539) (lf 1116998271307874334) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 138002668585028) (lf 17114587295) (lf 17114587295)) (lf 17114783983)) (node (node (lf 10478020865789331144716) (lf 1638416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 1135017068803883052) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8560262105793049591822) (lf 7986798631) (lf 7986798631)) (lf 3391797)) (node (node (lf 127555698237576) (lf 95668115193886) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750412365) (lf 1144052857240010876) (lf 53331750412365) (lf 53331750412365)) (lf 69826438291535) (lf 3309933))) (node (node (node (lf 145136608681990) (lf 14362894422) (lf 145136608681990) (lf 145136608681990)) (node (lf 9002857885867424759956) (lf 14228717652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1130534358286712852) (lf 761883) (lf 761883)) (lf 9372063017957968363702)) (node (node (lf 12013723795) (lf 1144009973803499566) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 109962841096238) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 1144001175226662928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502125705) (lf 9298113871936450363438) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016103) (lf 9076734923155465437220) (lf 16712016103) (lf 16712016103)) (lf 3195205)) (node (node (lf 7315234829) (lf 1638568) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 1135043460572610656) (lf 16309215443) (lf 16309215443)) (lf 1958097) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 2031784) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 138001057775643) (lf 46734814781461) (lf 46734814781461)) (lf 7986913395)) (node (node (lf 109960357789828) (lf 2031651) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796951) (lf 13690847308) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056413) (lf 1130504671606538262) (lf 2056413) (lf 2056413)) (lf 16712130805)) (node (node (lf 10182981059645083369476) (lf 918834390481076278) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058205) (lf 109963243749428) (lf 12685058205) (lf 12685058205)) (node (lf 942147) (lf 1130531064315183192) (lf 942147) (lf 942147)) (lf 3416479)) (node (node (lf 12886196380) (lf 13423149072) (lf 12886196380) (lf 12886196380)) (node (lf 128107668906121) (lf 7896026217641687826484) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016101) (lf 1098979471933341752) (lf 16712016101) (lf 16712016101)) (lf 3211591))) (node (node (node (lf 1335435) (lf 100066497314832) (lf 1335435) (lf 1335435)) (node (lf 130854635823274) (lf 98967723868206) (lf 130854635823274) (lf 130854635823274)) (node (lf 1761367) (lf 1130522262853320712) (lf 1761367) (lf 1761367)) (lf 13724904574675183108148)) (node (node (lf 24740957921293) (lf 878297595452440606) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1130522264732368932) (lf 8389369933) (lf 8389369933)) (lf 16712016089)) (node (node (lf 47830836371463) (lf 1008918477656555596) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953575607) (lf 139651399876734) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 95119098552453) (lf 109964048203792) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710733) (lf 1008906378532208694) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 3277145))) (node (node (node (lf 10000343173) (lf 1376323) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1130522263121756172) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040563618513076)) (node (node (lf 1171471) (lf 11274928163) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 1134992876326469660) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 138001057873976) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675347516)) (node (node (lf 963870386419851398) (lf 1144037463741677664) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 614467) (lf 1135030262674980960) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 936826793187655694) (lf 16443547813) (lf 16443547813)) (lf 3162407)) (node (node (lf 10847144907794593103878) (lf 13423050780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472298815628) (lf 954875284611039308) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16980484301) (lf 3228003))) (node (node (node (lf 9597689991) (lf 1638595) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 13423345728) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622493385) (lf 1130538755930636302) (lf 123709622493385) (lf 123709622493385)) (lf 136905775440087)) (node (node (lf 1140957193) (lf 136352529481772) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150015983770) (lf 9371909846634584522782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 138005084799044) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089153)) (node (node (lf 12684861581) (lf 15033171984) (lf 12684861581) (lf 12684861581)) (node (lf 127008023060679) (lf 9297969756748374245422) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 9076536757075279380502) (lf 16577847527) (lf 16577847527)) (lf 3309881)) (node (node (lf 11611234443) (lf 10603839518) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 1135023662652096590) (lf 123709085556937) (lf 123709085556937)) (lf 13503516619794991923246) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 1062952877763674252) (lf 98967589650476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 138005084799003) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515)) (node (node (lf 109962438189188) (lf 16912769148) (lf 109962438189188) (lf 109962438189188)) (node (lf 65424767508503) (lf 16644669516) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 1130522263792844822) (lf 1728715) (lf 1728715)) (lf 16712130793)) (node (node (lf 99516339626117) (lf 112163609141324) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 109963377967158) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1130538760896692312) (lf 1925349) (lf 1925349)) (lf 3383707)) (node (node (lf 15033958556) (lf 819749693805658128) (lf 15033958556) (lf 15033958556)) (node (lf 1044953874296258696) (lf 136351522078772) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835899561) (lf 936857579513495620) (lf 136904835899561) (lf 136904835899561)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 116561319460880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 112161863598126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 1130537656016338952) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576181)) (node (node (lf 80999653353768227677749252) (lf 136352529367070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107974313) (lf 139652339056726) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (lf 9187586568371679461560)) (node (node (lf 84023517546408279781031942) (lf 1135019269370642508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292319) (lf 1144026466813460556) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 7674485122781442850828) (lf 7047258149) (lf 7047258149)) (lf 3440925)) (node (node (lf 125905424130181) (lf 1135019264605519888) (lf 125905424130181) (lf 125905424130181)) (node (lf 59929625468997) (lf 9371954895824997842998) (lf 59929625468997) (lf 59929625468997)) (lf 68726792233005) (lf 3473755))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 138550545711156) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 1130537656284774412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9298276040562678857908)) (node (node (lf 43433863667727) (lf 123156577386531) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 1144050655263965212) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1130531062167699512) (lf 8523604047) (lf 8523604047)) (lf 16980549869)) (node (node (lf 221203) (lf 10603446288) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 1144052855092527228) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 7969822180245194080270) (lf 7986815079) (lf 7986815079)) (lf 3309863)) (node (node (lf 128105521160357) (lf 117658213859356) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 16644636750) (lf 61028197556239) (lf 61028197556239)) (lf 139104127590573) (lf 3178857))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 117660629778496) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638600) (lf 1130504671472320532) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204310421687)) (node (node (lf 10035389073414974177288) (lf 109962841055278) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362575901) (lf 864785697729937452) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1130531063107223622) (lf 1843423) (lf 1843423)) (lf 16980385985)) (node (node (lf 10551960965571011592206) (lf 783712100156669968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 963880284776317062) (lf 7527136368864564609070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 936838887815807012) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 8633859947400709554314) (lf 16644292638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 136354475016270) (lf 1728595) (lf 1728595)) (lf 140203773485231) (lf 3162487)))) (node (node (node (node (lf 1204357) (lf 1335312) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 112161729380396) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 1130484879457419272) (lf 121510599237781) (lf 121510599237781)) (lf 9224480056519836713138)) (node (node (lf 11476770955) (lf 17046986878) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 14362001486) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1130537656955863062) (lf 1810525) (lf 1810525)) (lf 136905775456441)) (node (node (lf 810733704834072708) (lf 116561655652436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592287) (lf 136352328122432) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 417827) (lf 1135001672419213328) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 9372080995515052818484) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 8560262142076933308496) (lf 136904835670185) (lf 136904835670185)) (lf 3408207))) (node (node (node (lf 2483101701) (lf 16644595728) (lf 2483101701) (lf 2483101701)) (node (lf 4362444817) (lf 123156980039726) (lf 4362444817) (lf 4362444817)) (node (lf 65426781003799) (lf 1130485979237498892) (lf 65426781003799) (lf 65426781003799)) (lf 136905641205973)) (node (node (lf 112711552835723) (lf 107213927809068) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297257) (lf 16913465468) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353229) (lf 138001997414438) (lf 16980353229) (lf 16980353229)) (lf 2072827)) (node (node (lf 100615985488007) (lf 123158389325902) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 963886879764824148) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 7969930265536739541004) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 1144052852273938448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 954868679756595264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726093) (lf 3375457))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 137998239301646) (lf 53332287348821) (lf 53332287348821)) (lf 65428660084791)) (node (node (lf 783713206178758790) (lf 138551552704636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 900815593589293086) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375)) (lf 14093884496544902529118)) (node (node (lf 1269907) (lf 12080021520) (lf 1269907) (lf 1269907)) (node (lf 11953868503918561476612) (lf 900819992575393836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927751) (lf 972855590743736334) (lf 7449927751) (lf 7449927751)) (lf 3244337)) (node (node (lf 127555698237604) (lf 139648446742556) (lf 127555698237604) (lf 127555698237604)) (node (lf 100949364644900102929465358) (lf 1135023667752697940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1957999) (lf 3309929))) (node (node (node (lf 1188959098322862084) (lf 14228414548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454554312) (lf 1130522263658627092) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204310192311)) (node (node (lf 5570207763) (lf 1008901984982138926) (lf 5570207763) (lf 5570207763)) (node (lf 8389107765) (lf 954857690277511212) (lf 8389107765) (lf 8389107765)) (node (lf 15101272273) (lf 1130538759688732742) (lf 15101272273) (lf 15101272273)) (lf 1144052860462039232)) (node (node (lf 12819095703) (lf 918821190502694928) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013063) (lf 109962840358958) (lf 119311039013063) (lf 119311039013063)) (node (lf 197919140266084) (lf 8707800041680603316260) (lf 197919140266084) (lf 197919140266084)) (lf 3522881)) (node (node (lf 4094009381) (lf 11678318638) (lf 4094009381) (lf 4094009381)) (node (lf 14430150867) (lf 1135043459767304276) (lf 14430150867) (lf 14430150867)) (lf 1958125) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 11275624464) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 123156845821996) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834406036) (lf 1130504670667014152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 64329148440629)) (node (node (lf 13624500363) (lf 109964250284060) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 17046683726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 137999715696676) (lf 6510321693) (lf 6510321693)) (lf 16712114361)) (node (node (lf 7822230220957683957892) (lf 139651399835774) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341879) (lf 117661167321174) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 1351717) (lf 95662746484752) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 109963377229878) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040943819) (lf 3342675))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 167130062749712) (lf 100067638165556) (lf 167130062749712) (lf 167130062749712)) (node (lf 135804250415303) (lf 137998105083916) (lf 135804250415303) (lf 135804250415303)) (lf 139104664461493)) (node (node (lf 112711552966797) (lf 13423370408) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184553) (lf 900819991501651996) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826911) (lf 138004547862566) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 819742003734659206) (lf 1008922877850550356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 1144030864859971668) (lf 1581241) (lf 1581241)) (node (lf 16443580645) (lf 7969660050658608447502) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 95667980976156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769868) (lf 9371900858127027437632) (lf 990906280989769868) (lf 990906280989769868)) (lf 130307900154029) (lf 3514795))) (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764553) (lf 1130531059349127182) (lf 119311441764553) (lf 119311441764553)) (lf 13798700558169410289718)) (node (node (lf 95668115988614) (lf 783720904101576748) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056371) (lf 109961766617118) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 138003205521476) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606868) (lf 13690830864) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 47834057990151) (lf 1135001672419491884) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 8707836058382994440206) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 1044936279962452104) (lf 98966650126366) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523155985) (lf 963882476215320652) (lf 44535523155985) (lf 44535523155985)) (lf 69826438291503) (lf 3162479))) (node (node (node (lf 145136608681988) (lf 15033172003) (lf 145136608681988) (lf 145136608681988)) (node (lf 9002839869819446395028) (lf 15034024032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 1130537656821645332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957968232630)) (node (node (lf 7748434236364146507923) (lf 1144021519413788718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 918829992770109486) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1130533262801600592) (lf 942181) (lf 942181)) (lf 3260675)) (node (node (lf 12953313437) (lf 94569274638352) (lf 12953313437) (lf 12953313437)) (node (lf 128106595147913) (lf 1117010367009701934) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 936849882931986470) (lf 15638257865) (lf 15638257865)) (lf 3227973)) (node (node (lf 90673421238057828838834188) (lf 13691584588) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1144050659827368032) (lf 14430134419) (lf 14430134419)) (lf 1941737) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 846771849111306380) (lf 16912810108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 16844881947) (lf 64327135158293) (lf 64327135158293)) (lf 7852679251)) (node (node (lf 900812293645844612) (lf 2031779) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424767508531) (lf 116561923440716) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827027) (lf 137998776172566) (lf 1827027) (lf 1827027)) (lf 136905775554793)) (node (node (lf 99516339626131) (lf 1008906383028650038) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 918833291304992820) (lf 16980091061) (lf 16980091061)) (node (lf 548899) (lf 1130533263338471512) (lf 548899) (lf 548899)) (lf 3482023)) (node (node (lf 15033680028) (lf 11274928144) (lf 15033680028) (lf 15033680028)) (node (lf 1044953874766045382) (lf 7527136372163099492404) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638241481) (lf 7969930289725995352120) (lf 15638241481) (lf 15638241481)) (lf 3260743))) (node (node (node (lf 1597579) (lf 13423370256) (lf 1597579) (lf 1597579)) (node (lf 130853629149326) (lf 100067235512366) (lf 130853629149326) (lf 130853629149326)) (node (lf 48934106587207) (lf 1130531058946473992) (lf 48934106587207) (lf 48934106587207)) (lf 136905641320661)) (node (node (lf 42333143965709) (lf 109962102816798) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 1130531060825522212) (lf 6241755165) (lf 6241755165)) (lf 16712016057)) (node (node (lf 47832447049751) (lf 1008918479804039244) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575599) (lf 954875282463555660) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 7969633025762309292040) (lf 7315726437) (lf 7315726437)) (lf 3277079)) (node (node (lf 125905692598437) (lf 918839882200645648) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162629) (lf 136351656296502) (lf 59928820162629) (lf 59928820162629)) (lf 68726792478797) (lf 3359067))) (node (node (node (lf 11074084997) (lf 1597608) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 1130531059214909452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298276040563618382004)) (node (node (lf 25840603766799) (lf 13087604814) (lf 25840603766799) (lf 25840603766799)) (node (lf 516147) (lf 9298113862040845713436) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 1130512370469748792) (lf 6376054863) (lf 6376054863)) (lf 14020088513050675216444)) (node (node (lf 7896026205551422750854) (lf 138555109695612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 1144037461929738336) (lf 680003) (lf 680003)) (node (lf 1099008067021611172) (lf 972855590743490574) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211559)) (node (node (lf 10847144912192639614982) (lf 112160655638556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028331806791) (lf 136353133690956) (lf 61028331806791) (lf 61028331806791)) (lf 16980484269) (lf 3260771))) (node (node (node (lf 10134560903) (lf 13690830883) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 136904298930389) (lf 1130485979774369812) (lf 136904298930389) (lf 136904298930389)) (lf 136905775440055)) (node (node (lf 44531361882121) (lf 810743593928343587) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 9371954882630858309662) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 138005219033156) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2072825)) (node (node (lf 14832345229) (lf 2031632) (lf 14832345229) (lf 14832345229)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 7969930271034297679894) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 14027432137) (lf 1144030862041055310) (lf 14027432137) (lf 14027432137)) (lf 16040943791) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 138005219033115) (lf 51132995510293) (lf 51132995510293)) (lf 16577880275)) (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 138552156323916) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (lf 16712130777)) (node (node (lf 117108525670533) (lf 112163609403468) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 963870387090407478) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 303139) (lf 918828887084204048) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 1135006070466002996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 972891874627551300) (lf 16712016073) (lf 16712016073)) (lf 3457357))) (node (node (node (lf 1089541) (lf 123156241842192) (lf 1089541) (lf 1089541)) (node (lf 4362461229) (lf 11677581358) (lf 4362461229) (lf 4362461229)) (node (lf 48934106488855) (lf 1130538755527983112) (lf 48934106488855) (lf 48934106488855)) (lf 134706483601589)) (node (node (lf 81000834017446539126980612) (lf 1144021518340046878) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136901614297269) (lf 16644833376) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 1130538757407031332) (lf 14832804045) (lf 14832804045)) (lf 2056315)) (node (node (lf 100615985488019) (lf 1144026466477916236) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 123156577386574) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 7969633027961332547596) (lf 7852630117) (lf 7852630117)) (lf 3473693)) (node (node (lf 99517413499013) (lf 138546787237904) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 109964048318528) (lf 59928551661581) (lf 59928551661581)) (lf 13429788191944845590572) (lf 3490139))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 1130485979371716622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023543)) (node (node (lf 81605370723237347941498886) (lf 16644374563) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548467) (lf 109962438361118) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130533261190987832) (lf 6375989279) (lf 6375989279)) (lf 9335178535360133824700)) (node (node (lf 221195) (lf 1376272) (lf 221195) (lf 221195)) (node (lf 55531042086981) (lf 900815594528817196) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 8560117990604973473806) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 128104447385737) (lf 123155772080156) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 138551887888462) (lf 61028197523471) (lf 61028197523471)) (lf 130307497500845) (lf 3211625))) (node (node (node (lf 13355901063) (lf 639011) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 123158187999296) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570708) (lf 137998641954836) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 135805995245751)) (node (node (lf 1204243) (lf 918829992434565166) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 109962706878508) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 1130533262130511942) (lf 15101305049) (lf 15101305049)) (lf 2040033)) (node (node (lf 10551960982613777399830) (lf 85767141687312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266084) (lf 7674737337554715590692) (lf 197919140266084) (lf 197919140266084)) (lf 3375425)) (node (node (lf 1417261) (lf 138549069316126) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1144037459110920270) (lf 5839167571) (lf 5839167571)) (lf 140203773452463) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 548880) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 11543363628) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 1130485978969063432) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 13624254603) (lf 17046683715) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418967) (lf 15033172046) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 1130538756467507222) (lf 6510321749) (lf 6510321749)) (lf 136905775325369)) (node (node (lf 954848892909928580) (lf 117661167280214) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523358271) (lf 112163609182284) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1130534364192292972) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 1351843) (lf 819750793317302288) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 8781623070961850581072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 138549404860432) (lf 4630585349) (lf 4630585349)) (node (lf 167130062766124) (lf 16644423726) (lf 167130062766124) (lf 167130062766124)) (node (lf 65427317907527) (lf 1130493675819008012) (lf 65427317907527) (lf 65427317907527)) (lf 136905641205941)) (node (node (lf 95118293049477) (lf 95668787241006) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288703145) (lf 17047683198) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832738461) (lf 138002668584998) (lf 14832738461) (lf 14832738461)) (lf 2089211)) (node (node (lf 118208171532423) (lf 16644595790) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 1008922876038611028) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 8707800028486463782924) (lf 7852564517) (lf 7852564517)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 86871887822876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871693) (lf 136352327385152) (lf 130305886871693) (lf 130305886871693)) (lf 15906726061) (lf 3408225))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 12214452278) (lf 64325255864357) (lf 64325255864357)) (node (lf 189121973370964) (lf 1130512367651176462) (lf 189121973370964) (lf 189121973370964)) (lf 69826975162455)) (node (node (lf 86871016292486) (lf 139649252048931) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 138001997414468) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902398014)) (node (node (lf 1269899) (lf 12214255632) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 918844286689706028) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1044913185855406094) (lf 7449927719) (lf 7449927719)) (lf 3195187)) (node (node (lf 127554691563656) (lf 11275583518) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644899552838074382) (lf 1144030867007455316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826438324303) (lf 3342697))) (node (node (node (lf 1188959098322862084) (lf 14228676692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6936804533563976614036) (lf 13691846732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 1130531059751780372) (lf 778333) (lf 778333)) (lf 135805189939383)) (node (node (lf 10134659219) (lf 136351120121902) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 136350985945132) (lf 4094009373) (lf 4094009373)) (node (lf 1843417) (lf 972891879123910736) (lf 1843417) (lf 1843417)) (lf 3162371)) (node (node (lf 12819095695) (lf 86866653331472) (lf 12819095695) (lf 12819095695)) (node (lf 114912455614601) (lf 954873083842953262) (lf 114912455614601) (lf 114912455614601)) (node (lf 24160051302) (lf 8781587017975575740452) (lf 24160051302) (lf 24160051302)) (lf 3547567)) (node (node (lf 3020201997) (lf 12215189558) (lf 3020201997) (lf 3020201997)) (node (lf 16309199059) (lf 1144050659022061652) (lf 16309199059) (lf 16309199059)) (lf 1958121) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 13087604752) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 16644407340) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070630109332) (lf 137997836648456) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727329300533)) (node (node (lf 7453250302387237781643) (lf 107212853329948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986675685277846) (lf 123159530176596) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (lf 136905641238745)) (node (node (lf 954862087519248516) (lf 139651400097918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228243487) (lf 123158725460064) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 5239505895649074839560) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 10773348923200854310916) (lf 1135002771930857488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 954873084379824182) (lf 1679437) (lf 1679437)) (lf 16040943787) (lf 3424599))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1130512367516958732) (lf 119311441649815) (lf 119311441649815)) (lf 139104664330421)) (node (node (lf 774704907278172292) (lf 112161460944931) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1116998273120780468) (lf 9298023790048298139676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338135) (lf 138004682096678) (lf 6510338135) (lf 6510338135)) (lf 68727329366109)) (node (node (lf 963857191810515078) (lf 1135023667417153620) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 136353804517462) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 8559955861018387841038) (lf 15638241445) (lf 15638241445)) (lf 3195173)) (node (node (lf 30239724199943) (lf 98966515908636) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062963875027697804) (lf 1144050657679884352) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980484325) (lf 3539297))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 16644489270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043093) (lf 1071941932995690510) (lf 136903762043093) (lf 136903762043093)) (lf 136905775538391)) (node (node (lf 1140973581) (lf 109962706837548) (lf 1140973581) (lf 1140973581)) (node (lf 1400987) (lf 918821190637289502) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 138004279394372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089213)) (node (node (lf 10478164998020038606860) (lf 638992) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 56630151012359) (lf 9298167914032467279916) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040927463) (lf 9076842997451894620174) (lf 16040927463) (lf 16040927463)) (lf 3178809)) (node (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 136353132691532) (lf 53331750412305) (lf 53331750412305)) (lf 69826438094895) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857884217955877012) (lf 2031816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (lf 9150697582724241866934)) (node (node (lf 1220629) (lf 918833290969448500) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 963865989043896366) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 1130534362313244752) (lf 827459) (lf 827459)) (lf 3285391)) (node (node (lf 15100797085) (lf 95668786282512) (lf 15100797085) (lf 15100797085)) (node (lf 128107668971721) (lf 1135043457217167406) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257833) (lf 1098979471933243430) (lf 15638257833) (lf 15638257833)) (lf 3293509)) (node (node (lf 95119232770189) (lf 14228455508) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309182611) (lf 137997836312584) (lf 16309182611) (lf 16309182611)) (lf 1941713) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p26447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c6b88d6d068200dc1ac83570d02100c20583af1af635846988431009204ac077816302391a0601b83591da6100c6bc853d0d013be62b1834906f20dba776ceed1df235ca77ecefd08dd3bfe0c8855d038d35de36d8d769dfb100c1ac8d6c9df31a9477c45e38b36178a77dc0371ad93be653f8ef78b26281277ac21703893bce2fb8d769de30d0c0c8855d038e0d8c14184250cfd3bbe3c48edf03893bb66b78d690aba06446b88057068601ec38a87130eda1ecc3c5874d1dd20d8c0e381c51af610941418213043235dc36d8eda9dd7058c0248e4e9dd30d0c2ac842d06c53a8e0c88ea28ae315c43a74ee78f061fdc772c70f00f107660ec89fa9dc735e42088d609dc309bc08d4edf8f661d3276ec5270ae93b6e2b286830a3617c276cc5751cee39643e64ed7852a35ea76ac21903893b4e1a0853508120d62768cd431d9f05cc0a0444f8cf617b4291444d889a121c2274ecd87ea112a765c40b06b13b260248ec782c63a1a762c2931ccd15c63b687d70ae13b0e2ba8ec18a5635b2755c035006234c2094c34306c604a475587869d7f156421c83629d7b3a9402b87d500f23aee3d987129d73019c04442a18ad201a41b8429f853e0b541504eb780863a3a75ac53d0d42165a733c1911d5d1d260c8828b038e399c2bb471b8e921fbc38d4eb383220714758ce7100f13abe2a8805f038d3ab6304868b0cfd0dae1a4836a9d571f8c3934ea983a23a9e1c2808a900301b41b742818352044c13ec281059e09f20a2c14b0d66130c19186d71b4205ba0a0c145003a0502326c0f70229191e326850f0c8d1d4640087e50ea13a962a785749d471d143c181c5019639e2750c093017d3a7e30486449d3b02a469b4e9b86560a6274cc0f7027d3a5e3b687d69d2b03dc08d4e93822209ea748c09301a93a3e04980c29d1b1adc35a86f48d031824324467d8cfa145c3404e8b864e37ba744c0d903ca024c107476b85961ddc3b54e8781260302742c3f70c291fa63fc87e89d07024c06b4e81833207940164e7f80ae399273ec28b038d39ee00f85229cf3157473bc34306c139d61a1806306c539ce12182e49ce30374387473f80ee1cfc737c7f90e2139b63e887558fde1d52735c5731cd30714733c0dd0f991d4e3fb87529ccb0d0c1b080771cc71e0c3fb870e9c6b007471a4e6183c6088a72fccd304aa31f23fec5230d72183c24947058ffa1c143db84e29cbb126c3614e5b86820d5a72cc7f70f051c0e38187809caf0a2c586419f831e067a362c6b10d89395603380848c171ae43054e53868214ac1ab460b8c16124a728c52b0ae91d7e15487450fee1d7a727c0f7022d39361ca84990765392e25783bc9c93052c18f80cd02e118ee31d862b0a45391e17c85ad0d9139163dd87bd0ee5390e35a84b10c621b3a08fc14909c610340ae41198232005408f408d832e011c2a2826d039606ea045c08d0022022a720c59d07390dce03783729c7f139436c8dd3900e1ed2005c00b0002374a1b9c349088a15a41b94e3d86661b7271dc54b0aed3846296819e8dff0d2470846f9887a0dc227ec75f0ec61be437f87ed0fa6197427e85749c7305cc71bc13f1c6b008c06b4e07801600047034e3384960b92718c6390d5938be121829a9c5705cc71580d49c5b38643b04e2b804604fa714c7f70f99389e37f87a508ad389627b818a9bbb05446ee4e2381ee050a36ec6b70db938863f187629c2b0d2470a4dd187ea124a004c0090002374270fc7f90e411f763fb87dc98bf318462f84929c3b1ecc3bf4e1b82e604f401180d49ba304146e884569c331fe439f4e1782e6036a70ac43f06ea0db2709c5631bf9384621f837506e1383e2058a7a9c1b03e41724e0b81ee38260268275023520360b9880c8e871c0c3a1409f82ae027a703c52b1c0b15d46e683589ba7115c6e983589c071f8c3d24e018136035a6eec49305a605a239acddd0e6937fe1a4836c9bfb0d241b74dfb84ca1514306864a9bf3008c0a34df39be61cd26fbc5d504511ce638387388e1b1c3439a46c38d621b0a406c0d7004604f23cbc80d0f2d37d60ac818c9be720243da4df1821e04240164def83c608a26f6c4af083537ae1a483729bd312b41f283bc9bcf078c2e3820c8e331fbc38c479390121e4a391c7e30e451f663f787d89bcb18243214dd19ba21c826f1c7f90ef5378639587b68e0f1c1c3cb470d8e1a1ed42724ddf9b4a1eda6eec8090ff5376e4f88a7502fa27523a0c77f0f661d026ecc4b50785375e17f8dba9bab115c6e9c77b1ba31fe43d14dcf8aea37363bd87f90f9d372e0f182249b93078c2e781a70411371e285867a9b8b1c244014dc3814216946dd4dc18aca19ea6dfc2a305b608b26dec19903360b926ddc1e3041936e635a830b0ba21b3a3bac6b10ee936de6d483389b6b1dc4395c7ff0e552d6e17782eb16b51d6e3b887ff0eb536ce1a5834d092536c607f8617083936be1218dad83c60c0c1724dab829212a40ae4da99b4a1dc23bac4a90d8d03763fb874481b7036c00d80dc8e171c2c3ba47c18df21f04284480d8fca20326d3c3f5083936963ff87fc9b47202439a4da1901e1cee3de873a900f20244034d9f860608226cec5090f9a1fdc3e04731900e20243b747098e121cc26cdc4c109c913a60a4849d05da0572273c397077511de274847709cd) (q (ReplayFast.packedGroup 6 0x152c2b94e9781ca01da71fcdcd1d4935ce2a6857293af3a5c38a47f38e9e14243b687ca8827104c24947e1869201bc22283708f87179428487df0ff21f0a3b3c4af08391d7e2618e3e8ea70a2c3af807c8e431fbc3f0471383f614c41d78f108d571d4c11c46a1842608e211dc19104751a560318eac86df0d546b040ef90121d9c16540039ae603bc001806d1a8601a46948d69009e038403d87130f661d34779812884d31634291400381de013c6b98d6f06de000c0338d631ad209a42ae86ab0d2a1a846b88d7b1af210bc774860508e30a4c3f942699ad201946a18217009e019c6b1855d032207441a1801100363aa46b8842f06c61e143c487f90f661dec390874d03920a0c16082511ada09a46b0826f1af23b4c2048535007a0d4c698839f1e1d09a6078840b007e0412001cd7301de0dbc3538d7301de000c0358d431ad234a40278eb31add04a60c88ef48007358c6b78d690aba34a41b7804f002200742388d71085e000c1c489fa80070d0c1b187830fee1c3c03c800300663aac0948d6102d6058c134811488e3358c6b78d69009e11c47858d7a88e3013c6b78d291ad23bec2ae834308e23b9c1b14471809e35bc1b78d291ad2358c23889d69dbf182433c49d7884a158477d834300f21c4438a87131ada1fe43b687b30ef61e2c3a68ef11dfe182414181271af20b0c4eb853503023bf2238cefb0aba0d0c78580791af61c4438a87130ac21fe43b687b30ef61e2c3a683631de235b421286091af214d41ac8593080611c21b7cd6f06de35a42ae8d6b00ce358c1a1804f1dbe35c42178f089dbf019403383851ad235ac6b182891a86294c10b8f1d14550dbe6b78d29009e0dbc0358d691a863ace77d855d042e3aca1b7cefb1ad6013c6b1836f1ad101d60708074961315541e78e76884709642088b0886df01e4738812b85123bfa077cd7301de34a41b7812a86ab0114042412b825603bc6948d731ade0d540e88083084603bc6948d7302560d546b68ea91e450d566b78d6b06aa358c76f80830847108c6b44edf9ad60d546b18d69084638de2c98084884715740318191002600540218d3101be350c0b980d5027a38dc10982831dbe1e221aac061068635a42ae82891e163bfc6bd87470e9e1fe43b6877b0e421e2c1b18425085e35c41c2869308e20214201802f008a010c6b68d611a620d5407880a7020504ae0778d291ae604ac1b7c3490ac60df41b7412b9ae6259c353812a883f107c2408422825735bc6b48d6b0d4a35c409587a380c61e8a784c2891e113c9e17f82069e4b19a42264ed7884a10b476b81429e4735c46b980ef1a5207446b783431ac601842178d69032215741b187850ff21dec37d8721010600bc02280431ac234c4078840b001e040c05183549e433a441b14ead9dfe01f41418ead1af53b7e76f81c89e3f123424484469e133c241b14f1d9d360cac78dc2db04453c6602280829e2f010c041423b838a08ec3a9c7530e8935d6168822286f3010c04240ef9ae603bc6ba83789e2b05cc6fccdf901a93c4e14481c68fe71e243f9865c84d30adc0c2426184d2098417247a39dd23a4403ec19100f9116e3bd840b0ff21e8c22d4f118b3616c2787c16301813c36212867c86f30de4029805101ca358c6a187031a613be60b1818486f33bec1bc46f982e6035a1bcc07906f235bc3888ef90ff21dec6b886f91ad938de1a18363084a38da785c34305263afc784ceff1d233b7c3c4437986f235ec02b80e101ca350c6988e910f061fdc3878efb1d63015c03c4e9186863afc6b1870382e63a0a1bccefb1d2235bc1bc8d711ad2015403c8d6d0e2a1c0c37c4ead8882050a748cd691df6157402a819101c203947568d431a6235ac7588eff038a0a241098d6302e63a42771c09301b13ab60728d3101c2350c049855d00aa06442b08efb1ada3c2475681c51d8f084c06c4ead81ca34c41a187470e9e1fe43b6877b0f160d5c1ac8363073e10947638ead1dc53c2602a82831d623bfa37cc03706820394698835706b20e7c2058ec71ac10de61a4856106f21be2783cefb00f13b1e02480e11d8e350a782c16300920302077cd731aea03ba780c0571dd135d62fe8d750a6235b2776c7f90f8614223f9c7b30fe51fb63fb87ec9cfb064402a807d8ab639f203dc07b000201f2484c341006e0d623b2c4250e4b0a0c0a140ef9ae617f407746818c121b3432140ef9ae635d47768ef91ae235a402a80ef1ad601ec35387110ff21dec3928d6d068200dc1ac83571da6102c3408403075e35e46b08d7b1a6209bc14980491d2a358a340c3410d011c9602a81910e221c4c3fc87b30ef61d340e385010ab635ec6b68681806e0d64769840b0d0235e41378d6081df015477c8d7100f61c4438987f90f661dec3a680ef0e4a0a2c7808d7a8e4b06440e3855b02571a346bd40ef9e0e3be46b8805500f61c443fc877b0e261ecc3a6876501de358c392828b1af61114095472580aa06440e389090552156c1288f051af503be77c805500f61c443fc877b0e261ecc38787f70e4a1d9414482a904a203ba783cef91ae2015403d87110ff21dec38987b30e9a1d940c88283038e0aa4280855b04a235ec7808f058d0235b2779c5571de53c0e0f582e48257158c33f8609025539be737877a9e031a1c095cd791ada047601b8ed281df) (ReplayFast.packedGroup 6 0x52c0b846cb8d621b2a0d0c18f0341057e0a4815e82c305240b0415b8292056a1a9c34106a505be0a5816e82db052c0b641c9832207220e0c19103810d8e1a18362838b06440e241c38322070a36bc6b30dad1b5635986d48d8f1ac436346c98d621b2236cc6b30db11a0634286808e671ddc399471f8eee1c7a3b4c7bd0ed11e463de87ba8edb1ef43c847018eda1c0238ac76d0e291d5e3d987568f131ecc3c4478f8fca1e3a38ec7e50e391d763fa875c8eb31ffc3ac42cb8ffe0b2a3c6c7ff0f191e6e404879a8dfb1f8c37e47af8fc61fc23ccc7ef0f3109063fc82408e2f1fe438b46f78fee1bda284c7cb0a111eb63e485088f531f1c28447a78f8a142223ec7b108f91e763d6847c8f371e9c23e47698f5e11f23acc7a908f90fce3ce83f28eaf1e6c1f942cb8ed20b2a120c75704811bf63ac8240801f1bf400746f78dee003a380c701001d1e962ae8063079239da3bfc05d16111dee0318efe8eeb0d2440047638d723a123a2c0631cf11bfe1a58e408d9f133c724461580de38522d1c06f0dfd03f60aa80fc89fb1ae430a41ed833207b21cec34b073905a60a88168837b065c0de41bb832e06ea0dbc197036d06e60cb81b888031aec2d1437186920dc2127c19b049d0dbe1a68400836b065c0da417b82a605ea1b6c6b50d9d084617d8774825b15a43f0408f896a36e2005c2db05ae0a6a001c0031ade023c0318d688007002c1a48d29025a019c0018d690aa20db421f8d711ada0d841b7400b9ad2000c2a882111a5235b4295837b1ae204b41b98d7b0e8a011407b877b0ec6109400584030812046c6bc825104de35ac27e82a88ec704b407b8d29008a08440018d6d0a56019c0a180830aea381c3e984030fc6046c3b18251055a0aa46b5477b800614ac0e34745800615446948d6d06f635c41b08d60838f15440c88571038d08466b48d2906f635c46b68003025a0dcc6bd828b1ad61544141852b00ce08446b0804501ee388c21285750fa61f8c3d284570806102471242119a520dec6b8877f1ad9082e10582d1042104b66b18d690fae04b46a1800300be35b429583598aa2064410b8e6a825b017c04780031a5235b4295855100d238146b0812d1ae206442b987cf0f9a1fe43fb877b0e8a071410980d91a520114001852b0682008c0498d31007a0d6476984031c4b3b846bc4e059ada04b46b8877f80061e843bf87b31b5f1f546bbc52b0e4f15442b9412d9a52017c047806900060dec1508d7b0526399c3a587e30e4e35dc1b780f1025a05ac19e8e249aef34a41bd8069069210941b647d79ac6000c6b58d690322154414487d71d5d1e8601f8eca8f3f159c6fe47838c7e1bd2150c37b069210f4150476582d6062a3a7c54f0eca38a47524471865636ba04cc76d0e9d023e00180990ada11c46b480031ade02646b8854f06861e7c0478d63085e0d8c3c487b30e9a000c7628ec2811f1e7c0018d6f013235c4694808f008a153c1a1806701ee3b5c1b187830fee1e8422b840302360aec041479f9ad2000c6b780991ae2153c1a18d6b0f3e358c2178f211df51e7e6b58d6f013235c40018d690f4635ec694808f0a9e019c07b87650fee1f347798ed48ecb06441a187450f06071c3b2836288e30e1c53f4099811e02646b7435787320f0204cc35708e235a453f88850006153c6948a050aea01fc3e689670fee3a8c3a28d43038a084c118823301b2287c538809901263c9a34ac233146d11c66b486951ad611c43cf8d628d2b0d5c69480030a9e15d43e687f70e8a3bec6b1806701ee1a521abcec10005023e70280031ade023c6b483570a9e0d0c6bb8d63085e3b9c1b14d779e2a35ec14a80030a9e0d0c76887b30f120d8c212867d1aee39a60c88e3b043239a278ac0030a9e3ba4773c7890f663b463ea85769c0b35bc04783571ac23814761c6911af538162168ee90f061fdc3d08457081a1a746bc4ca380260362650c5651dcd1bee0c882191cd5023e0478d7088e3000c2a783430d2e1a8c6bd8d790c0a10e42388ebe811f35bc6b080030a9e0d0c0478d790a5235b401f84111c09023e6b78d6106ae35a404786a31409023e69481910006153c1a1879f1ac603c47858d7b0d2e29fc03f8d6d12ce14ac01f8ea50f9e1f343fc87f70df61d14751800f038a350c0478ec68f3f0644001854f06861e7c6bc85291d4a1f343fb87450f06071c0e283630506085c2128ed08f3f34a403381910006153c1a186a31ada14ac4b38ea50f9a1fdc3a287831d46071c0e283631a860a0c10984251e29103e0a180150105101626b8e3c86af35bc1ab80030a9e35846b88d6d06c300fc7288dcd1d950d5e2298d6b1ac2000c6b7854f194632847618d6d0a5635a47898573007e0d0c3e787cd0ff21fdc3bd878306ae0d641b18361081e10142638395087711f43cf843a9e2715c403e4e3980ce38e2761cd6b1ade35a4001854f1df61f5e3a7876d0fae3b0a787c3911bf93b2e1a0852b1d953c2601b80789de30d0c7784f0786820d6277ec191038d3bee0c885511e253bbe0c88b09043e3bba773c6db0cf11a062a086809a5334a46b48ee71e0e000c2a887150eda1f5c2bb4ef582c60452779c5291d4900ce01980789de310bc1b14ed58d0a35e23d5c1911da91e7e3cf87f50f553b9e02a8d689d6715440944ead80da37aa755c52b1d53))) (q (q (ReplayFast.packedGroup 6 0x7127fac289038d3fce29586fa8e8314e402087408faf018c3eb4ff1808214e40cf40c18b92030273dc0211cf51d0672d8741033d15561e385549fdf015437d4fed873e394a7f5cddf0d9139c60258543040a06e23e2ce710f893fa602180868e7f14e4020873f033d3f9e26881709fcb12a417d86c89fc712a43644b6b82a2054c0c246ab84321aac3d5410585262daa007c00f02093f8607787b49fbf198c2234e63885e398a7eec15102a63f6e0c386f303093f5e02085391fae37527ecc54f1ca13f5e3a08e5a9fab152c7514e7f82a2054c0c345558aaa39fa7e9c2af04f509d602682749fa3015c1b1479f86ea1e7a7e7c09101be02ba7e6c3af1cb5387673780768fb713147ca47138e261f6c70e8e5a9f97086462f4e719ce201da7e4c31506713f1e03186fa8f0f10b43c38ee89f8b02ac0af4fc38b6a17042914fc18a8210627dfc49b1b6e1b227dec4d90cd204e42254fbb8d7616742494fb98332088a7dbc3e707213ed6098813700593ece26186b3029212743ac4fb1889a11441fa84749f5f0fd422e841a84eb09d41154fad83d208a22dfc34b077516ce2df85b30a453eae316863d0a45145e28b850b0c913ea61c883890ac637aa7d3c49d1ee13e9624e8f711bc2138a7d1c3df09823e8624e8f711f3f37842724f9d81920f7c0b88df308ed1c7e38f87be9f3715f41b283869f3302e40b44f97891a12242254f9582e23e4e6f984e29ee30bdc052815e812f025c249422b8a8a06f2113c22b05ae089a3d8c4991ee21ec27c8c5c507753e3e00582249f1b0ff407e4f8b8646134436c4f738a8606e2365c0ff1ee5058617b81610c421ccc40286ca86df183c1b74df7818a37da365c5ad094a1b2a7c4c4a50f613e1e1ca83b49f0b170c2db85229f070c5c36b4f8185ea18843634f7f848609ea1d8c76d07613df640386d89ef7150c0dd4f798d9a08227bbc1a304f13dd61fa84489ee7185c13d4f7190061e4426f4f6f86461b5c7b6cda102e13dae26683951ecd3da62ef86d89ecf1b643cb83d49ecb0b6c104478f864e08a2397c65b0dad0bc639783b282c30bc424f80ab02020582397c78f0e5d1db63b688029ec70e742494f61809a06d2796c1210c9e0a720dbc53f036d398e02a855d1c5b01e473183629bab14e479647e5881600fc6ea8f06819b257c4a980cd129914de02381b886fb0df43f240758a6e095c716405180a201d27afc0410a6e1d047694f5d8aba07126fcc17300d637e27adc52d0ae53d66036879e828f05cc0a34d7b882235ea3cec7070f393d5e02581b89eab3aec03b4f47809a3d1a7a9c60d049d3d46026854504ea06ea37fc52d1e59025e04b86fe9e9f146c28686489e9b03dc135811a80f7039403d4ed98a960f1c76c46f980d61be23d5c5570f553d2e0b18ea09e9310946f54f47839a14fc7a2c26b037514de12b85369e8714e472d45378a6e06827a0c39708013cfe121829c9c5b38b41544f3d85122c3279dc0771ccb39c40e240e78aaa015c01883c701ce399279ccca301093cde1c0808a9e6b0ea44fe4f339b9e396a067c05b019d3cc603280931d8d3cbe03280849e5b00ec0fb819e9d873b0c39e4f2b80be0a2477e4d69887e35a2067c09101be033a794c24306560a72736c2391cda15da793c47f08953c8e2858dfc9e43011c0444f15860636ea789c53f03713bee02085391df60954785c7810e86068277fc0630aba1eaa77dc40b1e0d3bce0238e409de30f6c4af4eef80ca0de2773c04701093b8629c819f0e823c1a76bc7b31c321f3c2b94ed585ae0832713ceaf085e1e1e71387869da301a47094ecb808e020a70dc0410a5a15cc3e78de31c32396c0cf839f03de3ada1e2c5511c350efe1df848307891c9606e8ec70ef6008c392478b8aba018c10c83c70f153b1e2ae80631d87037476381c49d8317243014e3f8a5638fc3fa4ebf865a0a72759c3ff0c2203f220ac54f0f9e1f346f18e591ca60f7473b4413882a104a757c0611de13a8e69487f49d33138c3ac87b69d0b090c13b4e7983d6148a735cdcd0aed39a62a7852b1db1167e2cf809503d9393620c811a9c930e9c729432f865e0b92723c4dd030d390603380829c57019c74c4e298ace37aa712c05f1df5116e22d87a09403115450047ef80b61fba70dc52b0ae61f3406e88089c2b058c08c4e11851a10c452d4ca18c121a146504e05895a0eea6dfc10b01f936e629485748feb00f43fa4d7b8a6a3c1a6bccdcd06a5033e10b80ce9ae3091407e4d6f8ac21a1c76f4d6d895e15e620d848d077915de2bc84fb0aed35ae3e6856e9ad301a46ff47e580d21f926b2c4db02f5358e1cc809e9ac30cac6df4d4385120a2c6b24d3181ba1dea694cdcd1ca12c26728852b007e1f3c6f18f06901b153c73b480980b63aca400c55103891ffe3a287f99d221dea3fbc4f70d4a11ca3fac3a91ca51e2e3c587448fe314a42bc458d8b1a1a4c34f84fd0a451fbe3d2855d042e1e2a38dc2830d05033e067871b03891e2e3c5809903891c8e3778a7e801f1c8c00747e58ac60dc208fc49d023d113e2b2844e8e9315443a446fb8aa21bea3f1c5511cd11f862a88f128faf155477747cb80d6386a3e4c06b1c551f1e035880c8f8b015409447bd80c63c2a3ddc3431d7d04ae031812a8f67063c70847b18d62391a3bbc3db1c9905760a4815c82e3) (ReplayFast.packedGroup 6 0x12863fd84a10d8d0a3e304828f01ae089a147c807044e1f1c032806d03b6164c23a844d051e2b9c5718ad6851f2974143cda3051e0a1c5f74bfb8afe089c0ed80651d05199e12186370ccd2fb635d8f0297570fd422e8ac9895e1062143c807219e1acc18d814b1b46201c7f38287018a03bc0ef822895770f643014291826a04bc01640a5831a029417e90e5064e1bc437282431cfe061c564827b04f2013455d85e9215e3a6c14d81730272393c806867905c2147c1484abb84862aea564ce9b15760a6c09c8ca095773a6c0b9822685230c9c17e8dbd04f60b940859064851f0c6c8254287863a134480e829102dd029637286f121c6029414385d517f62b247b88bfd218a2fb48638728814b02944e74287a1c61bc43728abb17f60bf487a81df05b60be43588bfd17562b248628bed02923dc42668729216e03bc143828f1a6543d68728327044943165fe831d17552aee85690e5064e2aec5af90f4a0fb17dc2fa902b0356151a82dc6b920b52d7e024804b04f92aee05090ad0c2e2aec3788ac920fa2fea55dcb5f218a2aea87acea1017e07a41114dd1895e3742854cf170086006c05f4f99896e0c147cc509f860a043484f4927865a42a2492c925124e00b2879c6391d2543b631c84b321d943c68778f5704ed3cb626883231b46201c79650ef84ee151413d4bcb87ba2f2a857c32d215d40de1219036a1db04446d350eb896a17141b650e9866e06326d3c45f1b4d439e0328082a1cb42b451a82311439438e8568a1ca1c3136409c817aa1bf15a433d507da0fa3dc286ec48f090a106a85fc55f217d36d66da8338a1b715f430150d987ba3daa7b3c4cd1ecd435e0328222a1ab0b6c1328208a1570c0c0d790aaa1a7134419182430536432484dc64f0242426a868c2fb200d433e2ea8f8aa19b0bec6d550cb87f6197c314906ca1330c8c26890991f1542c619190b0a193090c14c50c7899a3df285cc0a12171424e17d84a92125431683e900a8183030410350c38ff6201c39750c18afe148a85fc5610db940c62599030a17b158433d44cb89960c8c3978127213142ee13182e4a1731c2480550b78dae1b2c40550b5860606bc0868276a163078c1118dcb018a17548588fe6881f019c20750b3802a050a858cda11f1542be09a8298a05f170c81750ad94062abc842c2bb210942ae05b8206a0270cc480950a98cd204e414e50478966411a853c4a507561b226b5c6530cb21f046b550a585de1b1a851c1a3041542862e4820aa13f06a413b4f69899a3da284ed0431021426e80e90999b4205ba796d01d1e5a05ba84bc481091a0f0a84ac19b20d5422e18b908a9bef3e2c6fb8fe6a1271b246e2900aa1231aec0f382e4a11f0c0c0d8863704f12b8e3978ae2a0af134482b508d8baa180a845c7fb100a422680d9042a10f01940435069817a41a2842c59120e1420e03281d2a1030c7c0b84dad82aa09146d6506f89520bec83e815c9f0f034c837476d9f121db47c34f99821a3e6283fc0c7063e40f283ecdc504213b061f38ec0a0f7170c0d8820e812f059c05e8096a0f3190c13d5077820e04340165075895e0eea749c3051d253e1e25285ad1f0d41ce2088b08a0e3068c0ea42df85b60b4416f8e78a0df0344016506d848e13f2250c4a1153d198e13c827b009a06e2202c663080941ae122802ca06712bc8198418a0d312dc0b450679ce209fa832c1e90059418e0698226a0c30c140a882430cdb0ccc35b86730cda39e66de8e7905c9417e5d280c915ad41760d181d6a0b7091c172505986920e1a82bc0c702e14156287850b0cfd414e1728dbd03ce148a828c5eb1b95413e01181428c1f183c291504d87220e1c0348deaa09703242678170a093136c19a86dca08f04440b445ef8bde148a7c3c0a907ba3e1a822c1e71e8136de1888db6a0871c2c19c5041842203fc30b841ea07f17ac2c98602a07b132c0b8503b861202f410650398bda3d0281bc32d05c940d609384cb02dd40ce24683baa0630c0c08880bd02d13dc62548f708ccf0a6c330c6610cce148a75fc2431d7d40be18181b1205b078c104502b8bce17a4291475f8d661d7a58ac55d162940a62a88edc9f7f0bbc7df4f9d89823e72813c05500f13f4e31c8fd2a04b14a46b9502380ae39da7b7c4d11edd3dde1818f769dc30104770412980b604a23abc3470ead0fce1a383f28dfb065437e4241832a09027e2c2f71f894076268901c8e5f0c74397500b85f6402a7ffc0691ffd3d0e0208f429ebb018c7ae4f8189423e026bdc03f1af51eee03087ba837b150c0de500384ce400a7e2c4a71f89408603281d6a03f043c0b44fd3848604447e9501d86461b5a365c2fb09521cac6d2815d0d960842397c4c90e5d406e2688da3100e05bc14686d6a00f129c80350198986138a80bd0110a461ae41238daca02b0ccc809c5eb044940462f48dca988b12fc24e84e2988731146218492801f024401c800ea01f138c6e9cdd30dad403619582229ecb0c0c15d81a31eca3dda805c4a902bd402626e818aa00f029c0af4d65866a35920dec04b040a06f2802c0370a563af2801c0f91ea5200602a8800a00314ac6e7811c9fff0ddc7f44e91808214e478346938ac21a4c2cb4e2380ce388a58aceaf1d223caa580cb0104662c527fec43d0cf93fee0318ed89ff319447764ff78ae2)) (q (ReplayFast.packedGroup 6 0x1b2a697c0c72101165e89d85969a43038406f80e31a41347e07580e91a3d349e00d8011017d348e6918d2701ca34ba576caed22d203ac693516995da3562691c0df01c2348a8b3c30706d92be657c880ea2cb374c2724f7d9efa1ed28b1c4c31f0545860118015018545560cb9154a2bf12e41b6515d862e1d7a8adcb5f1d0d456600a824502160a3a823c305208d36fe1fc8dbe8ec7091c3b1503782a640da11dc2190475455e176815ea2ab0664104493f8936125c49f51538a86174a8a8cb5f1d1d41e61829077212a41e28a7ce511b9a394a8a6c3e114ed452e29e853f04f108ee2ab823a95a70bbc1758ad2a29329ac22a8a6ca28f2a8c22a8aaa9583127424c84971581435618190d4a28b0c1c7d5836ca01f130c80751438d3a09fa8a0c305212a09ec13c819720ed44fe25b83baa27b054437a8e8d0972124a89dc19703a536fe1228dbe8a6f150c29b51398c8209e23b1c62f0ec544de24d8499135944d60898082a267261457d82331621414e1819052a26322dc11788b2958f126c24e8497158d44be3958fc4a25b0a9419c4f2180d23c827c9c4c51f2605ba197c6b704860cba895c17301f944a655484551541260e26e818c8c6b18d44c15101860a0544835cdbd20d60b9257cc79109c92bb607080e31a55260e57c898315d918d68808634a24f131418a817189ca37cc0b85125863e1f6a4c1c23113052f8624d8499092e2f8283cc169005a120407e4f95898a0c547ca49f5a1de41e24bfc23313e918d631a897ea20308d41198aeaa09f08cc11a8a0a92fb006c8274635845e25f2313c6270c693f8e17d872b1b4a402c7f180a12201097e30b825ea247151432242978a8a192a07dc29701f5431e00990c6a243004c00880d68c1f36cc307849281f703ec308c611049d0f5626680cb07a912c62588418a0d30c24834501f89660c2405b901ea0af0c8482b511f89b23b32856c32b215904fe334813ea23b0134103510f8492443a88dc17304591fce0c887f30385446617786c8a22f0fec24951158cbe19947c247fd8ad21ff2889c5c920750f562ef83d4a22311a41f5510f856a3a6a12fc0ff04bd35860628d60a1370cac19184d11d36426c14d510d86160b92885c1a7041544260d381d4a183162486040d5804a007c06a510781360e72882c023003a0362881c4af084144062d2820aa1ff183432246138c260ff412750b1865642c212ec23f04b943f61958dca83fb0c5c0fe50fb8d1e1a6c27e50f9a1ea1b6285bc6b9049a0b926fbcda3100e37da6d5cdab042203fc85b50f7820237147c050e189b2438287ac2fb10162044872d05f2085438e0cb81d487ab0e541ee83d4a1c3117c766422b83aa08ac0ed4d618242193c2ea8d60a1a7182433d50cf8ac6148a863c01101b1431619690e08a2f182428b867a8b2b16540ed473b86560ac4862873b101e40747c5864f0baa3e3a862c2b1064613445f7816f018a048478e50b78c2e369a82fc2fb20bd08ae023822a8017002c14f8173201942ce29f81baa15b368c4038f2d05b637da84ec5a5077d128e1f383be82030bcc251810102b9420e3b8907d86220ce26e1c2fb09521cac6d28dc29bef0c8c6fb5035863640d26e1d00b1b861b22832c5d50449417e3958da51b560964108504b8a7a191280dc015003a020a31ac6350a453f9e1a684188bdf012c02482768bdb17b42f744a19a6e42cc06140a5814a12827dcce8300da01941c54f6d9c9e0a3a781c27b009a09e2715c16321e134de00d8011018534ce18e901b0e512ff6268832302dd2fee183863f09620db25f7c3231fcd029637580a497970a3c0238276975b07a40598d62974b175411340a589420cf40524ae78baa2b8e062822695c3146c28a867e95af11741fa8dec915704d474d4751836609f2362c5fb0779029605284a1a15a287411a8a6e83fb427436c40a5814a07f437888ab060a090c13c819704f64394193817d0dca128436285f716863a6c0d5829b03b640ac3378e2a8d8b090c362875091574394052832703fa22ac56b86f1048605f485686e50bee1284570902b0c86065c0ea828695c315140ea8b4295af090c304829a928b066411248ab814a43940fe82430d8a0c9c0be8751844e08940f480d68d8b3a6c0358226894322ac869894483fb07f45584287860a411c08890f083fb4394052888303fa1284143819b048e41f4501428782fa0c1437290e5064e42b450e84a1050e2a2c2fd85f504f6058c1df44a1a1ca0c9c13a84a0850f0be47c4876d0ff62e941438ae089430c1444190ad143a4394193827b04f204340838163032e280c11281e9005a089c03281db0bfa164c30083bf151602a42d68bcb1a6d07f6052817d060a1b9444190ad143a0be487283270c2e07f42ea85e90bce1b1425090470c8218bc8158e7b1d063ee2362cbad15ae417c7c5832309a23db2250c9eb050e12820fed0e5064e07f413ac2db044907f605286f1110642b487283271406427c0fe8111020e09d436287510a42144c3214751805a07a411246c5a106089a147c27721de06e20fec0a5060a42b450e8ae304ee067487283270c2e0be4112828f03be1b143a881fc95c702840548169096e2a2a147d0e5014a0c9c182815117da43bc13b8197044a07a430b90ad02fa1bc43728a1d05f216b454584b702d22fec291862f051e) (ReplayFast.packedGroup 6 0x123c1b885691986115c65c844b1c21115e034837b01090dc63a5806906921aec35c81970a4632cc2a28cc108ae330c14686050cba1094218837106f632e222bc6b90d6e1a0c15084568e970d2435d86b90d6e065c2a4854d0a46330c65985450d060a846608457884a32e42048456837f38ec3e78de3037e15242a888f3232506fe0a080dd0d721adc0df874b1012071477e821305061f243e5856916d3111434147cb9cb203743d58efd05060714109880909221ae424584850d6e123c5b486830aca1f2c62f4b69884a0d8c3e58c568f930a0c0e587c90f96314a3e4c14101ba01f43e58c648e9706fc0e581411cb20b6416e874b196a0d8c2128b6918b60a6c3e44c5b8d760b8416c86b70aca3ddc2f84b698efe38e462847c99c4631ac65a81411c761f3c6f18e59008e330c7748cb912fa1f241c08cb3196e00fc3fa8e491ca630e465e839f040a030a3e4c0471ca91d2e0e58e3b0f9e378c02382d905ba1f2414d88f316d231ac65983610e9632e25b4c0671c460d9404248f385ba0b640e587c905360d2402386bb0d72121424781970a4632cc2a281ab198235ec6358e2301ee10fc72647c986921aec24882e3091612140cb82a1025a1ff465c83770a8615146598cb7197a1fcc66041bf828238ec3e78de301ba1aec24886b905c6122c24286b7032e00040df88f3069215a415084450ffa1a0c2a282830f9232e46598ed319811f2640481c304261f2462d8c551da6318a479c1bf0002050471d87cf1bc6037435d86b711e6018c5b48e0b1c2e08648c78cf09c2f070c14187ca9c170b8435c82d90d6e084c11281c30aca0a0c3418cd7088214ac7838ceb08061e847698c711c1633ca479c0011c761f3c6f182e105b223cc1128cb31ca632cc65a805d18a2019c35c819702e63a0c06b8c39004e40ac1d78543197923ce65a805d1c2e31420dfc1cb028203740df88f316d232d402e8c5096d320240318c5691e70b7416c88f2837f06fc4cbc2dd05b2072c479c29b0f8d06fe47981cb0282037402382e105b2088c0df8997101231941458c52932f31444cb8cb706ee39524cbc0e312a506fe0df8b6891e70b7416c81cb053600040a080dd0d760b8435b88f30446265c5b48809043235a46304b698d761adc628821d1ad232fa4cbc1c316d231441bb8cb701c6265a479c34905ba0b640e5829b028238ec3e78de301ba1aec17086b9032e23cc0e187cb044a159c7ac852306ee32cc2a18cb71c9232f26b4c5670be123ce10982dd05b2072c14d87ca8e970dec6b441418f9a1de40e581cf008e0b6416e8e3b199a32ec3a58ced00c623cc32787a30f7a0a2c03e829b1a0a323c3ff874d0f1239d4212814102e631741e48cfb070239528cac6bb0d72065c2918cdf0a8a35ec68948f3839e072c3e68e3b19761de43a58ced0aba018c02381971a2a46540e2874d0f1239d421291990aca337c8cb88f2a33332ec2ae8063038a1d343c48e75199a0b8416c82dd044a34443eb878b18ba33ec06d81730532323c21782891a0a0e045b448f38ef21aec35c86b70cf2148c347868511e6344a7bbce39044523ce682802b05c20b6424282dd0c2e14d46bd84091da63f9c63b8353007a23cc08d839f188e088c7bb9150a32f073c0e587cd1c76337c65d87790e9633b42ae8063232a07143a687891cea109468a80470d720b6424286b705ba123c2858545035619e43418d13053235ec63b80f702361a3c20c5195839e345465d86bb0d6e084c10c8d11231f15942f847f38a5e10241d383528e97073c65d86bb05c21244171848b05b2121424781970692337c3a58d150ffa0a8429285430a8a069c68284191a1e344c2048ed306a600f41cf83a7188e33ec75b83770446317410b8b768e97073c0e58cdf06820d2465d8ccd0d761ae416c86b705ba065c327855b05160a6c8c785230a4a150c2a28d0f1a2618143f98d110e963d2610985f08e9732ec145855b00d2070c3a587af1e9219723f9c2190b361fca8c7ccbb05160b8416c8567044a344410c8a269c77463c3f8c3490d761ae40cb87f10a4615242b38e511c76338a3f8c5430a8a46442a887f11981464676e8db91a31463e8c791912327153c2a88cb4a3233b7472885f519c1463e8c78cf11d56335a8c7d18f1fb2338a8c7c54f1d5615cc2938cb319c21e2c2ff8cdaa31b1dfc62b8c511f8e31823bfce5901ba202465f877f1969462e65c880918b54626295852919c90d6602d83589fef15447fb518785fe370a893c0c907be449a8c2c0370a623c1a7f4c3811fd1460e141877a9a630a0c698518180623a5a8bfc03500ed45f602a80769ceb157473a4713875e00f43894af989862be47c1517b895610628bcc48d090610628b2c4c322c945de25484df1bbe084284ec7b70e5636948058fe5014242728bac4c305de0c5c27287b50f6e1efc4038da50e163e0c36383390c9e185c15286aca2cf18cc8b34f418b020e1a2dcc5b91e8145ce190900e80170ac4005503983d640e27b4c3211ed13f4e1828fd28e9f018c3a7472580d61c922c6c5830b1945c61829077212a09fa5b3c31d16cd44961769124a16f055485b4f7d89863df4271516f85f21b1a451c49b093a228a8b6c2f702bd45ae8458f88a24b36d40af4ae58986131425f8ae4818f031c89251699b8a3e22840c72b20160284181820d05b6)))) (q (q (ReplayFast.packedGroup 6 0xb8c2458485032e0a5c66187fd0a8a3304735811c852f14ac01b86b90d6a15346b983610f9e31ac6f1826b0f8a3b4c20182971981071601b8d7b18d601341358119023603dc641805302c601dc0728c3880d705043de8c1f0f7a05043fc80790e9a1f3406e88091826071461080630f5630ac7ae8213087e15946178ec5182e01ac72c87cf1bc614ac774874f184a03dc3518c151af630b221fc6bb0d6e17c20e2c7bd028201e43a687cd01ba154435d86b9032e0d2421f8c25132e159c0df85230426307c2a281c51c0e102461649978f7a050461581410ff21ef43a687cd01ba1eac0008997087e30943e78de30d3a30b47698c1e887f1ef40a087f900f21d343e680dd1012304c4cb855113ae0a0c34b8c2f1d8a305c21f8ece932f050403c85510f7a1fe43a687cd01ba275c1418e590f9e040c6168529132e30946278c21185a0a0c62d8c2f0c0a0d246128de303221aec35c84850d6a123c0cb8b790a46307c20c8543068210246148eed17ea169c1a94b798506316c61782e105b2159c1128c2b170208641b28b7898b71ae435b90de989f1adc0318ee91cea3c34617499780f205043de87f90aa21d343e680dd1012304c4eb8283132e30bc76287c7182d2e0617082d90d6e089461582191702196c5be49d783861dec1098219184206fc6154997932e0a0c14a8e67182d265e35c86b71ffa37046108eff1855040e35c86b502051fbe2b4843d0cf11ef63de80dd0f9a1d3603c87f90e9a1be635c86b50df11f1629589088d471ae435a826d0d46448a3dec7f90d721ad437c80790e9a1e8c02a80790faa3aec8c087cd0f562024400821319c6315461e80930f7a3b14643806b037e3b1c66b47bd99c61aec35b918f19cd1d368c487268df309b434e9122839b01b406c41c18ae6275c8be410384da448a03cc7bd0ff207340a08c271976015435d82e105b21adc66f803700f2088c62e85f101c215243e240798ff207340a08c270f7a040c65d805500f207043a68ebb2302311c2adc0930df1070602a81c11a2a156c77e82830f8d070635d86b90d6e15946e085f10506070203cc7f9039a323c66f87bd020632ec0a08c270d72121435b848f067a01e413682ad04d6344c6e08c7708423454208829314b101e601b8cbb00aa1aec16c86b705ba0afc03c828305461c3c2b280dd0be2070610981c08f7b1fe40e68141184e1e7e65d80551a221eac3a68ebb1e12337a388c33d1d190af665d86bb05c20b6435b822318ba17c43f7856719d906f635d82e105b21adc2b38f59044617c2081c7f9039a32ec4cb8c8f05760af40e68141184e015435d86b9032e040c66f803700ee1c443878de301ba1eac68881bd19da0d242b385230a4a150c2a289091cb6343c689840308120e9c6828cfb0f3e46540d6801d023631da0dec7bd1cc6345434b8d04820703ac07080e519f631746238103006e337a081c1bd1a1e012c03c87111bc6387c62d8c7701e2317c0ac810319be35ec2058c4e98bf31dc743818d09ea0f9466f8d0521ba383a62dc1630232337c2019184932f1fe415a82bb039a32ec0a08c2719be00dc62d899722fa03843e38c5c932f0d240a08c2700aa1aec35c81970e221c3c6f180dd0f5634442b38523232a14940d68c77132e242262dcc2719be00dc65d8ced0aba1f1c62e812901c21d3475d917c989f34143518d1296d332ec02a82e105b2089468887ab0fae1d3462e8ebb00d646047718c468ff305043fc81da828f01ac07b8146932f100c74a47ed8d721adc33c867b084a0a0c3f647f98afe1fe2479c4f919f11fe60cb853f0d761ae4291859310c91fb63fc8e748883110433c47cb8d761ae41a490ce8f931a6c32145718ae239f23d1c0550eff1f5475d8f08806300c42938fcc8e9701543f0445780aa0d2435d86b90d6e065c29185250a8a1d2c3bf8683087a115a3bfcff5192d115e2a880551fea15d46438c95191a115c3e7474b8d721adc68a8cdf1a261a0c01b8079087a1c4468284579bc604721b8c43d0d050d8e6588c85198e1ef466a42a1882e190a0e7c68f0cf106fe35d86b71ad105060e781bf02820d8c6764141837e073c0a080dd0396333465d82a1191e396435b80630aba3d743bd8e750f5604a410982830f92109476d8d1086c706fc0e7814101ba072c6668cbb0542323c35c86b706c6317410b805b0252070403e854905062da468a4363839e072c0df814101ba333465d82a1191e0dcc4cb42a18d761adc02f8f2b05121eac2a481c11e9234420dfc1411cb203740e586bb05b21adc16e8e3b0f9e378c0df829906c6154440482a106e21ae424586b7091e32146278c8d00ca115c64b874b1912112403186830f561594649474b8d761244171848b090a065c1a485690ffa150c2a28c87192232543f98c8b06ee1dd222bcc8d0916123c327828b0f46112c0e18c89043238a464942a19012154422b8c85189e0a8464b828b0ef6070c644821906f63d6464942a18d6e0a8464480631eba39d43d58213084a3b6c64944578aa21aec35b837180be3cac76281c50f56334466a8213231d0d8e16e82d9039606fc14c81411cb2011c35c86b719060dc48c98cb51d5e01843dd8cb906c639dc66184250d0615943bf8cbf18a20f1c0328cb7070202121b8c1bf1906072c65882dd05b20a640a08e3b0fa6380c3f680470916) (q (ReplayFast.packedGroup 6 0x13ec3f24009885a00243c34031808e01ac7204005800a00c40e4812b028e33746658c090a52153c3578db90f9e1f343ea8de301ba396475d8d7b07de31d46128cb900c638940e38e75191a0a0c2128e22828f051c1c081c9025614a4002806b0d5e13cc14b868f181e339c6178fd90f9e1f343ea8de31cb23aec1f742978a520f6474683e7066e153c2b987d10eaa1ad435b8b4316522d2c5a4849b09861ec48b98236828f00141ec806b0d6a1adc2798b23164a2c7c24d84c309be1ed44038f8316221bc4590412b800a18046828d150d1e00143008d150062341466f81c9052e333403582d905ba32ec0958c2707021f9c64782991e7904ae03180370fda159468887d718ba3b9406e8e5902561dec73a8c8f050610940a34297999a337c30b806b05a6121416e848f04f610842118c768393072430080311a0a344c35a85450d72001468a86890c8617fc687912300d63d4466f840318ee00fc2988f070efa1d5434482d305ba13cc74685fb066e34443898c4721e207bc11b82191975072614b852b0a4e072214bc031000a01ac3578ea50f9e1f343ea8de301ba396475d82970582334c6068ce507de30b43f38c95025633021f7c54f006e24240298fd12046396c1f784c7072a127c21d42c1800a01ac0cb85451ea20b046738c6f086e0e0460f8057006510de72c80dd0d761ae435b88bd164a148c2b28cb319c61d142ef8f5c858301ac7a885450d721ad434d864308063c1c3e2803f1e6e305214bcd0d1a1615143428774806300c427981038d521c42018c0050c020d6c6828d0d0a9e040c6858cdd1a0a00c4839829718e9040e3458102852f01ac24286b5091e3d4413584191a1605365918b1b0c422c12018ccdd1a0a01ac242848f071a023420c8d0b006241cc63a4031808e09ac80d811a800b18041ad814d086e001468287eb0719001621b814d0ab218041a1806b0d460e043118031184e30b4295856f0f9e1f346f18e591af61eec60a8c170d820a5c20180048063053421b86230ab2180403586bf0d8209ac2928543058215cc3e787cd1bc6396448487bb08060a5c08c8c910062058c61a42c180d61b042a1852504d600dc68782c1191e1eec3c28de31212396c20183af0232058c62342c18d46344c035826b052e13842348cbb0ef234c416046bf829a10dc31186a307d215643008485091e10843698d1318ee35ec3bc8e591fa2109435f46d380ae1564295877f0ae51b460528b0a8c470e0435183e90ab2180466f8c1f231215bc3e68e591fa2109431184030d7d188e351860119be46242ac856f0f9a39643dd8c870702307c7e8842501ba1f3c3f48ce50c0a0fa4242848f0c4a094431184210d7f1aa4237462380d60a5c23482c1230632ca21bc14d00d610dc3548b20800b14ac2a18005185a346466089091b9a40a2002c52b0c0a15bc3e78de30fd21f1478383530c46001461444e18a6a35ec4848c7708060a5a21bccdd0c023414035848b06b6193c24784470ab21adc7288b25163a1f3432d80dd0ef632e20a6c5590c9e18041ad834300d6122c24786d3029a3414223852b0ade1f3472c87bb191a10dc682856f0f9e1adc45d8b25163a194477685ff0bf6341c2cd8d08886f01ac1aecef3071905362fd814d0c0201ac1ae87e7184e2da41aecccd0c9e0d6c24582d905ba123c6478451053a10e41468b0e829b1b4c295855907b20d0c03586af0d6e39443e787cd1bc639643dd814d180a32143f38c1d006e3f4481187c51ca610dc219849f072a1e6c3da84e1029e19442ff85fb09e6333c66888cd0b363bb20a7cb2507d22d1a0a6c5591ca21f341ec834300d61abc35b86bf164a235c5a583e707d2118c2348b2d16662d1c5a08b3d093e0d441ca84c108660d7427087b50f3605340a786f68d7f156472887cd1cb21eec29587e1119e1b4446983d9068617fc27990050d7d234e03587e719051afe72887cf0a5601ac35c82d30d5e1ad435b82dd17fe30a438986bf182230b402585451ea21a6c0dd8c1513ea100c58448cf80d617ec64987e7200a30aa369c60119be3374603855907b20d0c03586af0d6a1adc2ff85fb09e6338467185270b363b743e787cd1cb21eec64387e7183e3f4421b86bf19ca1a6c4678ff916951afe2cd86051dda064c0ca88d7119a234c36986be932f0a6c72b47f9996633143f0c0630fc11fae0238cdd0a561564242848f011a1064685856f0f9e1f346f18e591af61eec63a8f4d19191f9e02383811d711b060268f448d7f1afc3608fe109bd1dd603586b90d6a3d4486e86428e33346c7a88c7a8a13086457d437180d6124424283bd1ce20eea0dac06b011502be03582e105a606d40dd8543041900363f387eb0f821c6400680ae839317fc67040998a8a150c285852b06820b6416e87751e46013c0378069182e306c6128c29185a304c2a881bd1856166c10f8099185e10fc14c83708133064430282930a1202640e447ef80d602223dec1970a7e1f2a1b8c6b90d6e15a41b8474f9dd631c2029c0531e111c0e626870318c51d365408a770b5a284a34bc0371c91050624d9174800b169c0028eec80f33f646e687c480d701ac03c8141183632cc3fc81c5200a32d214bc04d1e99071614b8cb90d46330421f8cc3204a1f3c3ea8de31d761f1420181c4887f1ae435b86970fdd0a5e1a486bb0922) (ReplayFast.packedGroup 6 0x2c24201840b0822018667c87c91a0100ce00d80ff000a0d6c03586bb0d72065c01990dd00c215140e4808d052e102c58d88c902550a5e35d86b91a0a15ec2c788bd0a450236035849109161214247854f06c238fc03ccd071ce2310a030c01b01fe00cc86e800506b601ac030856d070e2c6c20584111a15018600d80ff00664374002837106b601ac046840d08222c6c4648389070e06d41a84033803600141b8806b0066018403c808d081a14d42088b1b119206d4687835107dd06d603586bb0d72065c7388543022e311a046c06b1e6901e62a78ea3003600cc030854f20e61032030c6b90d6a15143e44033800a0dc4035807900d601841ed803280c301845908467163d01862348465168500ce59884691631006e002837100d6121424780331ea2023420c801b00c20ea403c4061803601ac0198f51091e12140468419000a0dc403083a700f32c5c2348b2880c301ac7a8829706ba100c35d86b700c21b04135850b0a863d8468781ef1d4a1f3c3e687d11bc639643aa8f0706a6000476c880d1a2e0f7435085f080c301ac7a8829706ba100c0268079036a11a423284231ce2390403044239a1e153c5948e0716860f6c7344079884630a403c8d0e884701ac7388c1100f2311a206c06b1a3239c4626435d8a5614d46894297880601ac7a8835d081a0a5c1f78e710a6a3462206c06b1d4d0fbe03582971ce230a402b8037121203ac70e435d8a7e01ac35d86b9032e01de1d383ee803701ac0198f51091e1214046841908060134002837105ba065c6808535003633ec29f8f47216617f47498cfd081a0ebc620835d1846015c01b89090f021c5403b80e122b63162206c6bb0d720fbe2118b16822f15f4291401b8066001404683710806045c67e854f00d63d446808535009a15cc3e78de312120d3c00d8c22811b00cc0028371011a0fbc6118057006e1034620842b19f63f643ea8ebb1d2d10ae0358f511a021aec35c81970a7e17f467e83af082a108e46185230b022ca2206c06b1ea20014680853506e20d6c0cb8e7119fa103429f841507121aec35c86a50afa234429144159636102467c86a5164110361ad83430d6a33ec1c5854f163622ec5918b170ae618642d38d9c87df0234019800506e201ac7a88d0106b60d7467c840916362ce41c0c58f070d0d7608b806b1ea201341ae8ea719f50d7667e8d010a6a153c8c887cf1bc60d3c00dcc410106006c782434f807a3f3208bc06b1ea2340429a85fd19f6045c2fa8cfe822f3f1c65b408d80d600cc7a8808d074e0ea408b834f0bfa0d4629f806b0d761ae40cb8d1906a2148c2af8cbd0f16345a1a8c8bd11920e142048d06869f01ac29f86bb0d72065c14b8e71185200dc07585551a2e157c40f8522852f304462480370be603ac2aa8c4a822f0ea41d3806b022e2c6c1a78351036a0a5c6238c1100ae3f643ea84151ea90a5e0358e711a1e3af461440619876311c0308c34822f01ac026800506b60e2c14b901b022d01860308ff518710a5e1d4806b009a020c027806502c6311c61883c91cd1039e78b8c48811b01ac002837113f900ce002837106b601ac639835d162e039c0198b27052e31d41c48409011a31f214bc06b0d522ca2073c00518e60d741b8806b090a123c201842121ba0a5c0738c7686bb01ac1d383a9058331e47388c32852f1a7c59440e78a9e039c7518c3281cf14ac0358e7118f20e9c6bc8edc806700141b88c73052e00cc63a86b90d6a1f240028c7306b601ac35d86b905a61ad416e819718fa09ec0a681bb0032011c0258523182a0e2c61980e70abe31ea14bc06b05a6121435a82dd091e150c2a290ef18f231f421083a7164e2cac3108b06806700141ad806b05a61ad416e819708a6437401985450a7e43bc63e8387029900ce229835b0d761ae4245848f0066111c63f842d11962c7459f812b9e82148a019c12b00661574635412b88a64374635812b1cea31dc3c48dae82571aec35c85610a461fb44648687081231f2019c4530d721adc2128c6b00c600cc73b87ff0f120a0c3ea86831aee158463b403398e61aec35c86b7078e31ec2b285230cf222f4018c58f20b1001603580050256153c0188f510066401472883610f9a305472c80470a9e0b02019c0310a8a1ae435a800508a601ac7a890dd0c9609b46628033190e2c54659403380621514002806b1ea2065c3008c6f1de6114c1ad838d183e015c019870f1cb210dc7808ce6806304ac2a7800508a618041ad806b0d72121435a86b7091e065c20c9189052e33942ba87cd0fa639647108eaf190e0d742068c6f00620e3460f814d1e023f44128826b19ce109466284370552142c38d435d88a6123c242841900d60d7458d42c19d5e3904633429782560014802854f052e102461680311ca232543e68e591d5d0a5e0959189000a114c2478485083218041ad806b16360e3401886b7167a1ad459d854f08a60d6c357848b091e112459a842d085e10ac2138c95180236e459c8e070f9e39a46f18353094a0e543ac880b1f061bc4589412b800a114c300835b00d6122c242848f19be04ac20c8d1308122c6c1c680310892323c2178b348257180466f800508a60d6c0358f5121ba31dc2058b1b071a011c09541c98a8a1dd20e3c26d21ba192a0a3cdcf1af504ae66f8c7708163904647842f1c4e))) (q (q (ReplayFast.packedGroup 6 0x3d446354087808e175403582e109160b648438087196a315c1168067043e2dd44cd817b01922b52030c03300c2023404cc04700d20ddc3f7408d8066152c0178527011a307c2b987cd01ba32cc10c8800811b02342b68eab0fa21d543e687dd0f9e378c01980610a9600bc2cd852700d60b8416c84850d6a1adc2478353230a2c241d68099182a17947a880e10bc602bc1ba841881c32cec58d8b3d0b5a0dd41f48237166e0cdc8ba86f4811b3aac3e687dd0f9e378c01980610a9600bc2cd806b05c20b6404680990bc617940578375184a1e842048c151ea230b204cc2191835023675587d10eaa1f343ee87cf1bc60d04019854b005e166c293800500d61abc35a86b7006e394c1d183ad011a038404c88d70bc617843e0814f043213041e983f118061e7204cc6b70d6a01ac019802f1d561f443aa87cf1bc600dc729808d01c20eb41d187cd0682152c2cd8527000a026417082d9022f2c64057c5d50bbe089457d40998d6a0fa405784cd07a602643838b450f721392057c7dd0d5e23142f28b2f0f82086426184e507e21edc6018758813313341e987950e0e36943dc8f8109ca1b42046c989131616b44c385df0471018601785d50a4e001466b8713187e3aac3e787cd0faa378c75d8061184246142018053191202346798d7b0e9d023603586b90d6a15147a8864318e21e8434d8cea80c3001466b802f0a4e01ac0308fe919d602343d08f5118e1023666b8cf31af63c64638406180ca4632017c005005e17fc677403d9cde45f2017c06b0d761ae40cb83490f7a00bc66f8d0f1ce2150c6238523007a32ec2a485671a22086403d8061184d01ee07280551e7500be2fd802e80ef34a4769406186ee3c82017c07700c201ac0178d171ce214dc02e8c4b18560f9c0728984805f01ac75587cf0faa378c75d802f00f600dc01e8c291ffe312203dc02f00d601ec0dc850b0a8a34647698d0706ea168c04c8053192101ee023804b185201ec624402f80d63dcc02e802f1fd901de03582e105b2338c659822504321f8c57d805506ee307a030c7f10f9a03743e78de3069201ac35d849105c6122c242819700c2345c738854318961ff401e8cbf1a3a3b1464986151a121e84769871880c31f3406e806b05c20b4c2ff820d197a3ffc10c8801185100ce002806b0d760b8424886b905c6122c16c84850d6e065c6748cdb06921ef467d803300c233f42a18f850ffa15242b38cb7044a340c67f82191d562c0c57d87cd06ca037457f865b0385018665b800519d201846808cdb06e201dc3de8cfb0a561c9c3e78de3069e31041ac8ec918b101de3de8cfb0aa214ac0a38c7280c3001467487bd19f60d2466d806b0d76124435c82e30916121435a81970a8a3d443fe852318e6152403086a3038d01866818cb70a560b6416e8cc905360a2c2b88b0d06c2308c1bd8cf88067336c0028ce90f7a33ec29583710066310402e8cfd069e378c3e79029196d017635d86b522a500ce0028ce90f7a33ec035804b03721514680850b1ce233f466d852b06820dc435a805d140e1ae435b80610066340a030d0250c0a15343e6806115e222c42d387c080c316a42d688bf0f8101766808cdb090a1ad42478cf9083210245938af50b5a2cea019c43d039d006e032806b1d9500265e18921022d0016002837100d6002466d806118de3d4400d8cdf0a9e46240198c3d0ae61f3472c805d1d92315202ec05d07922032019c0a1003601ac004806118de3d44026800519b603a4057826b006607bc0fd8f7319c100ce67282e105a6337c2a791891b721f443aa823d066e01dc0198aef0bea083203bccdf06b60e1c27b8e8d0d1e1fe46734061800a002466d806b00c233847388c3d01d217d467183c7130d00ce0198cda80c303fc002800906e201ac35a86b7032e006c66f854f0a4e15cc3e6806116462c5c2d68aef00ee10dc046407780d6121435a848f0a8a06c4210814d19c90186004801b19be149c2a780050ae61f3406e835b0d721adc1c380610a1601dc6738cb30fda1dec231871a80ef002400d8cdf0a4e153c00285730f9a0dc403586b50d6e01da030c01b000a002466f85270a9e15cc3e6837100d61ad435b8061011b339c03bccb31cb203741a181910ef639d432a865b0f822d342d38b2c80c3002400d8cdf0a4e001466d86bb0d72065c03085230aca32cc7fd8ce280c30d6c002801b070e01ac34788d080370024002806b032e14fc00d8cdb0d761ae445e85230abe00ce67183c71631006e66d86bb0d7215f429185f719c60f1c4634009800a0dc403586bb0d72065c01980610a7e01dc030853f006614c400d803f01fe00140358197011a002420190dd1e0e1de43c08e590e2a3ac46118047070a3ae43498c8b0f76340a004c6b90d6a190c325869f0d0e094467c8d0308160022046c0ff0d761ae4242848f0842340420a84111192045a030c033003600fc07f800506e201ac242848f00c21514210808d0a9e04ac8398d00825739246e68fd8811b33ec68983a708222c9a030c0330a62006c01f80050d721ad4046854f0ae62c243e78403081610446f18e4900c1023601985310b4a006c01f800506e20d6c03582e105a633ec1d38b171cb60e2c3bc877d008e1f640dc81ef1e22344410682bd1e6232ea019c01b000a1ae435a803319fa150c2fe8cfb0a9e) (ReplayFast.packedGroup 6 0x402c1088fe5014216941e18103028f101c3cd83a510d9040e1a584bd036e12a423f80a309ca1edc6d28fe50b4a1cac80580a1078621940e381b51246029c41640a3838e06dc0e18865069a07040e790f7127a051c7f34039838e21941a4803903820e0201cc1b7038e219425480a30072040c23f80f5213a139207ac349069a12fc26084c31266072449d40a3836e21942548349069a11a40da83870f6e1a3427284bd097e1304223893280730d240db8d8d19b2336c0e381c3095205640a486bd0d620cfc25d8db3097a13943da87b70e563694866900b04223f9401c852f10da028c2d383a50f3603d4303821f080e1d5c1f9893110261eb41af8700843f10cc2138d910d1e363a0dac469036907262318fde838f06dc0e184a91106071c805872b0f6e13942608936838f02840e381b70386220c0e484a9125224dc1df84c10b4a13946ef8fe48393029c41a41c7838e06dc0e188830952402c39587b7038b071427241c7906a029c43283e710d9070e27c8cdb19b207220dbc865036e071a0e0c46b110506de0e08237036e087c3db823709ee070a10fc461110506de0db81c7843e0f646d28fe50e56071c805421f8f6e087c11b84530952220c0e284e2838708dc22984a91106070c271421f87b2087c436423787b20d241c38593108d08b618b8338843f12b408141cf9062029448041c989da13c46d941c7814216941df886c838b130443941c3898212fc49941c185f61cac6d290a7201506fe43681b787b621ca0dac72b1b4a4104866419187be244a0a7cdc51fc904761a684ab023a051e20d812b8c2e03fc837411d869a45ea081c34b0b7e0ef42d280e78142424a070c409081641ba04cc043072102362a68360811344ec45c407b87523f5a03cc1fb0d5501ae0208f0680a70abc718403d99e234742168d08805f13dc081401b87920f1c630400997922f445ce84cb15b9001600d80050f7a0024017803d0a4e01ac659805500a61bec10981bf19c501ae017801b001200143de803d0d2e378c046403d99be32ec01b8531074e03ac01e8e5a803700143de8009005e006c6708d0f006e14ac65e805d8aa203ac0e0401b803600143de8349001200bc1ec837100d61ae40cb8e7100ba3e142b380790752311c6258c390a563fba03cc0050f7a002466f80e7196601543f1401b800a00bc1ec837100d60b8416c801b01ce17541128cb304322bf200dc01b000a1ef41a48009005e0f641b886b9032e00dc03c8d0f00ba3e140da85490ace32ec688821900f501e60048037000a14ac7298de30f9e01e4754812a80f314ac3938cbc803700bc1ec837100d62c5a002c00900e600bc1ec8371000a01ac66b801b071601e46778e71187e0ea458b4079800a335c00d802f07b20024039838b06e201ac1d38b16803700240028cd7006e00bc2fe8cef0a620e9c72d877d0fb2006c0f78f11006717dc678401b800a335c01785fd19de0e9c00480370a62396c3bc80dd0a7e0d0403586bb0d72065c0db8f130032148c2b080e119ea32d46798e7d04da331a004c02f07b20dc400286bb0d72065c019853f0f7a335c61085fd19de0e9c2fb8cf10012006c0304033800a00cc610800519ae33b4023806b196a0f148738c5680c30f2c62b4033805e01ac019809900c230a460f8e7102563f54608406180d201e4073812b00c231240358f1680c301e407380610256341c0cb86b90d760d2468b85670a46151468c8409023a00bc1ec837107520222095c349005e01ac35d86b9032e39c42a185230a92159c7518c4a81cf0d2435d86b9032e338467185430ace148a03cc02f07b20dc4035807919c239c402e8c3d03de32cc07482191cd901e62a5802f00d614ac030856f0f9e378c3fa80790f42039c2068f51058101e6035849109161214247807881cf152c017852b0ade1f3c6f187f500d201ac769800101ce39c47f98c38823b01ac242848f21ba3d4420c406180d2011c0358060813300cc1a4802f07b20dc403586bb05c21ae416c81971a1e337c7388543188e148c1d48cbb0ace34441128219145900ce0358033008e01a4041408980d62c9a043c7f31bc61f3c76e406186f60222019c033005e0f641b8806b184e30ac60f8527074e018476e87cf1bc639240008c1b1fee084c0df4061984e15346178b1716521a3c1c840338b4a175455d802f800a00cc0178061010e33b404c8c26810f1ef461083830bf2021c6784061805e00cc00280610c0233b2070c5490abe15846788cf5196a166c30281910f8102be66382d905ba158467a8997196901863de802f0f3e17ec01940518fb216ba017c03300c200bc2fd8ce2805f0184019802f000a014404c85fb185500be0308033005e0014028c5fb19e100be0308033005e149c03580510df202bc68d80370682149c35a86b7197e06442a88055205240043e787cd1a12378c06e8375087e394c77e8b23164a34742d38d6a815f1aec35b85670be2084c0e2805380aa3fda028c061006600bc293805106ea06f41ba856d00d60b6416e8cd100a6168c14c8c93197e2c34146845680a715a465f874b1a390146030803300a615440468de30aee1f5475d8051197102363e787f080a700bc2938dcf005e149c2b987d51d7601442fd8d0880a300bc293834f006e04743d08053204e0144784808d009e1c0c64a408d80d6)) (q (ReplayFast.packedGroup 6 0x237401e4295800a03ac14a8cbd195208642ab80551cca45fa14ac03d000a237c47681f90432326201ec5890f9500ce01785f7052a00cc1a482e105b2089400c848f0916111c35d86b90d6e15fc2c48523122e247448888ed0bbe00f21a4c48f0916111c00282e105a60b642fb85fd0c0208941048349196e32e46618cbf078e10b45e4434995de142419fc005195607e468b4033800a0b8416982d9193e32d401985f70bfa0894678820919de08640fc8aea8067001464f81d1184200d402a85fd19de14cc0fc819f0e7a03743d58032852b1a9c245848f04820bc414a802f08910bc635c86b70ac219e2171c0411bc63864035862103410b46034837885431ae416c86b705ba0a6c14c8561088109ae00286b905a61ad416e853d0542412a120c6b90d6e42f211bc2d905ba193c4cb421f87be366a0e4c2db05a209da0e3c9ff1402280a0e0d14914dd051e7b48da10d9d030e34d808e80630904077401986a2087c41e80c308a600641c1888b0dce224449f80c311160e0444c8865038e114c0e4858f07b245d200cc0191116185c0e383810c6618e44488899127e130c85288030f220b8c27240198c2e144428f888b003209ac018864a8033222c30b80c309ba0064018887708aa070443d4031838e030c2298381028e226444888650986126c85288030f2213941ec8030838313640c540c3803221842038819018608d442640c3911608cc37382370186214c42381c121fa0c5c3db87bf1b4a1c2c448885909360bbc85286c90672185c2d282a71eca215a11bc21f1079030e80c847701860cfa10fc4dd003237d20e4c4231115071e00c8860837f1a9437a419185da08b2061c3d90709009e19280c280430aac717401b864e372a00cc6eb043e1bac0c8801b11060e0400c81c702fa0e940df87b51b46201c00c81c10042009c06b8e8b039208dc49d88fd0d9e22ba11bc2371152415c4784237836a3da445241bf837e13920c8c0190036220c19f81c7114503d626181c281870aac79f40198dd61bc400c891907ce24dc41a88e512521db44a3402b867a077200cc84d0056030c00d8883069600641de83bf092a12dc25a85a5070206441d880f509c50066378802b046e114c06186eb0696006401380bf227e169400d8883128e0bc424d82f91fd611da11bc34900420f3c1c340f58f6e369407a88908323130c1f940f58d923f9417c889a8057006c441838101861bac1a588e1123e246c261849b05f2209c015889d227e169436488030f22126c0c884e48187006c44180f5082a08dc1c480f501850e262fe84268187243c4708019004e030c74e8826846f03d4375823681eb006c441838108220d2437580f507120e2c2298593075d03d600c802101ea109a1d7c3af0986236a213c1c10a3a144430186eb0ba5104600d81bf11050f3e1c485931e2d0eb619085df01963d9a1a7c005194a32742048cac846f243c47085ad1235040e38286c880c30b841d6401b820613bc376810309ea07040c081830206008401384eb01ae08dc6d9834f00c2006c67f83cf18b101860e0834919e2018467443ef800a081a0e0c1c106a3220c27b810283830fbc20884070382175437586f1067e1d7c191835102fa22b2211c453006221921f7c8610822101c0e085d507de21b220ac91307b6243a208c1c1037d103608d816885430a8413b4407870222621f9c4c112750fc62ea915c87df12648ae43e9863a1d7a0e0c34b038217ec2fa913e8383087c2fd81c0879314ac0208f328763114c0188350875f22d446187b111a90eb6002820887530bdc0fd815e874b130c26288ae8747001417082d304110e161a584b7017a0ef21c1c4b31fcd062619b818887031b8444543718bd6089a1b0c11108410d7e722833886bb0f6c2724351914200ac4a3434f913e00ac49c434d8f6a368c81a433f8936126449642f1906a0f7c49b42e390e60f7c40c42c1882e05a20e0c4b50381071e1a585c9038d0af62e3902c852f0c340b4426b8d6a054425c8db2847b090c1558239864a0a6211bc151043f20f40158890839f0c5c80741c9903620ac3678822838f12dc05e83c2838b1edc6d28f8083870f842724103820621920e0c34b1f2106de2698448829f0c9c730413d82fa04f20a3c631069a12c208ec14f219903868b48fc48147064c0ca82ca807312a41d88fe4805700e444184f7036e13c401588f3028e0472015c0a30056038443b41b581922fba0a3c4f919ed04762768db282070d24010801907d20e241c380f58b26020a051c8650146119408e40a3910600e60db84a9038a00e443688650f6e1cac6d2900b1fca02842d284a2807300ac01c87b70e56369480583af1fc900e60db84a9038900ae0e381b70386219417d84a90056008400c80270206028c01c81b50f6e070449a892510620e5480380a705e100e605180390206071c0db81c310ca0bec254893d124603d427287b70e56401c41640a38072040c0e381b703862194254834d0146051c10888030e121e4486680ff1bda24f40e0c0f509c9051e01c80a30c2e21dc2578fe68147219401c81c708d221da01cc03910ca0f9c2018103038e06dc0e18865095205640a486bd0d6212ec05180f509ca1ed43db872b1b4a43348058211028e3f92081c1b709520524358834b08fe12f405184e50f6a1edc3958da5219a) (ReplayFast.packedGroup 6 0xec01a81631fb500d616c848b02f60b7414c8005006a00e46428c8104aa319a01cc0050072016c7088c7504aa329202dc005195e095463f403985c20b641118cd518a6332c6588431042e041201ac00505ba0b4c13b82d9053200d466a8ccb196232142188293170900d601c803480771a341204039947a27740938a46806b320c3a98c968067006435d848b05ba123c2c687f709ee09047d8402f802600140ea808b000a329c66682d305ba077401782791a26095c582402f800a07746138ccd006632ec01782371a2900ce00281dd19da333417082d9197608dc68a86850fda159403d402f997600146538035199a1ae416c86b705ba04b42b48c8f05320a2433d868500ea344a009c033005e017401c8ced010e309c01d8065000a329c1bc8085188e004c65d81f719be15740318ec31fe100ee01d8c5d05c20b6465d8223042e254a01dcc5d010e309c24582d901be311c19e84f90316010c72a817a80730174019802f010e309c034806b18ba00e406f8379188d00e602e8033005e021c613806b18ba06f468883d905c20b64112807719760b442ab81290e8e386438b805b000a329c17082d30d6a311c103803b0122033c0fb8fcf00f237541ca80ad00722d42035c06b022d021e2fd8005197601cc0eb82e105b201ee11285091a2101760178087000a00cc02e807303ae00bc35a86b716462c9435483d9067a13e4075405d805e00cc169848500f606f402e806905a20cf427c818d010a01140b4405d85c20b64112800505a6306c0eb8c2b043217fc104805d15d5045e0348f3880f700bc01980872326122c247869d0d221aa48c4844700f61f3406e8e59022e330c6868cf510123d743bd8eaf18ca084c1418df9192d045e247848b088e045c247848b088e001403d87cf0f9a386406e818f193e32d437f8809187e3bbc62b418f9cb203743dd818f1972462c3928c8c831f00142168ee91cea013c64c83790dfe30e208bc00503ae3084612842d163903ae58f81411621021e19e84f91d1901ee39385750a9a330a03bc21d18a212442458485091e085c7e5405d800a30640fc8c2880ab001402a81fb195101560fc81f7189100be019800500ba329c67d8cdf005e07bc03b8c2701d61cfc02a8cba80ef0b841698005040e07bc6538539008232ec0cf873d00ee0b4467640779cb21e947988c5c80d70b8416c8f59044900be019805d19be0d040028ca70a72010467d80870d761ae424286b5091e00bc68285f51a2201ac2e9839f0e823d0c3bc877d0f021e643a181a104a201ec6898419081201da03dc69d0c8901de00c8251000a329c0c786bb0d721ad435b89150c962f545eb85231a26186c2a48bd30f821bc42eb8bb1046a0f8a035c0331a0a001465385390082302c35784850d6a1adc24785410b823f046898ed308121e047708b1b178a2f545eb874303e207d47c481a10ff6094c0778bd3063a0ad45cf405d810e001435d86b500ba000c66d80410a7217d467f854b00d63aac1e487cf073e174c2a08d0100ee0b8c19f8cf880d700140018cdb008207bc3d98e190f9e3aaa02ec087069601742fa806b022e010c0428cbf00ca0f14630406b80d6152c295800500f600bc1a78e070df6326203dc0050d721ad434e85410c861914201826f161231a2035c54b0a561aec17082d90d6a01ec1e48f5b073e1f3c3e68e191fe207bc2e9854106a2386c114806b18c6038c10e899a80d7010470c81a11bc601ac0c783410d6a1adc171861d17b62f3c2eb87c086a314ac02084910916121435a848f189a0b8c03b833f1885045e0028cab00f6312a02ec033010e0d2c00282e105b21adc0eb805d164a17d408b8cbe80bb14ac00282e105b217d41128afb043232ac615804100b90d2e0028c9d0a5a0d2c0fb8c3d19660d4460f803500b90d466598005193a14b402183591e5e31521a5c005193a14b41a58c1f006a0174659434b85c20b4c002834b040e327429680430bea338c6598ffb19ae01a4042434b85c20b642fa8ce31966089410c8b4e810f00cc00282e109220b4c24282090776021c66d8c9d19be338429981f916ae2bbc1d58c3d03ae3adc659835918a9021e2428491077600cc002834b06a6151c1c18381010e0d440014087870200141d38351195a021c65286a9178d0e0600282e105a608241c043838032121424883bb000a0b8416982090d761ae42a485230706329c67d81f9074e238a1c1c551196e0e9c486435380660d2c24284910776001417082d304121a741c183530aa232dc1d38b5703f232621c1c00505c20b4c10480330703329c67d81f9074e2d5a1a9c531000a0d4400183a7000a1ad42b98f330f9e00fc6f18c6906a609bc201864686a314c402081f91dad0d2e00286b51952343c020853906961a741a88e510f9e378c70c806b0342100c12886468697343c68c834b06a3154465e434b800a32a429c80410d6a394403b87cf1a0e0b8c19fc6a917b107ee0fd8c3683a32b3c5928afb028e2c62019c0330bee18042b1802f03a217f475a829585c20b64112800505a6082414a8aef067e07e42848cbc867f123c2428419000a32641a7821916ed0a5600282e105a6082419f8aee83a3001417082d305b207442fe822504120a5419f88df00790a5614a8005000632dc1a58cfc852b001414a8c1b183230a41a5c21903f2))))) (q (q (q (ReplayFast.packedGroup 6 0x45542d28199032e081c050826e803f06640cd86b706520b9200bc0c1109206640cb801722aa367c185830910ba215400f823305b220e40cb8837105e0a3441280291065007e16c8839032e23e447a828d11d600a447b40178182212442e8189061e065c2d28017003e171c2e4821d11f223bc17784a50d92201445b870b06720a9411c81d2843b005c00f8197046620dc414881d05de1294364821d100a1c2c19c82a5010a074a137c83921262232135c6b5221906262d285c70b9206244778233105106267ee819903360624172830904dd062635b80090312087447c82ef094a1b2445b88050b261c2c89690e2843b08cc41b881d05de12942c986c921c62014152904284330f843af8219043a17fc6a240c19092066400f819704d60bfc0a782071d0605f4060426b90ba212413582a5052d09ae1358159066e09be16c818c84d7066441c830922aa09ac1378839061245540cc8197040e02f414d85a5066220fc17182ef111909be1378814851b0bb414642e39f920a843b8892f12923694252911885430a847e442df894e449215ec4c31f3d0a6e0cc901485270c2c15e426f85260c2c2e3915483230bcc8034189862e0c4c47d41158336065c1818276805300a416c81888053215416f883905da005c014832d04de045437082e30322193c44a831721ea458a0c8c19b05360a940c8889485c712743b887730e5636943c8900b10f2028425f8c4509ca114c1ec90a71ada21a216fc839111a215487b8874852f0a5c42142d98dde221a150c76f1b46201c15042d3854e0b461778db70d8d0ace24d90a485432fbc5738f8a85332054149c293046a2122149c29310b90a5e871859310c50a5625c829685271bc444342399c6e438a09fc2b3027d030617f80170332065c01280c122a904fe00f802903360c9409f8238851b0a9c7f190828473066c11c426f83360cb409c86690545042e0a8810a827f04fc14d410b864a0c046de40e58bd61b72041c5631d5901166908d1f1a4a039469640399fba00e419381e305fa36f482d80451b3e06c4044822480c3461c3db405592ee0f6c4ba4045864e078c135403985fa0c9c03086f305fa0b74002827705c20c9c02280390445011617e82dd000a09dc13c86b90d6a1bc402a80450226190c8a5854103ba0a3202ac2fd0de20b74002827704f21ae435a80830216190c8a5854100aa075457b4083864e0bf437882dd000a09e417086b90d6a020c3219047030e0a442fa805504dd0a4611489450209020e19382fd0de20b74002827905c2452c2a080550522435c0ea8082852300140ee8af6851b015457b426f800a1ae404485f703aa22ca030c2e100c209ae2fa822484d3129c053912484b7174481d425783d616e212ac1b51be6087a0f8c4bf03e1094e1fe813108950906011801d003108de338866b009d085e2628d2e8407130c24b87051f0108063958da51b5507ee3958da5219a36c436341f98402080c17241f7873203620fac06d1bfd07c624b84e2801f4334007900a803300648a041d9803245c20e8c01920a506fe00c9144837b006484a41a1803241e20cfc01920d5063e00c910082c3006483b414d8032189a09ec019052104b600c9114825300643334117803217b2082c0191f0d040e00c8e7881d7006416f40cf803219b2057c01920c102b600c9016812300647c24089803240aa043c0190cc101ee00c8fb480f300642d9407780323f0a03ac0191f5501ae00c8df080c70064227405d80323a0202dc0190c75013e00c8522805b0064016403d9bfa14541ce400d801a189201dc49b0986040a01cc0491e95004e07b8ef48013004c004856d000a07640098005001215b40ea808a806b1c2c017c2a720f9002601780130d761ae400480350d4a2c8400c913b218100d635a86b9002600f401c80050d760b84169803b006a013c29d8209091e121420c80050d6a017402d814d19590176247848508321ad40a68cd280b72bbc0fc8d0719c23d7c68c404f8d721aec01a800505c20b4c16c85f7009e25142fe86f1041244c4044404f80321ae435d857b0a4500d600c913b006900ee009803b0b121ad435c803d007200ec29d85f7052900ee00c86bb0d7200ea01ec019000a1aec35c82d305ba09e48a5869904d600ee01d87cb0a4615842bf8349015d00ee28c859680731a648254033800a00cc64d8cad04b231a2019ce5f04ae096c6364009805e00640048013006600e416e82d905361a3417881390ac21aec17086b90d6e17dc11288630a4616240e840398076019c245848f1caa005400b8143088e00f4045403380ce001416984850d6a1adc16e848f0d4a13dc13581bf08ea09e4210804501ee1934150813c8013004c24582d905ba123c00487f7053200ec76884508013004c16c82dd00120a6401d4009891e122c225837d05c20b4c00280130066081c0048065010a0114300848f090a106c24584911bba001416e82d304ee0b6414e86b5077a013c1b180391a86326201cc03905120a34661404f97062af45aa8b9b173e05845d14039991a319c77d8c8680130b64245817b091e112c16e8013053a0b8416c82230d6e07442c4801905c20b6411186bb0d721adc004857f0a4624744768147114d00d62c182688067122c16c82dd091e010c0458085003e013c034806700ca0a640bd80330892) (q (ReplayFast.packedGroup 6 0x16c4007c7d90845001e003800e8847001c3d34421800e3bb220dc0070f5110560f2813c88230cc40a985c90606078c8178f1520b60e8c05d80891b5a0a42203c3870ad24132030c061154d094e2348252879f172405e84a286e71724251406180c20dcc4b183cf1556126c53682ef046628cc54a84c107be08543da87bf100e1c2c2038409846a286a203c331048a0f8c5238aad062e1d7c19c86d70baa0a94153864f1f1e296a1f9c24902090f8e198905087a3176c36a855907a109160f183090662054c817905b215602241148291020e36b4122848f22550f767cc830504860abc7bf88ab009205841ebc10517590f5605e90a0879f0634030c061154d0f1e1ea87971ed10ea62608a9480c30ea4555837312c60f1c54a8fa3042a018450d43c987be0f845ee43a98dca2aac4b18a3307522ab21e3c17d13990ea624d83a885370f7c14d437386e6062a1a5c34b0d8d0efe00382f90646126c272875f0f6a1edc6d188071b4a06d480e916f0d9218142a9852f0b521f0a1d8cdc30f6d0ea61258a9486e71bc455443478bbe0f6c7b54345893600ec10c8f7c85730ae401c430187b6177c8ae42df84860ab484d425b83c6096a164c4dd0ec909660848dec81d3129c19182df1a66455a013c737101640745fe864f0242009a006c56906e5001e44486e1112e2224378885f0602130c164849d068e0d147d987b709ca1acc0a4876910060ec439987710a0e1414003850109fe140c1768317067213a48ab80e911121b9c44782110d92429c08f8259075200321d8c2c9060212740a48347068a1acc261847c86e737ac1b9806d1ac90ebe332865f009d0eb60f4813c87573c0c09e43a58cea03921c2c4c903f90b26164830087031ce41eb437d89b201ec0bd42c9859220ea05cc0b3017200b21afc53d0a76065a164c88905921b9c4474343896604dc0358fae85930e0416483850986126c3588453068e0d1427287b50f36052c420817d1112217c0a0859110890b2641d838106020d7c24d8347068a1acc2618e9905923df42ea84e30f6a1e4c1be8817108205f442f8233046a21444258331004a37bc438886b018a0d0a1c1c4b307ea0e0a1c4c6eb03150e1643883df102d0d861fa84b30c7e0d821c0c38111110e0e22e841c87031b8444b4301860222021bec347068a052c2628e9886f30ff409881071ae10d8e3cb83d686bf223c373888886b30a9414f43539f160f2c5f74351886240721a7c50d073909be121892681cf09bc30b903322f216940738e4a8697185c36485a520650d26273804e86870d0c1a283dd07a50ca61778fc886031bbc44442e389b23dd2170c2fd1ce50b660b1911d0235025618281511fa612cc088904702fe05f416c830105c60cb4121863521220a8c1708e8d206e0254320862f009d0b8612182e106510c067e9817f02fa0b6418282430222411c17084b3065a05445f68e8d206e11c404a86410c5e013c19483010de90d0630b916e867f04140bd432f849628a2194c6730de90b3e8238111060a0a1c0ff8276812b0254196824304fe012c0ff813d059e10846df850d090e00b40f680d302f50c660b5830d82b2376a180d049022e167a178c3df15350b8e82382e3027a02dc16c817d0c690b8e16c9047060a090c08882e102fa05fc7e98151012a0cbc37a42d9a08e04441218305055a427c13b8005206e025416c813d1b7d0b865fd863f20cd0b6612182ad213e42bc01642cf84863dfc13f82ad1ead0ac60f182cf049208246dd804b00590a6e125847907590a6611c81919bc2064214bc4a501e90a361958f8e84eb36d40ad426f895e41bc10880ff100642e42bc42538b1e3eda10dca4b054e29c2020c0410435092e19083df0483177c3af4239893203d20fcc33d0071005e00b81f883a7005c0e94237802e08da0ecc01703b106fe00b81be8343005c0d0421d802e183a0b0c01702c1053600b814c827b005c09e412d802e04b2075c01701d5045e00b8116820b005c08240ad802e02b2048c0170121022600b8088810f005c043407b802e01ea03cc01700f101de00b807680eb005c03a406b802e01aa031c01700c5016e00b805a809f005c027402d802e00b210dce910a723c2a10cc5a52119005e14c81ef002d085624d821e83f312cc0358da683a7034c068802d027a443a0cdc591008f076c02381d4833309247c64197861a457a0a1c0150022050a0c4c317098643e2075c2af01d5060e00281f8827f136412940e586660392024c0150481008619280208027012400940c185ae0302094c5bd208902b681780ac812f054404b4115860a38aa085c97d094103ae195812881ab0b5413a40c185c203aa019c24b09f900a624d8a06804b078c889401f86be138a00bc8490332066c06080171fba007c19d826a803f0bfc8aa85a51fba007c0cc8197040e00a405e8115004a23e447488fb104223bc17a84a50d92200c3c8818301ea23d2012c18902163f7400f8025030605f478280d5027e074c019894083a7085410d8c508067144c2908645102a074c460803311fd074e0e9890311b200ce158803283133f7400f818302fa03544278189104a242c48289070642074a0c4c3190312252441b892b1286074e24c821883130c6440a886910fe22542528218822b00a40cc819705fe081c05e80251e0a0cf408a402985fe) (ReplayFast.packedGroup 6 0x3e485b813f025211241728569000a013c2e7820e8497078c834830905b1046e2e49096807b046c01e9069049613740c582c1004a0046008910508090b0626c817b05ae444a08dc24b09ba00f4834818b0262046c148c04d07a9092e26e803d018641a405e84b7031613640a883f5203e042407a81f708a6117c22e84170012124c1cc806b0522193c21e824b061e0c5c190817b020a2dc2125c4c304961b5c24d880f0f2211dc1ef8bce8523054426c84b7025211441b4806d02f60b5416b84bb009e173c81d41f782a213740c584d9096e0fd409480bd203e41a408480f50186447c171856903ee1bd2094cfbb025107de1fa814d159103d609b817300f601746b140c3a0d202f40c585d1011e03d400882c101860a440fb8419094611d20fbc517218a07dc6ec441989b21062061c08f0ba2136406186850833425c22542c1a0d2062c07a808f0ba202f40988e09041503d604786b520d212dc26c815107ea407c20b849307320e5c03d806b00b60da4171403d807a126424d8a8f09ba062c235803d0932126c54780f507ea13740c584d9061210ac26e818b09b211e4862815101ea12cc1fa86b5092600f424c83090916106486985150ad20e7417180b10581106620c911e88f3054407a84b309ba062c26c83f50d6a124c01e849902ee026c1ce81e71f76089406c806d05c6106622e8a76807b03d480f84b309ba062c1848151007a04e4098813702ea05cc03d805d0162027c24882e51ea613741fa841908ba3954238c3eb008911ae098813902a203d480f813700ba05d4184817300f602c404f849105ca0d7e7a9848a84970fd426c82e308a2114c327900e807b13740c584d9007a05ec198830f01ea0fd4261824b08be112c327846b0dad092e07a84dd0316136401e817b0662431412583f506be112c327916308d7203c3c8823908e110ae22f8e4308960e0e2e685bb075d092e5db824b16e10d7e261845309c61efc38584a9049628da01ec4dd031605dc07a83f509b210ac01e82dd05c6114424f84530c9e45cc22f8b7085bb12cc1fa830902a201b406c809b09261ae400280091d120d94048403da03e12cc1fa84d9061205440f180d301a2041403590b701fa0b74124835f0a1a145401e845f002e1a14225403d82a212cc1fa82dd092601ac33d90ff08a20e0c01e442b89ba062c0bb80f509660fd426c81510d6a124c04d839d03ce3eec11280d900da127c19740f581ea102624b8499150d0ed605b807a849b0fec87d844a81eb102426e818b084a03d419881e3049a04e43e38222849b1094126840901ea13740c58331094e1ed440384d902f612ac00a80b70507078c184815105b236ec10381690306120414186690c210a0e22884a1089503d625387b71b4a1ed440384c3076a11e418b916301ea11ac36c855305060bbc36482b3046614bc2cd860511ce10aa255c4dd031605dc261810503c612ac32790650da912ae1fe84d9027e1144250c4630941129e11c821f150912867ac8dca893f1144253844888131b9c126435f89b203441af8104880b328c08d424d89ba093437a43b588120ed414d84a11769093620284dd03160934197440589ba062c24f84ab096103d607a840489770fec27e44b188f21012255ca0509ba069c0c544a788a6193c0e741a789163d3c25c86b509b205440d3802306bf0ff47b141a7891612e426c81510b8e069c16b81e703ca0e743058649094e00b41af854520420df2253c0b7034a082a0d3c30902a2082410681a70162192428d839d0c15127e26e824d0de90d3e1ef849e849b078c19884d902a21ad425c848b094e09ac7a9824d00460ff4324834f092512a65c68ba7005f0ba401744578162115a253c30902a2078c195842f0b8e0a4c0cb85450c9112867c08bb888772f8455c8a91149e2a941f0843a88132f845b98b6316de10245b6449f87c22a1224aca3705362a62245c5c7032d12161198a3a88fb1edc6d28405046628e417786c70d92185c2d28f6512fd10161198a2481eb2f8423e80f5151e101452a447997c211e423ec233146111e607a8471950a092c51640f581ea1edc1198da51f0228e2197c32f14d111ae5c78b6506022e2a233c3df07c22f7a21dc1c509c910267c08ddf01e91016153862105a10f262f58404876b2e1c5b183c717110ece0e48f7904f90c2e21986eb00a1004600e8011023507be0a881e305b203e413540df9a6a037c6ac405188661ba4553896314da10244b1843300a207bc0c64291811e0a4c2a281e302a60cc413590110c1a0224094804e83df1b7c0128aad152a0a6c519405180a229b4204896280a306340c58a6d08ce0c5c261896308661b9c1e4846b0f6a201c36c85d50f721c743db878d0b8e065c0a8830b03de1ad435e843b0526078c6dd8331048a012c2a28291014208a480882e5049a03145f18649009e03b424c84030b3210041c983b50766461429880510ef910ee21d8b7c88d708e4544446788661b7c5564457816e00b212cc3f904b1113e2e685bb009d00d61748034801f14bc0074297a1a2378414b415f85e6057a0e1c2171b461ed42628499038511062d29096801f003c788443f893613946ef8f8888770a6c5f44437898a1c3410b443380c21bbc55444238bca1c842114431899a07f2217c6b91c6510b60d18d9e885719743d7841a884f))) (q (q (ReplayFast.packedGroup 6 0x136405b80bd007a0de47cc80f520d212dc18490cb01f205ec16b84171ac6058403883691cf616f41cb83c280e302dc834803d017a03e426e818b09b20de47cc80f502f60b5c6b181610612105c25b8207034601c4231844d08920ebc24685bd078501c6045807081f300f405b84dd03160de40bb80f900bb3e6483480bd06120544036805d087a172410740f989ba062c01e8379016e3e640bb84d9017a03d407c810da0d202f418481510362098c0c19091075e425c22840f987aa02de26e818b01f204b40e684d903ee00f41bc810d016e0b640b38419016200b4132848b0c5a062c26c817b05ae07441b481fe83a3062c26c817b05ae11343408d9e82cf073409684dd031600f41bc810d016202dc01684d903ee05440bb806d00ca1134224848f07f6059c245863d03a219ec2b0838d040a068c4fd42058cf615840eb820483a3090c33b81d0840b19ec2b0838d13f5073609684dd031600f41bc810d016202dc01684d903ee0b640b180f9061211d41b381cd218a05ec16a820504cb068c580420584ee0b0c03f807083ff113c6cf41cd821a00f426e818b02a205dc0b3848b039a07fc132826a839b059c01e84dd025a122c31e862d01f21ad40c58379021a02c405b802d00ca05dc23a836702c60c240a881cd06fe171c86a83b30bf641740e882c303df19dc2b541cd871618f431686b50d9a15f486a81d082cf137437a812d89ba062c01e8379021a02dc26c81f705b204b42319085226504b607c803d03ee04340b3816309ba062c1bc80b1016e00b40968be109b20b640b58159039a01b42268f250c9e0cfc0f741cd81f20c2401e81f7021a059c0b184dd03160de405880b7005a04b45f084d905b20564862817b05aa07340d181b11ce208141b3844d0c9e0cfc16e420589ba062c26c82d9218a05ec18782d717c2432c016914d011601c41b48e7b040a0cfc3af864f0baa3e5c200420589ba0b740c541cd84fe1a7413b412da19618cc8b385cd0b76113c10283af06d209f4354844c821b04b408682950831043607c84dd025a062c26c81f7007a0de408682d9039a10ec1f741cd891638242e3820a835f0434184815100da0d9402e905b087a0244107412d81f213740c5803d0dce04b42318453229a11dc5f08251048a06bc2428a74835f11f4197412d861207340b4848109ba062c01e80f903ee1b9c26c8449089604b40d7433f885611aa096c06d0cca0cfc346840d025a428c16d8ecb08e23c3a0d7c4d9061205a4240844b0c9e2f841bc815902f60b5418781af08d60b720d7c309035e42d4345827e881b1a14348827a839b07342298463007a07dc07c84dd03161b9c26c8379021a0b640b58159081a2f84128832f229a11dc5f0847c839b13740c584d903ee00f486581cd02ee127c036844d0892199424781510d2211e416d908f03a111e6184815108f1127e26e818b007a0de408681cd02ee0c240a8805d08f3081c21ec00521750b760b581ef85ba376a0e6c03d021a07dc26e818b09b205ec16b8309082e10f40d08207034611c40e681ee88e317fc106446b8986374c253443d813e3e5c1cd83ae882f0b5c83d41f789ba062c01e8379026e05d40cb841703ee106626e86f4882f13740c5819702e600f41bc8309082e13740c5841908c6065c0b9813706aa11c220cc4dd0316065c01e8379026e05d40fb84190de910ee5f08695065d10ae18b83b488331374184803d0316065c1bc817502e6098420bc1690906099c0d7833e881b12146ed43b586422d9a1b0d0cb06ca0d8431b804f03ce42aa1b0c1af061209fc16d90aa867f081c16d91430391099e09b807b00ba027a130d0cb06f204dc0cb813906120544086816100ba027c248839b04c20b941319003041e04b478f86ad067e384a0fbc151052a0434245805d04ce09aa0cbc0b1076903e626e803d21da0d8437a405b89361264547403d82b213740c5816b007a07dc02d8ddb20d202f42428331049603e40cb440594c60a9c52741f780b641a405e803d09ba062c26c901f021207dc07a845f05b20fbe2428bbe87070f7c5e8435f89020ff4206433f8b02162c02741ef811601120cbc1e3061205441f7405b89ba016c37a819700b600f422f81ee832f137402d81970de90b7626c848505b30cc419f4197807a016c0cb81ef8876130454e419789ba062c25983f509b20c240cb81a7223e0b8c342841d02c636ec16e8ed502f5069e80f8309026204dc03d805d016208320cbc3f51f7a407c26c830902a217fc2fe812d1d9a04fc09b817502e601ec02e80b1040e01147bd818303963d4c356405b807a016c37384dd034e062a02dc05b08be00f455b405b897200f426e818b0612065c0b486e70916016c0d3c1a71411016e05880b700f612e435a84d902a20fd402d80970662372a0e6c367070e1a342264197897213740c5830902a2058c1af81970916379c202805b8d6a13641fa911f05c618ac24985690cf6016c862839b0399065e1af84dd03160c241c1819705b20cc40f7419789721ad426c815100460ff409f84930d0a0e742dd819685b313740c584d906be0c241c1801102f60b5c16c4383a23e0e0c721435f89ba062c1af86e7080b069c502435f89ba062c0ba8137026204e40a8901f00ba0d7c13543ef87de0b92094c1e302ee41a405e84b709b20c240a8824b07fa) (ReplayFast.packedGroup 6 0x996375801084c70c841a3426189320c02127c49906b90936138843c83e311540f8424b85b60b3a120c32505c10536174814c8433006c185420185f60802107c49b05de007a0c1c3e100e100460c18011040b2a141ef895c830700441ed83e1040a006c0c1420985de0d12103cf89142108160088a6707b629a20ddcb991f122d4a0d8ca6714e610fc5084011802206c45164011802206ec0d88175941628bc0ba8a38836300440d881ff845e08cc4a841bb8dbe06c400881bb145a2a44542822f0536263a0ddc1bb002206c482789528377004436f81bb036107de4b58231144506ee0dd8499060208bc51141bb845e285a0d8ca67036229cc53484c1087e004450841b194ce12645348a290dbe29d41908240835b08d450b4183933a08bc4c84175898210fa0b8c1610529059e0d685468203075477381da81f7117476640bb92da051c4b740b5828e257a00dc01100360246378896680cb06c4226401b8022060c0f184dd00ca17246eb83a32076006c05d832703c60bfc73f80b5030e0fcc172401b80ca00440c181e309ba05d40fb85c920760c9c17f82091bae02ec19e8e7f016a00e40c38171074604140aa90b70dd6448c881801b0baa3704044813f1b92114c04883df16610246563810080cb00440c180651fba078c17f8327085e053c048833d003617d42fd85f70112375c0b38fb913f5024619e817d218a04e404880fa80cb00440c1801b040e060c008833d00723f740f182ff03fe08148908e35049e143c2fa85f71bae082474180650375081e0088183040e006a07dc1e305fe03ea103c01102fa0bfc0c181e3040a17d407d42058022053c0c141ff864e078c17f82e50bea0e8a080c4770f6e1cac08083e914bd07de372801083df143c6e341cd940e28244dc829713f902460e6809083a311dc38f80ec839b19dc14f41b187f619ea0d7c1191d65069e1b281ee834715a4869419993e2065e14d89e480670fec019418380221b940ba8495156d02d605d80b482ef04cc0cc40b5816a02f40bb40338cde00ca07dcdd701f60822032c06503b505560aa8e0c82ef061c19d837c82eb1bc40084171891e184c17241678b1244220a6c2f505e62afa094c35b025104ee6f090d0825b0f7c5d7409f85de027a095c4b5037d04a6260839507b60f4a08dcbab02562b5a086c4d7074904065c98bf702022b3207dc04b1d0d03e61f08436802300444c1403d9b020a246c34011807a00444b340f7898a05c201ec03d00231b8400840f58b3a441a061c21b14bd02de09d8133005900f626e818b002229c426b803d01ca1a5201ec01114e20cd411986db1b9628da008c0110dce00f44b3409f862e1ed484487be812f0a9c4aa4011802200f44ad404d855e09ba008c03d12d613740c584190022407c1fa8463007a013489b84d91f7a025c327911f027e111c0cb834302e605d41b282670736163c0d3814d0b4a17d46f786ad054a027c18b8fbf135a26bc180899e813f269c4d483b513320f6c1204097898644dc04b9163101e1e4403884e4812f130c4d389a113520c746e9835c802300f426e896b0022062a038cef112b9004626c841908c60c2403880110cd243141968fbd027204fc792806d08ae0d7c14190c6802301c401e895912d21064231804d226e004404b858f02820f6404f831709861dbc3b888071b4a1b6410c9118813f10640a083d9027e0c5c26184d905de00f4026913702a20ce415286ad0c2e3d4c85287fb100e1b642ea86030b86192c1268175030607544a7409780e200f44ac8317098625a420c804d226e193c36b880b101e36943c8911909ca16941ec868d0c060e8c3328463012e03ec0ba809e812f180c1d184d9061205ec16b820d012e110c1c3401180e21064231801100e200f44ac8317098625a420c804d226e193c33286d71016203c6d28791223213942d283d90d1a180c1d184d9061205dc04f82db0c2208341fe8096813f0c240a882e52122078c2f84071807a106405b809f00e102de01e8419016e027e348868d20e2253a038c46300e205d42318071032e04fc26c830904c205a42408483088e0d841334071827e1364184817b089a3e5c03882d706ce115c0b4809f02c1004609f84d9061205440bb8173089a01c4225806d091e0fec22b824f02d20b940f18010816f0de4231830902ee05cc226807100da115c0d7816880e31204793405d84860a8a026c4dd031602f40269069058203dc14880f4809b137402e80c309ba062c05b804d00da1374834807100ba0f3c0128dfd0022199487040b7809a137402e818b00da1374834807109b2043400480b701f237f42b4911e821b136403690690612043407c901f02122eac88f82d91d3e18242e791231d1103e607c9068821b05dc83480bd096e0c240a8845d06ea00441de81e304961244706404d89ba062c26e906900e2017405e830909b2046c0268129083204341af868f08a104a626c82e306be112208dc4dd20d201c402e80bd06121064086801109b2078c107811b0b9e16f41d78450821b117c17140f98252004205bc15108ea104c035c39900d501c60b9818a80bb41a426e818b2062041c0bb805d01f201c202ed069020e0172038c4dd031613640b9817707aa043420c403d89ba062c01e8379016e40c4834807101f3023c70483d480e3137437a84dd0316)) (q (ReplayFast.packedGroup 6 0xbec01d86c70146003a17bca7303cb1bc455a41e188aa2a92079c3210d66078417b849d029231147be917300761ed43db87bf0bb2196c2d580ef0e56028c0f280f302b90c4621984bf228e3e944b4430f8a5e109a076c30701d90c0e3738a38860312fc1d4412f825e36fa175c45301cd03b631f90ea809b03b40268a3685bb290c14d8a4e83ff010c75041d395260a6c55240ed809a03b204bcb5d1f4e2b12030cb611f4e2b2a026c04d0dce25a451c86e115720a6c54d404d812e1af426e86e103fe28944a98a3b009a018416e87b71b4a0acc30b81d3209d0b76261849b0472406427281f1145a114c1ec8a31012a039c4de41ff8466255416e87b71b4a0acc30b81fe85bb137435e804d00c207c44b0863903ff074c0ff40978dc2025c513895714c60a6c52b40978dc2025c4a98a3b05ba1ed4403872f05c3086482742dd92a6126c10f8a2e85a3130c18882ef09363efc83e82d103fa14bc3b787730b36201c3c89163043e181432c8422812f0a240ff849b04321cbc40588111b4a1c2c1198097129d0b2e0f982ca8543172c095425d854e09720cac7352069064e0c9819501dd0a7632d8a5e84d30bec17c89ba814f0ad4146405780ae1bcc14e4057853a015c16e80a70dde29c2053c0a70dde2a32053c6ef140a0b8417582a1062e078c4b3830113da297c0bf89d1014e09a4849821b0b4a10b2180c31703c643f480685d5018a436454c42a1940a0bbc25281e32162297c84591190b4a0a842168a4a85d71b8c55b42e18dd22ad216ec2dd145a25741198a6685bb0a7416e8959145229a437183c714e90a5614a8a7483f70bec0fd42dd853a1bbc16e409785de1b24363907d0b4a185c7b2809685bb28dc076c23312cd015e14e805701da299a02bc2dd14221ba402b42dd8dde0b5e50f823512cd07d60fa836a858308c44a542b1845e287a14ec29d0de22aba14eca8b14de2abc14e82c114ba0b5c37386e115622acc54b84cd05620b744f5833105de12940f18311054e00bc169862103fa1dbc30b8a9f0baa201c114872f12ca03440698aa704d2005c4e742dd85620a8617782a705410b5e1608a5d155e29bc5458a1d05621b9c5588f891b5200ba162c2eb22d50b0614e8aaf0582066c50142c1955e0a743708ab313d642c44f58aaf053a1b845598a8b143a0b043738ab085833e243fd90ad056a280a14ecaaf15160a7451a42b1949202944b2429d8dc22acc4b283c7152d0a56514814714d10a4627c8d88851308cc4b541f583ea159c1134279944603844ea40a984f202a405389ba84f3252c055895081e303c4003426f9556093e55c84cb14c1093624d911883cb1acc19091730ed6194432b81e481630cb4184815303c602c20e9c30302a60cb415782431efe3c0c13c9091211e093404381d284170ab48644209866a088a102c1e904c5079637e841a83a7105475f413d84860ab484f813d1d35066e15a819b03a640341d68f1c816302c421785c301120892058c1e3065a0c240a88dbb074602c4172822301a60ac20d6c7b50f6e201c6d2872f131a3e244d141a5841a082c16d81e5034a04f414e41838e5e2b6201bc4bf09822faa008c0370022299c00d80ed92ba08d450a4011806e08143728037152200440be84c3003600dc50a895d1f42271a008c6e5006e2a4401b801b0dd6004410984c310ce278c5478a15077e257201bc183006d015e53489590eda29ca01bc01b006e1b7c37086e5058213044af81ad14d100de02b803701da130421f8235036325a409cc6e712cd00de02b8037003613745078a230622287c4f985910dce28840a0845308c60fac10440578036015c14a81b102531b9c53840578522006c02b817d04de130414440579422285c0be82d6806f0a4424c8011021a04e401b805701da130412787bf0e1604a411a896a82530bac57c822d0c9e0d62076c23512bd015e09c801b066212644a88a23142e08e435984c315f20e543da87bf0c9e1e4c385812907da1e6c1628359045900de14890c5018a0044086801b084a0b744ac8a7514d20a54508823901520e543da87b70f72201c3c9878d0e3a0f4c1e8877701da00dc02b8e2c85bb0a44008810d003605f413784c105ae0a26375828885af130412787b70e5625444dd90d10dd6288215ec6e7153109be24c8a9d057a09ba094c4d902f61144062812882eb17d40df40f581ea05d41ce42958982130c5dd429185220a544f0801b129a08d44ec42958dca0a444f884c3003625344ec82950dd627ba167c43f140d0a460088291098a0f2436f801b03060b0650f843f15690a46148900885471b9c55c42918de21bac00d84c5052225ac55c8a23052b0f8421f42918036131424c8a1f030610fc4b4825515350a2624c84e5087e1edc89789d284cb17a41134263865639ca0fbcf19179505d60f58224819b0abc79440cb846e0392008c011145a006c008895d04622852008c18304ca004400d8174802300443788011019605f400d80cd0982093c3da8da3100e1b3c7b486e5033225ea066c49913ca07dc18f80cd01ed07de24c843704622b42065c01b04ca00440fb82630196264c4d880e112e1098e50b89c901c22a6a0fbc6e50506098c0fb4283942e08c44af427d93de3e244ec426784ce0e72138c64102261d42137c9c91f8a285a135ca231f462a72133c5a105c9) (ReplayFast.packedGroup 6 0x1094894846f0822093c08082a5026a1bd4072833b20aa19fc6f28549217e09fc0e58183071e077453c83df12b504b609689a483bb36046ca8d2b1b1e1e8c7284183884a44a41ec83e708ee1efc3858a6516b641f45d041358dbe171487581bf0cfa09b42bf856b0c06075c1bb81f482033e640de8161060a00644fa86cd00ea15fc30183e70201017e02c817309ba063411e82510042016426e818d067a1bac17e833702e6006c212846f08220cc4502813503ba12fc2129129158e138c54c87b704a2008411282db00be0f7c4b886cb0621017e21284bf22522b1c27187b709ba11bc6b38d97007a360402f823b030627020eec0d30662054c2f485f70442416c080832f011104d6128802100b2034c26e818d067a28141f386010201016602c825100421374095c17d060a0cc40a98f1b17da089c06fc5eb0bd217d409586f480b30944010841100360cc426e818d0dca0cf406f817b08fe122409a805904863a6a02cc425097e13740c686eb03ba44a419e846f0cfa2a6450283df00b107768948ac709c61edc6d2872b12e20c7405083c10b4a3f941884059884a35646c38d671b32016421c8d9303ea36042c987491b2904d612880210662037c0bd848908fe13740c6833d05fa10441f385ff0c0217ec7d6878f05b628148318135035202fc1e1413583ba0d5413b40df803612fc212912909ba06343758ac709c61edc6d2833d04a2008417e846f08220cc41a0813500163c6c0a1897d1532393c05f827b0c2e07dc1ef80de83ef25c41088968826b006c25f842522522b1c27187b71b4a13740c682fd08de09440108331064a090c09a8f6d03ee17bc7818d230c2e25c41088311862226521a0c01b097e109489484dd031a1bac19e82fd08de0944010841106620f641f385fb1f5a1e3c16d8a050016050c72780bf1caa09ec691861712e245dc4d5418f9f32063a0e6c1cd129d091e1568f1c84130b6c104411785b6091c08b8224856f2604397898a80170adc17e82430016403411381e919420eaa192c1431e363db200dc01b0615060e3958fa70d962d8200dc18302fa006c147431da01645b44ca428f92ce287c54c8fa313a101960328448818f2a2406389cc849f0b0c147418783d2358a0c1c251004213740288011031a013619883791f3204145d6837c80430134378802082df2a0c2658a528177258455182151525008602680bb068a003c0c18341004103e63da87b71b463cb4395816f207a224c4ea8ab9024a048c00340218556090c19284250dd627b40c387b5055203e401081ed82ba0c7207cc05b12ce03e454641879b463cb483f896a8307003c1a280bb009a0d0426e81830f6a1fec0f6818681d303a44f341ed897e1bac15482fb07b227b4127849b09c6259c2338453093640c450f82f90695060e6d1880703da060c4f843418dca0132178c2f112d10c7617d83d9097e138c55a82eb13a10bee25f84e509362ad2154c1f1097e109489484e309362a8a0f6d035042e255a010d0310dca0aac12182fd02a2411c0888e9301663a14002824103da145476f8020841f29442658a74833329542658a9081d329642658aa4818f286c0708aaa81770c2c0cc804d001e0d1437280110dd603a4063820f12b62b5c08d8111017625ca063c6eb018e126c0f940c7898a34bc6d187b50e6e369400886eb00361374063821f08a60aa41fa8ad70ece2f3c1a08b5881d30d1437280e9016a25aa074c6eb0dca03a437884c51a5e368c3da831c833301341a2800f0dca06644a642a98222061a078c2fb098a1f6c7c984e31bc203c2107c9af028e26d20f9ca9b028e2ae2074c49b092e03a40a38bf882bb126c24e89d2824f126c24b8aa281d3126c24b8be480630c5417784c50296126c358845503e2083c7c987b50f6e049c0918da505520acc12687610c3207cc01840ab815603a2078c05901e205721a2c2dd06890d1e12a8a2e868b003c51b8a290dce28e424d89db145e449c4a943438936125c5bd404da012003e007804d05bb1bc451b404d801e0134514400f801e013416e86e5147d0cfe7d18a4285bb003c16e8954867700347149048866b06f4147432f8b0e4132193c4bf093613943db872b13a243445464321835644e20ddd00b1fca0284220400f801e1b940dd431d843e2a62160c64116be02fa0ddc04d14e21b84007413b8f6a1edc4038da50e5e06ec5cb400f801e013409d42bd82e636fa09dc13b14ea256414d8a6882771bc409d4283858226ea09dc17d13a1047e3978a50801f0134007811f02761bac4ac413b823e0a6c3758a74823f047c09d828312d504ee24e829b043e2a4409d8ab8823f127415e896b0642177c7b4880b101e1cac6d2879112d20bec36382fb0982127408f8f7d0ebe258417bc45307b2039a15ec49d04620a6c10f87b7144629d455c85c921020adc504400f809a003c54e82bd05070a0c048895885070bdc14b81d3951a03ce3788a66801f013400786eb0dce2eda007ca9d073e003c0798219050505263788a9881e7114c22a895f1536074c53c809787ce039a007c321093a3df48b985d90bba03cc10c895f0986127427187b71b4a1cac0ac8fa5012e0bec3638605001d03ce24e83211efa17742ec91730ca205244d780f3001d05262618fa5001e2ee43788bf0801f130c24e84e30f6e36947be86b30292)))) (q (q (ReplayFast.packedGroup 6 0x12202cc09503190126198818d1f32092c02f8222806f130c01b4019800a411c69b8011086612fc02d80030c720944010833121e645445af801904123eb41f88038808b0af4082403d9582004427181f1228e2a1c4e580e1143100e601c8a2280530044063400584a200841988153005200140f1842d0b6e02b2002c0050022000c12880210de2014425f802903361b8403886e700b613943da88070096016401c872f046a255a01cca91087e2ae2014c00304a2008437884dd005200ae122818c80531bc44a789f3046a27e200ec9f3059e27f2002c0030dce0944010833102a600142c882bb005200240578305096e3e6401c8085003a034c132906321ae019c0ea82db05b206ac015827b0912058c36240398576076a015c62904e600aa014c2510042001400182bb0b22066c37886e707ce00a4039807f010202bc026830b0072185c31b86290112180c2d2807704ca03140688e390342028402280610079011626e81c1228e11541268ddf017500f625f804505e207446b3803d1345011624d87051cb900e602483d7003100a615d8594800b02bc18282510042104400180050b0a1a9c2fb869901aa198a002c2510042000c0578079009a3e6402286a90d3a1a4401c82510042013418584bf000601e437386e109ba00a40e384e3000a033a01cc3310116103c87383e702f609941138487065e41b4044400584a200840018f99096e0c1420880c10166037c57680d3007207642e080050106180a06fc3e713f5030618281691a46041c082404584a20084057800300f203047cc841100be013418584bf0dce1b8419884dd0052071c2718045019f04ac3da40c19f32104402f84b7009a0cc4045840f04460f9c0bd82db044e122408a85f50781011606080451e360452060c3e70bf611b41148d2305b60452057c0030de2260a054c0c10449020e198815301a2034c110819e80f3090c1988153060a0f745f680ea80c31a241bd856a80bf0c1406880d302c20cd202ed14b0cc50166507872f1445012e08f8a748083115453d403981a2034c00c81d9057606e2015cdfb0205006e14e8ab68017099418281008007000c12180590036109412880210662054c26e800b048a0c1404a817d17da44a4746826303d204f401580d302f205cc0b08071073a017423b87b71b4a00e437a8a71015e01040d980ce808309fc30b82b3140d00e636f8171227a45841b7402b860a054c198824317da00ac1b886f4805712e411385e902e9002e00184dd031a044c26e818d067a000c121801b084a0944010805f00163a6a001c0590036109412880210662054c26e804b00c2000c122817d0966411c746810b005603440bc8e8f1d6e06a401c80e515c241541ce821d217e075a01cc6f517f617f40eb402b84ca3594015400389ba000c0c6402b8dea19f45fd876300f1000e030804b0806016400d842504a2008419884dd0dca1bac19e867d00721d8c09a817300e236fc17d81050f6e06a4140878d1b4a00ac0018617153201044e38211151d010605480410eed0186025805904a2008419884dd00be09140be90470586092c11190130f06454202fc4dd031a016437286eb0399012e02c801b084a094401084dd08de44a402f8a0500c2091418280df01a2034c0bc817302c201c402586df01ca41546f2808304fe06a4067ce8f0341020e19881168097034c0688245084a1bd433e81711d1e010c02581d7084a180404180ce81bf0dc413284252252137423783310dea19f425c80df025e01c46cc8d670872364c0fa8593209901c61a78070825f17fc2fd81bf03d608a206fc4b904ca0c14122833102a63c6c4be810b17da05c40df85f520c5033e6cc8d670872364a030c98300bf016400d8251004205f437286eb067a0aa401c8a9900be01844ae81ad12d5018615487b70e560c9c030402b8c020fac040802a80bf0f7c038405980b2037c04a824300361094128802109ba063419e805f1d3605cc005405f80b2037c097809504860944010841100361094198815309ba0bf419e88ab00be033c089c1730479017e17e824304a200840c18009048207a4016811300be17bc6b640cf88e60f9c067802d07323eb42fa9074819f090c781862f019d060e1f38fa9215244d46b6412b900e0ada06fc05904a2008400d842509ba037c0c1818d1f32411c09581050ab636fa0c1c3310dca0cf433e8763026a05cc6df8105022609c40d480890392089209ac2fd04ca040611182db0642030206fc05904a2008419884dd01be05f4823812b1d1a0b0c05980d30496063a06fc4dd031a016425782510042104400d842506620bf4372833d0cfa45643b1810101a60414089827100be037c6b680431f522c8206fc42509ba11cc09a85fd01bd04d6128802101121bac30185a508a60cf417e84bf044a0b6c33180290c2e138c3da87b7100e1cac6d282b70d860182080c67d0ec60cf41288021019e2c8206fc57d0691033e11382230bea02240f482c10945017e1f38a7e80b30944010805901a6034400d842509ba0cc40a9817300be0c147cc816102fa04140de80fd17da123406f8101027a017409a81830dea033c2e0913e83071b7c2e290eb1ade180a09ac3e716410406128802100b20cc406980d100be3e6426e817d02a60c140de8bed01be04140b9816101fa0ffc25b81790036) (q (ReplayFast.packedGroup 6 0x84067823315321bc45da40cf842e1cdc6d2829b019e3e0452140cf80aa07ca066c0551476015418f82171b461ed40668bf9042a2f9a066c055092e001c54e40b5816602d44a940c780aa2a4451d81c312d5030602a89f0817702d4059c05512d502be02a8a3a815308d450640558dc202a2022c05507c20112054c0af0dca259c53880a907c61a52057c6e5015b0b5c53840ab846a287a054c6e52011028e1588a36813f28847d18a9a812b01dc1f383c08117000c4aa406b8b1e0f9c129846904b20e1c03480b91c9601ac6b64085852a278201cc2f50071020e37889ec80f329ac01e8a7280eb28cc5148a3b003a289a013c7b50f6e1efc403870b00f2009c53a89d500ea2ae2013c14d1ed227245348027153501e63df870b0f6e053451489bd1476009c51c4075862601c2039c5d5031101c617987b721ca1efa033c2e904b90186038805680b7016c02b402184a2008202fc4d1077d01761ec84e500a71edc3958da5037607ea024c4c5086e0efa00fc4c3003d01161ef8ade807300e47c4403d838a07c200fc317003d00a61f080288057202c39b87b70056138a01cc5ad0ff600ec018cda3100e00ae1a88bfc805306442724027a0be08b200ec72f0e6200ba00cc4d701ca17ac30185870031002e11a8af2800f0f7c06480f6800b055c1024003800613740c5800504a207e40104005800a001c36f86e10015006e1038a6680170044180801b143d001e0058005004e1b9c0158fd3000e2a4413c8ab8800f001400580270dce00ac7e98029003a114c001803102960abc121825100420cac02d801115ca100c35983231e5a03e439487fb09ca00e413486c90e9a163c029864f028a40747b781250852048c405880f0ed2028c1d08007138d00e65478a211f8a274a00ec003000a002c01386e700563f4c018805b04a21bc42018039003900c64f189ef13b203844db402b804e1b9c37880050022000c0188453007a00ac1378049008a05bc02e8a2314c606547c4405d8b1e050426583db14ad00ae01589f12186277a01ec01113d22a245568aab00c229b2018c005004e1b9c02d801100062b9401c84e313e22ab41a68a62804f0014008800315ca287c02f801b951a2ad421f83e112cd002e00586e1000a00441288021001617ac20480032252006c0138a7115c63e52013c005002244a437580728037004418084092252138c3db8da50dbe00aa005c0050022000c128801b0de2002c4f88a75155a288c55280310545002e128802100361bc4002801100062b9420484dd0072114c0e0800b007a054418286e7228e009c1958243055e0b7c5f68f2d01d61ed43fd805d09ca093435683d9080e1d32013c01100160124013806194360b1452d403d800600140088409003600e4005825100421bc426e81c115ca01841958243055e1b9c79680290f6a00f2030c0110016012401389cd143602ac52d403984a2008437880050022000c57284e30f6a1edc4038da50dce00ac1918f93203a048432780cd008a00e404f826e80370014008800315ca10241288021042644a403380610252138c3da8da3003627c455683151f2a3e4c81a80c50242298c1238a088037001412880210426000c008912900ce01840948409062e27b400d8f7d201e1f6c6b08f92803700440248499201e006c5544061800a004489482510042084c00186eb00cd01461f38a82804f1154074400b93ce11544f44005800a137400186f10315001626e800303161b9400280ed0016114c00189ed156a287c55b849b05f2014453f8aa907ce0d2c2658da5004e297a028c0ed156a126c00189ed095e0fd40288da503f61b1c4e8861702221072028c4c510161cdc3db8f8b17de13941e58a98800b002c1288021225229fc1f380050bd6135c71e866b0ce201dc81c86030b0e08da002c005024e000c4f68051156d001653f83e704a2008418390eb0b8a0014316808904ae436c03a400b89ba000c0c586e509ba000c005818a803b057455c8a751126275418a80f0801701e400e80ed0016094401082430556018424d815d15721cec14340618556090c128802105fa131427187b50f6e42b46d28ab9144645bc36586171d262752005c00b00c225ac7ce8a9c80f3000c4f6401d80be0074001900900e7000c128802104261b94033c12713da2b940a584e3156e1edc35983231b4a3df48078f930fb6154c55a8a1f05f200ec36380a30b5214bc30284210fbe17941e68e99086a2aa200ec05f024e000c128802100ce1b9408689ed0296131400e84e31f261edc3df8da50e1629c455a8a1f14be1ac41778329049a0a141654067800627b455b806186462a647ce896680bf000c02cc4dd071101464b382551531002e191800a809300440cc8a88808b083c536403994aa283c7c48a60805709f44f1401d862a0c6c528401986661b6c33580a880170c6c53140058a16143415040038006001412880210572137401540058006001415d86e700161bc400e4005800a000c37884dd00b2000c378800b0022014425f86e700b61b8426e8071031a00e42728019027500760088051097e01c400e400b80061bc400286390016260c088841e8017000c35482510042000c002863900920a0402280490006094401086f1000a0cc40a984dd031a0c14879800b05b6416a024c2510042001400184dd0de2) (ReplayFast.packedGroup 6 0x14417540218036009c01080cd006200d410c802a806b12742298007084a44a455a84af00a607b2018c96705322a32015c007051d009e00d8017004e1bc4015400f801e086417f83b1188900ae179849d001e2ad406684c30076138c2d287b70e56057c05089671bae3e9450f402980aa2ae2013c0170de2008600389d0803f001c4e9401d800e252a00dc6eb002f001c4c14011800e00c2005c0070051002656b825f1755001e007801b000600240038a3f00160094054400b805600dc0018009149a126c0038a3f0036003c0088a4106160f8411a915d15f228342ea865b21fa28f2003c03700060024526849b0056006c0be89dd0646001c52140098056006c007800b0012005c24d801d004a007c1ef800f0426295c43782a705a1007e26184e5046a1efc01a8a0e803b00ac004801709360ba4005800300361374008830b003a00f40388a5914aa0f8411c915d0f6e17546d289f70d9216442d281412222180a00bc03705e2002401584c3001600dc530802f0ede201c7c1864f0036007417482a703fa17543b987911b4610cc11f83170d66003c272847708f6049c22980ef03be2a6c0da89ef0662446c88f4009803600241ef814914d1002600b82f5093600dc01584c30036003c27287b71b4a1b1c7c08617004208642198011004e00240be86f1003d002625b815114e229ac4f08bab1b4e13640048109021e374416c839900f5009e24d84c309ca1ed4359800f0426052c19180070326017c50b40218f6a201c00b849b001600ac00d800f04260154397804b02fa277c19180070041005e01b8a73006e0792005c02b0036003c01380170072126c02283df153201244f2819b0015012619b82c8808b0c5c00791650ebe08d4022864f0baa029c50f4039806e006c11a8a20802f006c00b86f10056009c02d817d0072007e24d8a1f110a012200bc01b002e0f7c5344017804e284442d801b006e007c219805b05ea126c01584c3001e084c272805f0f6e27846d290c50d8e3e0406980d114e2185c00b8a6a803f006c03a83e107be074c0a48037003e29c40358a6480eb016c24d80270056006c03a86f1143e22140be8049809227b203ac02700b600ac00d800f0426216c5088a7100be27840cd89f880b700dc015800f14e605f44f7873b140d009e007832b006e00ac26181e3004a02c402d806109ca1ed46fb80270106278201cc3df153100de01c86e7001e006c12d80ab006d00e601b802b0006004418580390dce01c6525801d14bd00e6015803700361b9c01c4045846a27ca01cc317001e2a3424c83e1046a1d7c50f85d521f900de37581288057006c0078055005600e401280448057015401589f10632015454884990036004401b83e109ca1efc385802b13e2000c527800f005e298c0588045846a288a01cc055061a00ae26e816b03161bc40664027862e003c19580450ebe17546e5401f800601e451f401b92ce1bc44b38959027225a400d89630022257c063849b00aa25ac045800f12c2080c7c0862108a6256c3fd82d30b1e368c403895702820d4c00f401b92ce01544b589590116003c00e89570036007e4a6819b129d006e4b3813912d2256424d805512d6007c4a8801b12c200ac6d28f89018e257200fc95900aa25ac045801d12ae003c00f80b11299007e02a896b011600744ab90b1001d006e02a896b011600744ab831705d2003c24b8455003e073c7be82a50c9e1754146400f8072006c007802714660044038817d137a1bac51c90f71462046c51540718072009c51482e100e1009e01c82dd003600e4007805500ea26f45178953146e127410f86e7004d01d600d84250072003c02a84dd012228ec5178953145228dc03a83df05d20cb43738a390936085457c915d0f6e413c4bf864f0baa36941848591056a1b240a085a508d2069430180bd07d5024601c8a310036003c01c803d060628da038c953007300e4038809105360522048c09100e300e405780710072006c00789590362257c4a585df031101c600d817d007201c4057c29b046629a2038c071015e02d405e85c90946256a05ac03912b2257c130895c815f2544117895880e305f400d4059843209aa01cc055007203343788a748073016402a801b001e02bc01c89d521ee2a94257849b062601c455b80b5155a00dc62282f709c902d600d800f05ea094402a83f50402117c3b88fbd080a0ce2057c05515721b9c55b40598072006c007802980b2015400889d5152225ac01b802880b3015424e8499158500e600d8055051205640b580551bb500c602a89d48037006c4ed801b0062065c00d80c08063253400dc01b1c8d00ae262802a8037016400d895300620c8c51c849b000e28ba018c01b015d008617a86b3098a052c3da87b7100e00c40c98da50db21b5c01d86c70cae19442cd861f0845006e02c8021098a006c18580110176085c6d187b5019e01ac01c81471536126c11984370de204b201cc0550706139424d8ab88037016401080b5019e00e400d806b0462284a00dc2170e6e36940e18a8f04661bc400d4039816a033c00180590042255401c80c780d6256a01cc0c712d2257401c8950819f03340a38a98819b015455b40b5a0121bc44b381c3016a051c54683cf179902d606383cf14fd008602c80b5019a00841a183468043016405a80cd0536))) (q (q (ReplayFast.packedGroup 6 0x340188065006a0074051808480770034038800a801b00840328185008e01b401e90c5005e00d401d800b001a00641db83970be2018a01ec021009600f41b9800a8097006c010806d009500f6005802100ca061403a801f010201fc01b801d094600f42d2848d07320df403d802d05aa03f407f80790506047455a4079806e00744de811d16fd01d6010801f010201940c2833106fa061c005404b808e003a00cc027008e0064025400586560012015c02b012900a62c481668047008c014400d803a0032039c06d1d8100ee01d8f9a80e30f3c010406f885a007a002c30504160ab41218005213e02da036c593003d01ae5e0806d177901a6040807f005900667ee801880cf356c2058d3e80c7011c3014061803a2a6202ec2a5174a10c202cc07f00e5014e78e918f053d01461458ba8807f351c69e8d591aba356c01f83a70aa2453a003c06f000d013e03480068097381400340498522001a01ecde9000d00ee2308006806f1ba400340358dc6001a018c17f000d00be2788006805712b40034029800e02dc025402789da001a00ec6ef000d006e27b8006802f089402e8222800f007401386f1007a019c028804f002e00a40358031007a00d4005839f006e0124003802b0076006c031802e80a301443b2404b87fa06da020d0991365005e0358065007a005c03090e8802f1bd40328071007a005c029804a802f002c0c685c9003e0c2405e80170081004e02c8012809300740be803d004a0122037c4ad06ad01b60738bb280b30164249406b808e0074372803d00d601b4010404984660122023c047004101b600f8233207e0122035c03d00161724033406987ca119412c8387001e01a404080b9005a392c04d818680cb1bcc0284063899a0c5c3b78771100e1cac6d28f830db2194c2a985d704223f947b8830e80bf00c43778ab680af0b346ba4041841a079c15a80870081015604980d9001a035a00fc01f0dde2812026cbb701922b6a023c3e70015010e176827480830cb40d24039813603d2009c2670925003e1c88020801b01d400684d509b6011a006c0390026172401083e706620034007817f1a4e020c7d481ff02f5003e01083e7002600e4006800f00ea011a007c0e50bfa101a006c03900ea004c1db83b90b9217042e2802107ce054c0068077001e124c1fb846f066205fc69380831bd605ec0ff8ef700d5003627b857d0bd2054c37a8e8d001a124c0358227008604141fc846e807301d400983b7077217042e285b500420f9c0a984d9019600647cd84610de900662e0803900ed004e01083e700260064026817d008201b40a78d26809b004c00c802107ce0cc402684d500aa015c0bd80d300ba372c27b81ff1f51015e198808300de1f1c7148dee80ab05fc026c0130032003402340198026008400c8a050b2601d402a8025096e013415f816502fe08ac1b686f480ab004c0108019140a0f9c2c9807506ca0d9c0c684ad08c202641dd8399005a02fc03d813f0822017c0d7867a80330d941f38018808f01e437a40419c52436c6f5400d89b600340724013940a00841f38593207e180c2f4808b0026011c020833d00a9010626c846102e60192009c4d90042164c1f3833102f604dc09880b9002611841c34039801e445a009c01d0052001c009803915ae015c020404789b20344023807b020a017c03283fd08c2114400e800703de018c70a8eb2811700841f385930c06009c2f4859307ce13dc826408392fa050c05f405580aa0afa03cc6bd005101d60c0802680e70e3c01040718336007a035c38b0041018600e800b007a0184024825b00cf08d40254061807a08cc00e40218e46008202fc4d908ba03ec5d581a305c501760368e2880b7292c5508621156900a600e8029000e002c375803d006a00ec11a82330096012404782930c2e0674033875b005d016604e82e480af43dc0154055800e0072029c22f0091014637880268007000c22d404f800627aa025c003143901260018a34808b000c22c404180062fca01ec00314dd00ee0018a488073000c5c84037800621f201ac00314b900c60018ab28057000c4e7402980062ac2013c003155d00860018a7c803f000c501401d8006259200dc003152d005e2e1910a80230e040b6400f8d721aec027400b8006015a003c0a50007000c003801b001e002c19f8a0c801f005c0058219097e001c008801d001e114c22a808b148a0a5c0158a40803b002c00b86eb1499006e005808a800f002c00389be80230154527800b8036009c010800b0052004400e801f006210cc01a84af023608043db821514f100d6018821921ee00d2018d0f70986114c018802b006b28647d18a928063130c229802b084a1374020858f0de23b0403981c0805712bc24e805d01cd007e0088027003600840058029003a43dc261849d08a6258407384af00b900764b4801d0432027a00ec96908a610948a38a8104a6163c1f3838700d2027c7148ec08023002c010801b004e007c00e8011000e2712008c4530b1e001c4e483df002100a600580210036009c2298029005600c414c8a770b1e03cc03081408063006c005802708a60084014802b12b6163c378806102822562015ca8f053225a2014c0071296274c4e389c507c2163c008c1410de2270a005c01b004e01540058011005202cc02c805503c2) (ReplayFast.packedGroup 4 0xbc010800d002a008c1b28018801b0cac0018005005a07a411285f50002024c02380070015001600d802100da007c0238081001d000601d8265000200bc00c4001800a000c000800a800b009c248848d007600f42f385f5001a01945b5801b005e00dc010806d006a007400f8047000a0cac806805705b607a4009804f0c8e00cc04485470052003c0e580b700a5000e00d802100da007c023836700b10006010806d0076003400f804f175a00942468393007a17d42ea80610062006c0328047001e0e1c251808100d20d6c77c804b037a03f40908445000200fc0018011003a27b2008c4cf002100fe01a801d0081000e00f802100da0754030803700ca00d400e80c9009a2ba4569805c80030034018803b004201b400f804f00ca00f42fa84a31df2011c00d800f073e175421281cb00920004030801d12ce03244f6400180360084036801d0002355c6a48d5f00ce0142000c01b0aee1f3c3e687d31bc603747018001008a3552000c01b004201b4023852b007e000c72d8d391a82000403e40498036008403680491a9635346a78d3b011a354a024c02100da011c02d8d7d00920f146c1405b806a00740718041808225e2025c02100da00dc032801d057e030c323805b1afe35446c583c51b0900f6113803a80330064005403b8076)) (q (ReplayFast.packedGroup 3 0x74002805506e60082002c001000a036c0008005001a024c004800f07f6002c010806d008e001c01585f5034d003e0138001000a00340b98093001201945b5801b005e008424984490d720d94015800a801b000c06c40098006026c06c40058002000c006809b001200140164009804e0034248848d0726007c1958001018a000c00d803700ca00840368035008e00540118177026609241ad836501fe112c1058e9b00c2380401c864f0cde0a94018839f00ee046403184a30806175411080a102aa0b9c0078011012e056c0358b950e5a010c3ae8008802300d400e8acc80130b1c004400f899a0d8c36a400d8036) (ReplayFast.packedGroup 2 0x8401a805f0016000c00382ef00020c2c032801d12ce08d41198a1f146e01cc2e4800503c6175452f806f04360e12003c037003a2ad2002c1e30002006c010806d008e0cac00b83868007019400e8a7080030004032801d0159000600580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26447 : (runProg 6 (evenMask 217) (s26447,get4 s26447 0) p26447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h60 h64 h72 h76 h80 h83 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1128,Z1128⟩,⟨Z2133,Z5890,Z2133,Z2133⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z183,(R (R Z4103 u12 12) u76 76),Z183,Z183⟩,⟨Z1359,(R (R (R Z5019 u12 12) u36 36) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3050⟩,⟨⟨Z478,Z4452,Z478,Z478⟩,⟨(R u93 Z1529 93),(R (R Z5337 u20 20) u60 60),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z6620,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3327⟩,⟨⟨(R u80 Z813 80),(R (R Z4787 u20 20) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1862,(R Z5585 u60 60),Z1862,Z1862⟩,⟨Z2662,(R Z7605 u83 83),Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1190,(R (R Z4964 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z2187 u98 98),Z5996,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2965⟩,⟨⟨Z247,(R Z4180 u60 60),Z247,Z247⟩,⟨(R Z1411 u83 83),(R (R (R Z5039 u12 12) u60 60) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2335 45),Z6369,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3093⟩,⟨⟨Z512,(R Z4592 u103 103),Z512,Z512⟩,⟨(R u29 Z1568 29),(R (R (R Z5379 u20 20) u36 36) u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩,⟨⟨(R Z907 u20 20),(R Z4838 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1927,(R (R Z5669 u36 36) u60 60),Z1927,Z1927⟩,(R u113 Z2726 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4055 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1278,(R (R Z4982 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2225,Z6072,Z2225,Z2225⟩,Z2992⟩,⟨⟨(R Z295 u72 72),(R Z4278 u20 20),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1463 u76 76),Z5158,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2384 45),(R Z6440 u83 83),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3176⟩,⟨⟨(R Z561 u76 76),(R Z4698 u60 60),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5407 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z7051,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨(R Z957 u20 20),(R (R Z4909 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,(R u120 Z2772 120),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4080 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1336,(R (R Z5000 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2273,Z6156,Z2273,Z2273⟩,Z3029⟩,⟨⟨(R u24 Z359 24),(R Z4332 u36 36),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1497 93),(R Z5287 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),(R Z6552 u98 98),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z696,(R (R (R Z4744 u12 12) u72 72) u76 76),Z696,Z696⟩,⟨(R Z1788 u36 36),(R Z5506 u60 60),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2603 113),Z7207,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3582⟩,⟨⟨(R u29 Z1044 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2045,Z5800,Z2045,Z2045⟩,(R Z2808 u56 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4951 u12 12) u20 20) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,Z5926,Z2150,Z2150⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4111 u12 12) u60 60) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1368,(R (R Z5023 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z6260,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3081⟩,⟨⟨Z492,(R Z4503 u60 60),Z492,Z492⟩,⟨(R u93 Z1534 93),(R Z5345 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6640,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4797 u20 20) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1866 u98 98),(R Z5600 u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2667 120),Z7706,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2193,Z6012,Z2193,Z2193⟩,Z2976⟩,⟨⟨Z263,(R Z4224 u103 103),Z263,Z263⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5044 u12 12) u60 60) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2339 45),Z6384,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z534 u12 12),(R Z4612 u60 60),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z5387 u20 20) u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨Z923,(R (R Z4851 u72 72) u103 103),Z923,Z923⟩,⟨Z1937,(R Z5690 u60 60),Z1937,Z1937⟩,Z2743,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4062 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,Z2996⟩,⟨⟨Z309,(R Z4288 u20 20),Z309,Z309⟩,⟨(R u29 Z1475 29),(R Z5184 u60 60),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),Z6504,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4730,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5415 u20 20) u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z7101 u83 83),Z2575,Z2575⟩,Z3501⟩,⟨⟨Z962,(R (R (R Z4913 u12 12) u76 76) u103 103),Z962,Z962⟩,⟨Z1984,(R (R Z5762 u36 36) u103 103),Z1984,Z1984⟩,(R u120 Z2776 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4086 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1345,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1345,Z1345⟩,⟨Z2282,Z6180,Z2282,Z2282⟩,Z3035⟩,⟨⟨(R u24 Z369 24),Z4370,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1501 29),(R Z5311 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6572,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z722,(R (R (R Z4749 u12 12) u72 72) u76 76),Z722,Z722⟩,⟨Z1811,(R Z5522 u36 36),Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z7493 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩,⟨⟨(R u93 Z1082 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u120 Z2073 120),(R (R Z5825 u60 60) u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z2820 120),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z5956,Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4116 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1376,(R (R Z5028 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u109 Z2325 109),Z6276,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3085 128)⟩,⟨⟨Z504,(R (R Z4558 u36 36) u103 103),Z504,Z504⟩,⟨(R u29 Z1554 29),(R (R Z5363 u20 20) u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4805 u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1870 u98 98),(R Z5644 u60 60),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2672 120),(R Z7746 u98 98),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1204 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2199,Z6032,Z2199,Z2199⟩,Z2984⟩,⟨⟨Z281,(R Z4253 u20 20),Z281,Z281⟩,⟨Z1444,(R (R Z5049 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 Z2361 109),(R Z6408 u83 83),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z551,(R Z4624 u103 103),Z551,Z551⟩,⟨(R u93 Z1593 93),(R (R (R Z5394 u20 20) u60 60) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6951,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3456⟩,⟨⟨Z927,(R (R Z4901 u60 60) u72 72),Z927,Z927⟩,⟨Z1945,(R Z5710 u36 36),Z1945,Z1945⟩,(R Z2757 u56 56),Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4067 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,(R (R Z4991 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2241,(R Z6120 u83 83),Z2241,Z2241⟩,Z3011⟩,⟨⟨Z340,(R (R Z4304 u20 20) u60 60),Z340,Z340⟩,⟨(R u93 Z1486 93),(R Z5214 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6520,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3228⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1730,Z5429,Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z7125,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3531⟩,⟨⟨Z1035,(R (R (R Z4918 u12 12) u60 60) u76 76),Z1035,Z1035⟩,⟨Z1998,(R (R Z5767 u36 36) u103 103),Z1998,Z1998⟩,Z2780,Z3795⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1350,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1350,Z1350⟩,⟨(R Z2292 u76 76),Z6200,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3042⟩,⟨⟨(R u1 Z408 1),(R Z4392 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R Z5318 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6588,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z4765 u60 60) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,(R Z5539 u60 60),Z1815,Z1815⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7539,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3615⟩,⟨⟨(R u24 Z1096 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z2089 45),(R (R Z5835 u60 60) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2839 u103 103),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1155 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2183 u98 98),Z5976,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2952⟩,⟨⟨(R u65 Z232 65),(R (R Z4120 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1407 u83 83),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2331 45),(R Z6352 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z508 u76 76),(R (R Z4580 u36 36) u60 60),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z5374 u20 20) u36 36) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4815 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z7801,Z2681,Z2681⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4050 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z4977 u12 12) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2209,(R Z6052 u83 83),Z2209,Z2209⟩,Z2988⟩,⟨⟨Z291,(R Z4270 u20 20),Z291,Z291⟩,⟨Z1452,(R (R Z5056 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u109 Z2365 109),(R Z6424 u83 83),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z557,(R Z4644 u103 103),Z557,Z557⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5400 u20 20) u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7040 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3464⟩,⟨⟨Z932,(R (R (R Z4905 u12 12) u20 20) u76 76),Z932,Z932⟩,⟨Z1970,(R Z5730 u103 103),Z1970,Z1970⟩,Z2768,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4076 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1323,(R (R Z4995 u12 12) u76 76),Z1323,Z1323⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z6140,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,Z3017⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4310 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),(R Z5255 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z6538 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z671,(R (R (R Z4740 u12 12) u72 72) u76 76),Z671,Z671⟩,⟨(R Z1736 u36 36),(R (R Z5465 u36 36) u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),Z7145,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3559⟩,⟨⟨(R Z1039 u83 83),(R (R Z4922 u12 12) u76 76),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2030,(R (R Z5786 u36 36) u60 60),Z2030,Z2030⟩,Z2802,Z3813⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4098 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1355,(R (R (R (R Z5013 u12 12) u36 36) u76 76) u103 103),Z1355,Z1355⟩,⟨(R u45 Z2299 45),Z6216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3046⟩,⟨⟨(R u65 Z440 65),Z4414,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1509 29),(R Z5329 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6604,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3318⟩,⟨⟨(R u80 Z759 80),(R (R Z4781 u60 60) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1852,(R (R Z5548 u36 36) u60 60),Z1852,Z1852⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7543,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3632⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2116 109),Z5852,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 Z2872 120),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1139,Z1139⟩,⟨Z2136,(R Z5902 u83 83),Z2136,Z2136⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4104 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1360,(R (R (R Z5020 u12 12) u36 36) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6244 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩,⟨⟨(R Z481 u12 12),Z4466,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5339 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2500 49),Z6624,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3328⟩,⟨⟨(R u80 Z819 80),(R (R Z4788 u20 20) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1863,(R Z5588 u36 36),Z1863,Z1863⟩,⟨Z2663,(R Z7689 u98 98),Z2663,Z2663⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z4965 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z2188 u98 98),Z6000,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R Z2967 u60 60)⟩,⟨⟨Z256,Z4184,Z256,Z256⟩,⟨(R Z1412 u83 83),(R (R Z5040 u12 12) u76 76),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2336 45),Z6371,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3094⟩,⟨⟨Z525,Z4596,Z525,Z525⟩,⟨(R u29 Z1569 29),(R (R Z5380 u20 20) u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩,⟨⟨Z920,(R Z4847 u72 72),Z920,Z920⟩,⟨Z1930,(R Z5670 u36 36),Z1930,Z1930⟩,Z2731,Z3726⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,Z6074,Z2229,Z2229⟩,Z2993⟩,⟨⟨(R Z296 u72 72),(R Z4280 u20 20),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1464 u76 76),Z5164,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2385 45),(R Z6444 u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z562 u76 76),Z4702,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5409 u20 20) u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z7087,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩,⟨⟨(R Z958 u20 20),(R (R Z4910 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1975 u98 98),(R (R Z5753 u36 36) u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u120 Z2773 120),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4082 u12 12) u36 36) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R (R Z5001 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2276,Z6160,Z2276,Z2276⟩,Z3031⟩,⟨⟨(R u24 Z363 24),Z4334,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1498 93),Z5298,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6556 u98 98),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1789 u36 36),Z5510,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2604 113),Z7312,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3585⟩,⟨⟨(R u93 Z1070 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5804 u60 60),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R Z2809 u56 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1144 u88 88),(R (R Z4952 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,Z5930,Z2151,Z2151⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z4112 u12 12) u60 60) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1369,(R (R Z5024 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6264,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3082⟩,⟨⟨Z495,Z4510,Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z5347 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6644,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4798 u20 20) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1867 u98 98),Z5623,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2668,Z7720,Z2668,Z2668⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u72 72) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R (R Z4969 u12 12) u36 36) u76 76),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2194,Z6016,Z2194,Z2194⟩,Z2978⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨Z1440,(R (R Z5045 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3098⟩,⟨⟨(R Z536 u12 12),Z4614,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),(R Z5388 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6856,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨Z924,(R (R Z4866 u36 36) u72 72),Z924,Z924⟩,⟨Z1940,(R Z5699 u60 60),Z1940,Z1940⟩,Z2752,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4063 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4988 u12 12) u60 60) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,Z2997⟩,⟨⟨Z310,(R Z4292 u20 20),Z310,Z310⟩,⟨(R u29 Z1483 29),(R Z5190 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6508,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3183⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5416 u20 20) u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7118 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3503⟩,⟨⟨Z1029,(R (R Z4914 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1987,(R (R Z5763 u36 36) u103 103),Z1987,Z1987⟩,Z2777,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4087 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R (R Z5005 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2285,(R Z6184 u83 83),Z2285,Z2285⟩,Z3037⟩,⟨⟨(R u24 Z372 24),Z4374,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1502 29),(R Z5313 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2468 80),Z6576,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z724,(R (R (R Z4750 u12 12) u72 72) u76 76),Z724,Z724⟩,⟨(R Z1812 u103 103),Z5526,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2626 u83 83),Z7514,(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3596⟩,⟨⟨(R u93 Z1083 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5827 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 Z2822 120),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3946,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R (R Z4956 u12 12) u36 36) u76 76),Z1148,Z1148⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4117 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z6280,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3086⟩,⟨⟨Z505,(R (R Z4560 u36 36) u103 103),Z505,Z505⟩,⟨(R u29 Z1555 29),(R Z5366 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4810 u60 60) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1871,(R Z5651 u60 60),Z1871,Z1871⟩,⟨(R u120 Z2673 120),Z7769,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4038 u60 60) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1209 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2203,Z6036,Z2203,Z2203⟩,Z2985⟩,⟨⟨Z282,(R Z4254 u20 20),Z282,Z282⟩,⟨Z1446,(R (R Z5050 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u109 Z2362 109),(R (R Z6412 u83 83) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z554,(R Z4628 u103 103),Z554,Z554⟩,⟨(R u93 Z1594 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z6960 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3458⟩,⟨⟨Z929,(R (R Z4902 u60 60) u72 72),Z929,Z929⟩,⟨Z1946,Z5724,Z1946,Z1946⟩,(R u120 Z2762 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4068 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1316,(R (R (R Z4992 u12 12) u36 36) u76 76),Z1316,Z1316⟩,⟨Z2242,Z6128,Z2242,Z2242⟩,Z3012⟩,⟨⟨Z343,(R Z4305 u20 20),Z343,Z343⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3229⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1733 u36 36),Z5443,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2586 49),Z7126,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3545⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z4919 u12 12) u76 76),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1999,(R (R Z5771 u36 36) u60 60),Z1999,Z1999⟩,Z2785,Z3797⟩⟩,⟨⟨⟨Z141,(R (R (R Z4092 u12 12) u76 76) u103 103),Z141,Z141⟩,⟨Z1351,(R (R Z5010 u12 12) u76 76),Z1351,Z1351⟩,⟨(R Z2293 u76 76),Z6204,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3043⟩,⟨⟨(R u1 Z414 1),Z4396,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1506 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 Z2478 128),Z6592,(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u80 Z755 80),(R Z4767 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1817 u103 103),Z5540,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7540,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3618⟩,⟨⟨(R u24 Z1099 24),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2107,(R Z5844 u60 60),Z2107,Z2107⟩,(R u120 Z2867 120),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1156 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2184 u98 98),(R Z5980 u83 83),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z2953⟩,⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1408 u83 83),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2332 45),Z6360,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z509 u76 76),(R Z4584 u36 36),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5375 u20 20) u36 36),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6692,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4816 u36 36) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1917 109),(R Z5663 u36 36),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2682 49),Z3704⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4051 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R Z4978 u12 12) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z2212,Z6060,Z2212,Z2212⟩,Z2989⟩,⟨⟨Z292,(R (R Z4273 u20 20) u36 36),Z292,Z292⟩,⟨Z1454,Z5097,Z1454,Z1454⟩,⟨Z2381,(R Z6428 u83 83),Z2381,Z2381⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z558,(R Z4648 u103 103),Z558,Z558⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5401 u20 20),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2549 113),Z7042,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3465⟩,⟨⟨Z933,(R (R Z4906 u12 12) u76 76),Z933,Z933⟩,⟨(R Z1971 u98 98),(R Z5731 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2769,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4077 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,(R (R Z4996 u12 12) u76 76),Z1327,Z1327⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6144,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,Z3018⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4312 u20 20),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),(R Z5265 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R Z6540 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z4741 u12 12) u36 36) u72 72) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1765,(R Z5471 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z7152,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3564⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z4923 u12 12) u76 76),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z2032,(R Z5788 u36 36),Z2032,Z2032⟩,Z2804,Z3816⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4100 u12 12) u76 76),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1356,(R (R (R Z5014 u12 12) u36 36) u76 76),Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z6220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3047⟩,⟨⟨(R u65 Z446 65),Z4418,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1510 29),(R (R Z5330 u20 20) u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩,⟨⟨Z776,(R Z4783 u72 72),Z776,Z776⟩,⟨Z1853,Z5570,Z1853,Z1853⟩,⟨(R u120 Z2659 120),Z7544,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3633⟩,⟨⟨(R u24 Z1111 24),(R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2121 109),(R Z5866 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R u120 Z2874 120) 128),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,(R (R (R (R Z4949 u12 12) u20 20) u60 60) u76 76),Z1140,Z1140⟩,⟨Z2145,Z5910,Z2145,Z2145⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4109 u12 12) u60 60) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1363,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1363,Z1363⟩,⟨(R u109 Z2316 109),Z6252,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z483 u12 12),Z4478,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1532 93),(R (R Z5342 u20 20) u36 36),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2502 49),Z6632,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3331⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4789 u20 20) u36 36) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1864,Z5592,Z1864,Z1864⟩,⟨(R u120 Z2665 120),(R Z7694 u98 98),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z4966 u12 12) u76 76),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,(R Z2970 u60 60)⟩,⟨⟨Z261,Z4200,Z261,Z261⟩,⟨Z1413,(R (R Z5041 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6376,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3095 128)⟩,⟨⟨Z530,Z4602,Z530,Z530⟩,⟨(R u93 Z1580 93),(R (R Z5381 u20 20) u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6740,Z2522,Z2522⟩,Z3422⟩,⟨⟨Z921,(R (R Z4849 u36 36) u72 72),Z921,Z921⟩,⟨Z1934,(R Z5682 u103 103),Z1934,Z1934⟩,Z2734,Z3729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4059 u12 12) u20 20) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z6076,Z2235,Z2235⟩,Z2994⟩,⟨⟨Z300,(R (R Z4281 u20 20) u103 103),Z300,Z300⟩,⟨(R u29 Z1471 29),(R Z5170 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z6496 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z563 u76 76),Z4708,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7099 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4911 u12 12) u36 36) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1976 u98 98),(R Z5754 u36 36),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u120 Z2774 120),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4084 u12 12) u36 36) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,(R (R (R Z5002 u12 12) u36 36) u76 76),Z1342,Z1342⟩,⟨Z2279,Z6164,Z2279,Z2279⟩,Z3033⟩,⟨⟨(R u24 Z365 24),(R Z4360 u60 60),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1499 93),Z5302,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6560 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z7318,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3586⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2067,(R Z5821 u103 103),Z2067,Z2067⟩,(R Z2810 u56 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1145 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,Z5942,Z2152,Z2152⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4114 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1370,(R (R (R Z5026 u12 12) u60 60) u76 76),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6268,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3083 128)⟩,⟨⟨Z502,(R Z4554 u36 36),Z502,Z502⟩,⟨(R u93 Z1536 93),(R (R Z5353 u20 20) u36 36),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6648,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3341⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4801 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1868 u98 98),(R (R Z5629 u60 60) u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2669,(R Z7733 u98 98),Z2669,Z2669⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4024 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1200 u83 83),(R (R Z4970 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2197,Z6020,Z2197,Z2197⟩,Z2979⟩,⟨⟨Z268,(R Z4244 u60 60),Z268,Z268⟩,⟨Z1441,(R (R Z5046 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3102⟩,⟨⟨Z538,Z4616,Z538,Z538⟩,⟨(R u93 Z1591 93),(R Z5389 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6893,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3454⟩,⟨⟨Z925,(R Z4874 u72 72),Z925,Z925⟩,⟨Z1941,Z5701,Z1941,Z1941⟩,Z2754,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4064 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,Z2998⟩,⟨⟨Z320,(R Z4293 u20 20),Z320,Z320⟩,⟨(R u93 Z1484 93),(R Z5191 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6512,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5417 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z7121,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3505⟩,⟨⟨Z1030,(R (R Z4915 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1993,(R (R (R Z5765 u36 36) u60 60) u103 103),Z1993,Z1993⟩,Z2778,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4088 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,(R (R Z5006 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2290 u76 76),Z6192,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3038⟩,⟨⟨(R Z375 u16 16),(R Z4382 u36 36),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5316 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6580,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z746 u16 16),(R Z4754 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1813 u103 103),Z5533,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R Z7523 u98 98),Z2628,Z2628⟩,Z3613⟩,⟨⟨Z1091,(R (R (R Z4934 u12 12) u60 60) u76 76),Z1091,Z1091⟩,⟨Z2083,(R (R Z5829 u60 60) u103 103),Z2083,Z2083⟩,Z2828,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1153 24),(R (R Z4957 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,Z2942⟩,⟨⟨(R u65 Z226 65),(R (R Z4118 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1396,Z1396⟩,⟨Z2329,Z6284,Z2329,Z2329⟩,Z3087⟩,⟨⟨(R Z506 u76 76),(R Z4562 u36 36),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z5370 u20 20) u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1873 45),Z5652,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2674,Z7797,Z2674,Z2674⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4040 u60 60) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1215 24),(R (R Z4974 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2205,Z6040,Z2205,Z2205⟩,Z2986⟩,⟨⟨Z283,(R Z4256 u20 20),Z283,Z283⟩,⟨Z1448,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1448,Z1448⟩,⟨(R u109 Z2363 109),(R Z6416 u83 83),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z555,(R Z4632 u103 103),Z555,Z555⟩,⟨(R u93 Z1595 93),(R Z5397 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z7009,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩,⟨⟨Z930,(R Z4903 u72 72),Z930,Z930⟩,⟨Z1948,(R Z5725 u103 103),Z1948,Z1948⟩,(R u120 Z2763 120),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4070 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,(R (R Z4993 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2243,(R Z6132 u98 98),Z2243,Z2243⟩,Z3015⟩,⟨⟨(R Z347 u72 72),(R Z4308 u20 20),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1489 93),(R Z5225 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u36 36),(R Z5444 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2587 49),(R Z7130 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z4920 u12 12) u76 76),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z2001,(R Z5772 u36 36),Z2001,Z2001⟩,Z2787,Z3799⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4094 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1353,(R (R Z5011 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2294 u76 76),Z6208,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3044⟩,⟨⟨(R u1 Z415 1),Z4402,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1507 29),(R Z5320 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2479 80),Z6596,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u128 Z3313 128)⟩,⟨⟨(R u80 Z756 80),(R Z4775 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1849,(R (R Z5543 u36 36) u103 103),Z1849,Z1849⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7541,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3619⟩,⟨⟨(R u24 Z1106 24),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z2110 109),(R Z5850 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 (R u120 Z2868 120) 128),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u20 20) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),(R (R Z4961 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,Z2956⟩,⟨⟨(R u65 Z239 65),(R Z4152 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z6364 u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3091 128)⟩,⟨⟨Z510,(R Z4586 u36 36),Z510,Z510⟩,⟨(R u29 Z1566 29),(R (R Z5376 u20 20) u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3395⟩,⟨⟨Z883,(R (R Z4818 u72 72) u103 103),Z883,Z883⟩,⟨(R Z1920 u103 103),(R (R Z5664 u36 36) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2719 113),Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4052 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R Z4979 u12 12) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2223,(R Z6064 u98 98),Z2223,Z2223⟩,Z2990⟩,⟨⟨Z293,(R (R Z4276 u20 20) u36 36),Z293,Z293⟩,⟨Z1457,(R Z5128 u36 36),Z1457,Z1457⟩,⟨Z2382,(R Z6432 u83 83),Z2382,Z2382⟩,Z3158⟩,⟨⟨(R Z559 u76 76),Z4656,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5402 u20 20),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2550 113),Z7046,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨Z934,(R (R Z4907 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1972 u98 98),Z5737,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2770,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4078 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,(R (R Z4997 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2270,Z6148,Z2270,Z2270⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4314,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),(R (R Z5269 u36 36) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6544 u98 98),Z2435,Z2435⟩,Z3263⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4742 u12 12) u72 72) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1783,(R Z5486 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2591 49),Z7153,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩,⟨⟨(R Z1041 u88 88),(R (R Z4924 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2034,(R Z5790 u103 103),Z2034,Z2034⟩,Z2805,Z3818⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R (R Z4101 u12 12) u76 76),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1357,(R (R (R Z5016 u12 12) u36 36) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2312 45),Z6224,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3048⟩,⟨⟨Z455,Z4420,Z455,Z455⟩,⟨(R u93 Z1527 93),(R Z5331 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6612,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3323⟩,⟨⟨(R u80 Z806 80),(R (R Z4784 u20 20) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1854,(R Z5574 u60 60),Z1854,Z1854⟩,⟨(R u120 Z2660 120),(R Z7580 u83 83),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3635⟩,⟨⟨Z1120,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1120,Z1120⟩,⟨(R u109 Z2122 109),(R Z5867 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 (R u120 Z2877 120) 128),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4950 u12 12) u20 20) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,(R Z5914 u98 98),Z2146,Z2146⟩,(R u49 Z2901 49)⟩,⟨⟨(R Z190 u72 72),(R (R (R Z4110 u12 12) u60 60) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1364,(R (R Z5022 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u109 Z2318 109),(R Z6256 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3080⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨(R u93 Z1533 93),(R Z5343 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2504 49),Z6636,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3335⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4791 u20 20) u72 72) u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1865 u98 98),Z5599,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2666 120),Z7705,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u36 36) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z4967 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2191,Z6008,Z2191,Z2191⟩,Z2975⟩,⟨⟨Z262,(R Z4214 u36 36),Z262,Z262⟩,⟨Z1414,(R (R Z5042 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2338 45),Z6380,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3096 128)⟩,⟨⟨Z531,Z4604,Z531,Z531⟩,⟨(R u93 Z1581 93),(R Z5383 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6741,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3427⟩,⟨⟨Z922,(R Z4850 u72 72),Z922,Z922⟩,⟨Z1936,(R (R Z5684 u60 60) u103 103),Z1936,Z1936⟩,Z2742,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,Z2995⟩,⟨⟨Z308,(R (R Z4284 u20 20) u103 103),Z308,Z308⟩,⟨(R u29 Z1473 29),Z5176,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6500,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z564,(R Z4724 u60 60),Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5411 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u98 98),(R Z7100 u83 83),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3500⟩,⟨⟨(R Z960 u20 20),(R (R Z4912 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1983,(R (R Z5758 u36 36) u60 60),Z1983,Z1983⟩,(R u120 Z2775 120),Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4085 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,(R (R Z5003 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2280,Z6172,Z2280,Z2280⟩,Z3034⟩,⟨⟨Z366,Z4369,Z366,Z366⟩,⟨Z1500,Z5306,Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6564 u98 98),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u80 Z712 80),(R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7370,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩,⟨⟨(R u93 Z1077 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2068 120),(R Z5822 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2817 120),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z4954 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2154,Z5946,Z2154,Z2154⟩,(R u113 Z2933 113)⟩,⟨⟨Z194,(R (R Z4115 u12 12) u76 76),Z194,Z194⟩,⟨Z1375,(R (R Z5027 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3084 128)⟩,⟨⟨Z503,(R Z4556 u36 36),Z503,Z503⟩,⟨Z1553,(R Z5357 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R Z5630 u103 103),Z1869,Z1869⟩,⟨(R u120 Z2671 120),(R Z7741 u98 98),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4030 u72 72),Z35,Z35⟩,⟨(R u24 Z1203 24),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2198,Z6024,Z2198,Z2198⟩,Z2982⟩,⟨⟨Z270,Z4252,Z270,Z270⟩,⟨Z1443,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1443,Z1443⟩,⟨(R u109 Z2360 109),Z6396,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3105⟩,⟨⟨Z550,Z4618,Z550,Z550⟩,⟨(R u93 Z1592 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z6894,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3455⟩,⟨⟨Z926,(R (R Z4881 u72 72) u103 103),Z926,Z926⟩,⟨Z1943,(R (R Z5709 u36 36) u103 103),Z1943,Z1943⟩,(R Z2756 u56 56),Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4066 u12 12) u76 76),Z88,Z88⟩,⟨Z1304,(R (R Z4990 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2240,Z6108,Z2240,Z2240⟩,Z2999⟩,⟨⟨Z323,(R (R Z4301 u20 20) u60 60),Z323,Z323⟩,⟨(R u93 Z1485 93),(R (R Z5198 u20 20) u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6516,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3209⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1729,(R Z5421 u36 36),Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z7122,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩,⟨⟨Z1031,(R (R Z4916 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1996,(R (R Z5766 u36 36) u103 103),Z1996,Z1996⟩,Z2779,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R (R Z5007 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2291 u76 76),(R Z6196 u98 98),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3041⟩,⟨⟨Z406,Z4386,Z406,Z406⟩,⟨(R u29 Z1504 29),(R (R Z5317 u20 20) u36 36),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),Z6584,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4760 u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7531,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3614⟩,⟨⟨Z1095,(R (R Z4935 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R Z5831 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2831,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,Z5968,Z2178,Z2178⟩,Z2946⟩,⟨⟨(R u65 Z227 65),(R (R Z4119 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1402,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2330 45),Z6288,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3088⟩,⟨⟨(R Z507 u76 76),(R Z4566 u36 36),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z5373 u20 20) u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6676,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2678,Z7799,Z2678,Z2678⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z4976 u12 12) u60 60) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2206,Z6048,Z2206,Z2206⟩,Z2987⟩,⟨⟨Z290,(R Z4258 u20 20),Z290,Z290⟩,⟨Z1450,(R (R (R Z5055 u12 12) u60 60) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2364 109),(R Z6420 u83 83),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z556,(R (R Z4640 u60 60) u103 103),Z556,Z556⟩,⟨Z1606,(R Z5398 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z7011,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩,⟨⟨Z931,(R (R Z4904 u12 12) u76 76),Z931,Z931⟩,⟨Z1960,(R (R Z5729 u60 60) u103 103),Z1960,Z1960⟩,(R u120 Z2764 120),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4072 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1322,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1322,Z1322⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6136,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,Z3016⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4309 u20 20),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6536 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u36 36),(R Z5464 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2588 49),(R Z7131 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3555⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R (R Z4921 u12 12) u20 20) u76 76),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z2003,(R Z5773 u36 36),Z2003,Z2003⟩,Z2801,Z3800⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4096 u12 12) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1354,(R (R (R Z5012 u12 12) u36 36) u76 76),Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6212,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3045⟩,⟨⟨(R u65 Z434 65),(R Z4410 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),(R (R Z5324 u20 20) u60 60),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6602,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3317⟩,⟨⟨(R u80 Z758 80),(R (R Z4776 u72 72) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1851,(R Z5544 u36 36),Z1851,Z1851⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z7542,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3620⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2115 109),(R Z5851 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u120 Z2871 120) 128),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u20 20) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1167,Z1167⟩,⟨(R Z2186 u98 98),(R Z5992 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2964⟩,⟨⟨Z244,(R Z4160 u103 103),Z244,Z244⟩,⟨(R Z1410 u83 83),(R (R Z5037 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3092⟩,⟨⟨(R Z511 u76 76),(R Z4588 u36 36),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z5377 u20 20) u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6713,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨(R Z906 u20 20),(R Z4824 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1924,(R Z5665 u36 36),Z1924,Z1924⟩,(R u113 Z2720 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4054 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z6068,Z2224,Z2224⟩,Z2991⟩,⟨⟨(R Z294 u72 72),(R Z4277 u20 20),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1462 u76 76),Z5146,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2383 45),(R Z6436 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3175⟩,⟨⟨(R Z560 u76 76),Z4668,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1659,(R (R Z5405 u20 20) u60 60),Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z7047,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3489⟩,⟨⟨Z953,(R (R Z4908 u12 12) u76 76),Z953,Z953⟩,⟨(R Z1973 u98 98),(R Z5751 u60 60),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u120 Z2771 120),Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4079 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1330,Z1330⟩,⟨Z2271,Z6154,Z2271,Z2271⟩,Z3028⟩,⟨⟨(R u24 Z356 24),(R Z4330 u36 36),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1496 93),(R Z5277 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R Z6548 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,Z5501,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7161,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3581⟩,⟨⟨Z1042,(R (R Z4925 u12 12) u76 76),Z1042,Z1042⟩,⟨Z2039,(R (R Z5793 u60 60) u103 103),Z2039,Z2039⟩,Z2807,Z3820⟩⟩,⟨⟨⟨Z177,(R (R Z4102 u12 12) u76 76),Z177,Z177⟩,⟨Z1358,(R (R (R (R Z5018 u12 12) u36 36) u60 60) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3049⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨(R u93 Z1528 93),(R Z5334 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),Z6616,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3324⟩,⟨⟨(R u80 Z807 80),(R (R Z4785 u20 20) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1861,(R Z5584 u60 60),Z1861,Z1861⟩,⟨(R u120 Z2661 120),(R Z7585 u83 83),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3639⟩,⟨⟨Z1127,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1127,Z1127⟩,⟨(R u109 Z2128 109),Z5874,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R u120 Z2880 120) 128),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26447 ok26447)
