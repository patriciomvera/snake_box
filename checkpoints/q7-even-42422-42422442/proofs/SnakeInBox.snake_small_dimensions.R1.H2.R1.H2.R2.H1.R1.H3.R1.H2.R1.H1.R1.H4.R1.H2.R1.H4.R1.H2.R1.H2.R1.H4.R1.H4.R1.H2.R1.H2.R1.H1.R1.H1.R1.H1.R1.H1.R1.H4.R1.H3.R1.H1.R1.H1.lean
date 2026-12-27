import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 891795199121080334) (lf 57349)) (node (lf 15503581351) (lf 15033172035) (lf 15503581351) (lf 15503581351)) (node (lf 117661100425350) (lf 8265096195010743402526) (lf 117661100425350) (lf 117661100425350)) (node (lf 15503777959) (lf 10403102742) (lf 15503777959) (lf 15503777959))) (node (node (lf 1188989884648439812) (lf 1597584) (lf 140747555733526) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 954868683783176256) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 11677564974) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1130538757407031332) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 89620801486878) (lf 140750642741316) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 100060658843672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 117660629778496) (lf 1810643) (lf 1810643)) (node (lf 8657838145) (lf 127556637646952) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330573028832560988168) (lf 12080930868) (lf 9445615772429915291704) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 8264961085922410414108) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564909264) (lf 698140415009931276) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211569) (lf 135249057988616) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3211631) (lf 972886380693356558) (lf 1204363)) (node (lf 15637880997) (lf 138548129792024) (lf 15637880997) (lf 15637880997)) (node (lf 128656485138570) (lf 810742496027377708) (lf 128656485138570) (lf 128656485138570)) (node (lf 15772246187) (lf 11006148635) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932933) (lf 13086818328) (lf 8707800033984021921814) (lf 42333143932933)) (node (lf 1369129474381430828) (lf 16912613500) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65426915254295) (lf 8265006135112823734324) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1098969578946330662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 134154915053656) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 117653516156952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1135023662652096588) (lf 6510321741) (lf 6510321741)) (node (lf 3416479) (lf 1130537660848177232) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 107215269249088) (lf 1107994373138595908) (lf 846763051944411276)) (node (lf 516151) (lf 8265096193911231774748) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1044920335097200652) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 972886380290703368) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 114359142055956) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 10604380190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 963864884029227052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 14496235547) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907278172292) (lf 774708756574732316) (lf 101166210285606) (lf 774704907278172292)) (node (lf 64325255864371) (lf 819741997224149016) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 9298122882434240004148) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 138005219033136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650343447) (lf 11544059948) (lf 108862657396772) (lf 30238650343447)) (node (lf 516139) (lf 6420178592157042720796) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 123159664394326) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 1130538762373087342) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140077751713934) (lf 1597512) (lf 972891882009591888) (lf 8191210140077751713934)) (node (lf 11806492703664705601584) (lf 6641611579735509680158) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693637) (lf 85221681004558) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 9445840926023005159432) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 85771571191836) (lf 8707800032884510294036) (lf 1543626759)) (node (lf 130303739076749) (lf 11678122030) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 810743595270570030) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 828752501791981604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 954852741669879836) (lf 17180917808) (lf 96217938911367)) (node (lf 134702591025301) (lf 810743593928343576) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 116560447045686) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088509751603462204) (lf 972885277557686299) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 963870386419851410) (lf 11677319203) (lf 972878680487821360) (lf 963870386419851410)) (node (lf 1400987) (lf 9297933718055750565916) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 882790748243132424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 6789077433839769534472) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414894044026257412) (lf 116553870327875) (lf 8707836094666878156880) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8264961087021922041886) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 10403086356) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 7969732107153134878732) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3195235) (lf 101164599672846) (lf 286739)) (node (lf 100617059360903) (lf 16913031292) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 9298167906335885885470) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621353597059760200) (lf 85222217875478) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731907717) (lf 86865915133976) (lf 9076626829067826954262) (lf 9731907717)) (node (lf 96218744414351) (lf 116557896908872) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 1135002771931119662) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 882796796832153638) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 15839314028) (lf 12013707411)) (node (lf 135802102669491) (lf 12214255640) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 622664) (lf 1827027) (lf 1827027)) (node (lf 141304224555201) (lf 130855172530286) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 253979) (lf 864791194952532022) (lf 1107994372333289528) (lf 253979)) (node (lf 12685058205) (lf 8265006121918684200988) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 1130493675819008012) (lf 827459) (lf 827459)) (node (lf 3326259) (lf 108860778348552) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3195253) (lf 82473304375316) (lf 1597587)) (node (lf 127555698213028) (lf 810733704497758236) (lf 127555698213028) (lf 127555698213028)) (node (lf 59928820162629) (lf 9297969755648862617644) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 16845684774) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797121271134789636) (lf 5235040280) (lf 9445840933719586553878) (lf 9887797121271134789636)) (node (lf 7717953587) (lf 819740897712504856) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151126) (lf 12080185396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 138001863180336) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 130857453863016) (lf 99516339626117)) (node (lf 31339772813337) (lf 117653516173336) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 16912449612) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 12886237248) (lf 9002947964452679057476) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 9298122869240100470812) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1071941932861472780) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1153030365385850888) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 130851816718356) (lf 13221568645)) (node (lf 59926672416811) (lf 819749699845537836) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 11543347244) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 15838961772) (lf 16980484269) (lf 16980484269))) (node (node (lf 43432789794827) (lf 810733698323603484) (lf 135251071254566) (lf 43432789794827)) (node (lf 31339638464533) (lf 963857187447488536) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 8265006136212335362102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259766) (lf 138001998348344) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 1044943976207810596) (lf 47832447049751)) (node (lf 1564861) (lf 711654508132024348) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1130480481410842632) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 891789701160206344) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 116553870311491) (lf 1153035867104739408) (lf 352291)) (node (lf 106115624304824) (lf 95668115193886) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 138001998004238) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 90169349013516) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 95668451541038) (lf 9445777882225291624468) (lf 10134560903)) (node (lf 1062952877763674252) (lf 98965710815284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158293) (lf 819750794927980590) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248936169) (lf 138001998184484) (lf 17248936169) (lf 17248936169))) (node (node (lf 783713206245908618) (lf 10469531676) (lf 118759604551736) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 95662746484760) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509781) (lf 138550679928886) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131228) (lf 1130533261996294212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301653) (lf 878307492533633076) (lf 114362497499184) (lf 31337759301653)) (node (lf 1548349) (lf 783712102170083356) (lf 1548349) (lf 1548349)) (node (lf 12987084341976316444752) (lf 1130517864806744072) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3260709) (lf 8559964864919107715080) (lf 3260709) (lf 3260709))) (node (node (lf 12148056197) (lf 138546787237955) (lf 9003056057440805912656) (lf 12148056197)) (node (lf 46734412128261) (lf 8265006123018195828766) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 137998641790996) (lf 7986864231) (lf 7986864231)) (node (lf 3490135) (lf 7969876222341210996748) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 129751902421006) (lf 1138821)) (node (lf 8486322024707295297670) (lf 98965710602264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 783720897994670124) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908967) (lf 138001998069782) (lf 1908967) (lf 1908967))) (node (node (lf 11476770955) (lf 95660598911000) (lf 8560172038198548529174) (lf 11476770955)) (node (lf 1071961176664260774) (lf 116557896908876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 9298122879135705120814) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1130517866820010022) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 118761215164496) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 963875879145439256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 14227767368) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 138005219688566) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 12214255651) (lf 9445705844422462865464) (lf 1269899)) (node (lf 16980091037) (lf 10469572636) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 882790748511567884) (lf 942147) (lf 942147)) (node (lf 3506485) (lf 9445561702846107680776) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 7969669061156398088212) (lf 1409359877)) (node (lf 1400875) (lf 85771571281948) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 7822239236948668891180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162339885) (lf 16845832248) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321394720901) (lf 123158389325848) (lf 107763145932836) (lf 86321394720901)) (node (lf 16308936883) (lf 85767141687320) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 1135006070465986612) (lf 122610110881991) (lf 122610110881991)) (node (lf 1103514964915290292) (lf 138003205521456) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954848892909928580) (lf 107213927022636) (lf 135255768875116) (lf 954848892909928580)) (node (lf 106115288719541) (lf 14227767320) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 14362001486) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 1130534363923857512) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613777399830) (lf 1135012667535679552) (lf 8781623064364780814404) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 6641602572536254922782) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1107970729880502284) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 8560262102494514708488) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7969741118750436147220) (lf 11074183301)) (node (lf 59926672416781) (lf 954857688666898476) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097808) (lf 11543363628) (lf 15034097808) (lf 15034097808)) (node (lf 7449960527) (lf 16846323828) (lf 7449960527) (lf 7449960527))) (node (node (lf 9961448981879698046982) (lf 819740898585133084) (lf 1622064) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 810742494416699416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 12214403126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 1071957876786708536) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 819750793317302307) (lf 7969876236634862157862) (lf 118208171532435)) (node (lf 2056381) (lf 86871887822876) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 10402988040) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 9445372551661757775880) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 622627) (lf 1108004268877463640) (lf 1400995)) (node (lf 140750441922744) (lf 810734799445983262) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445)) (node (lf 3162451) (lf 13288701964) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 10939924552) (lf 107762206408726) (lf 11208351879)) (node (lf 26941189349415) (lf 100065222393910) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632900) (lf 9297978763947629002798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906709713) (lf 1130531060825522212) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697059469) (lf 774708756708950046) (lf 140749837434936) (lf 114908697059469)) (node (lf 1499191) (lf 1135002771930857496) (lf 1499191) (lf 1499191)) (node (lf 15034163414) (lf 1008911876090331200) (lf 15034163414) (lf 15034163414)) (node (lf 9335178535360133824700) (lf 1130537660042870852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846103) (lf 98966985867316) (lf 1062968266563715120) (lf 48932092846103)) (node (lf 8389140541) (lf 95667980976156) (lf 8389140541) (lf 8389140541)) (node (lf 123709890961617) (lf 1130533257969762312) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 107761266884616) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 14227767363) (lf 9003056061838852423768) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 954849988058873886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 108862054236180) (lf 16577798375) (lf 16577798375)) (node (lf 3440987) (lf 1062958373106712588) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 140747018862606) (lf 1138823)) (node (lf 12416508041) (lf 9664299032) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 8264925065921484406828) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1071941933532561430) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 105557411520536) (lf 1098987170796830742) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 138548129792078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9002984002601856041108) (lf 819754093462863924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 1134993975838007326) (lf 140751448047696) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 116553870278680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 123151745400908) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 1130531063778312272) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038606868) (lf 105564055601216) (lf 972886384317235268) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 1134992876326453276) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 936833944040112140) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 8560172030501967134728) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483134469) (lf 3342711) (lf 9932505108) (lf 2483134469)) (node (lf 15772000427) (lf 810734804009386014) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 8265006130714777223212) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 1622171) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6346382602072256233604) (lf 1597464) (lf 134151425392676) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 1134992876326060056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 8265096207105371308084) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 130852286480432) (lf 7986896951) (lf 7986896951))) (node (node (lf 954862087519248516) (lf 94568939372588) (lf 140753863966836) (lf 954862087519248516)) (node (lf 105565532897460) (lf 1135024762163740696) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353237) (lf 16912449614) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1130537662727225452) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 117653516124227) (lf 9003056050843736145988) (lf 855771350710796430)) (node (lf 70922862534705) (lf 774706002561171486) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 10403037198) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 9445777875628221857800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506559) (lf 891820488291549204) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 95667175882798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 117659287601196) (lf 14430150867) (lf 14430150867)) (node (lf 7449731119) (lf 747687708499165220) (lf 7449731119) (lf 7449731119))) (node (node (lf 87420906365063) (lf 89620667269148) (lf 15838576688) (lf 87420906365063)) (node (lf 103916265447573) (lf 963864884028997656) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 1008906378532208694) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 108864805756996) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 95668450983982) (lf 9445669805729839185958) (lf 118209782210711)) (node (lf 2056383) (lf 774704903049543708) (lf 2056383) (lf 2056383)) (node (lf 123160269340830) (lf 747682759421771784) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408159) (lf 891794099206782984) (lf 3408159) (lf 3408159))) (node (node (lf 10773132750418740527108) (lf 138549404860492) (lf 1153049061244272744) (lf 10773132750418740527108)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1098963530759962638) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 135249326424076) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 116557896908867) (lf 129752439291926) (lf 13356032135)) (node (lf 61026184060943) (lf 1135007171320184886) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400518164) (lf 95662612480046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 130857723298000) (lf 1130534359360454692) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 936828446616682632) (lf 819741998096760862) (lf 127556503011396) (lf 936828446616682632)) (node (lf 65424767508503) (lf 963869282075574296) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 1008911876090347584) (lf 778323) (lf 778323)) (node (lf 1720439936224313406) (lf 114362498113616) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48932092846089) (lf 98961281540148) (lf 1153049056546455600) (lf 48932092846089)) (node (lf 4094009373) (lf 810733700068573212) (lf 4094009373) (lf 4094009373)) (node (lf 9445746397716005191888) (lf 1107970729612066824) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 127552476479496) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794593103878) (lf 14362632278) (lf 9445831962804215513176) (lf 10847144907794593103878)) (node (lf 125357547602052) (lf 1008893184392658974) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1044920335634071572) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 9076770938758344933388) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 9076473702282449567758) (lf 548869)) (node (lf 12282290311) (lf 15033983072) (lf 12282290311) (lf 12282290311)) (node (lf 126457193447558) (lf 116558836432926) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 16845553686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1188989885655097350) (lf 138549405024380) (lf 1107967979624464406) (lf 1188989885655097350)) (node (lf 91276186993368266130636814) (lf 12886081600) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 117112149942421) (lf 1135002771931103278) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 91269867372582) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 86866519416862) (lf 13960265808) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 100060793061400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635)) (node (lf 70926889394241) (lf 138004280164456) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10330573028832560971784) (lf 12080144436) (lf 936857586492899384) (lf 10330573028832560971784)) (node (lf 12953559197) (lf 100066027552796) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214430691536) (lf 10403020812) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244337) (lf 140746616209416) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1107994369514717198) (lf 1335435)) (node (lf 15637717129) (lf 711654512695427100) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 7822230229749414133804) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 11007123492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 10939367448) (lf 9445669796933746163734) (lf 42334217805837)) (node (lf 167130062790702) (lf 711654505045000216) (lf 167130062790702) (lf 167130062790702)) (node (lf 65426781003799) (lf 105565196386356) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 1107976778201088038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 135254426697816) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 622616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 1008923970718318668) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 1130538760359821392) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 954868685058244672) (lf 1153030369412382788) (lf 990878240020267148)) (node (lf 4228243487) (lf 116558702215196) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1044943974328762376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 118757188632596) (lf 9463472261)) (node (lf 1417261) (lf 1134993977180651550) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 11543314476) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 14496784472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907479523460) (lf 783712100156727324) (lf 118758396592166) (lf 774704907479523460)) (node (lf 29140480991253) (lf 864777994168942616) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 123157382692916) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 140746078683163) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836387863) (lf 11543273516) (lf 972867685371478052) (lf 47830836387863)) (node (lf 516123) (lf 6641539521041959993372) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 138552827412566) (lf 6510338127) (lf 6510338127)) (node (lf 3326231) (lf 5460866824533992112136) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 138551552344136) (lf 1044949476047650896) (lf 1335331)) (node (lf 11806492703664705568816) (lf 783713201681711134) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315693605) (lf 828747553117241358) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 81373255860236) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 86871082819614) (lf 9445669795834234535956) (lf 2617368583)) (node (lf 846771849111306380) (lf 1135002773273673774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 8264952088618760306734) (lf 16309182611) (lf 16309182611)) (node (lf 16040960233) (lf 1130504672546062372) (lf 16040960233) (lf 16040960233))) (node (node (lf 6420178585566483398790) (lf 963856087936163868) (lf 107764488110136) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 819750793317302296) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 8265105215404137693238) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719085) (lf 972885282054144068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 108864805044272) (lf 963870385950048390)) (node (lf 2056363) (lf 6641611578635998052380) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695256) (lf 108862054137864) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178789) (lf 7231799291609604079624) (lf 3178789) (lf 3178789))) (node (node (lf 12148121765) (lf 117653516173379) (lf 9002983999846767853648) (lf 12148121765)) (node (lf 1613893) (lf 100066161770526) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 738675560972320788) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 108861046784012) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3260771) (lf 107761669537806) (lf 548883)) (node (lf 127005875364007) (lf 85771570872344) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 138549069316126) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1130504671606538262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79174032212100) (lf 94568939094040) (lf 9445561710542689075222) (lf 79174032212100)) (node (lf 131403384971407) (lf 1179720) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 116559910174766) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 108862792491046) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 954849988058832926) (lf 15973531758) (lf 14161191059)) (node (lf 105015777091735) (lf 1135007169977434136) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 639048) (lf 1827019) (lf 1827019)) (node (lf 17248821441) (lf 138004682817646) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286299) (lf 107214598111286) (lf 1153030368607076408) (lf 1286299)) (node (lf 16980091061) (lf 105563585773596) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 747682759690207244) (lf 876647) (lf 876647)) (node (lf 3375413) (lf 891813890416377864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 6124994653782087483412) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 819740903752515612) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388872717) (lf 7084369473998944649260) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 1269808) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 86321394720907) (lf 116559171977240) (lf 91270471270436) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 864776894657298456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 954862082686812212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 13288824880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670533) (lf 864785690951942188) (lf 135255500439656) (lf 117108525670533)) (node (lf 35737953558553) (lf 639000) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 14227767374) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1130538760896692312) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 12885450816) (lf 9445669822222513602628) (lf 1302559)) (node (lf 12953575599) (lf 123155772080156) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1130534357749841932) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 7969930263337716285448) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 134150351650836) (lf 10000375941)) (node (lf 59926403964941) (lf 94567664255020) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 1135001672419475500) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 16846258284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750407) (lf 810737553593761820) (lf 140748629475366) (lf 25840603750407)) (node (lf 64325255864357) (lf 10603446296) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 105565330604086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928128694) (lf 936849887965347896) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84023517546404981246148614) (lf 810743593928343587) (lf 1062958374717325348) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 711654508266242076) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 7969624018563054534664) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 116561319460940) (lf 1044953874094162008) (lf 417827)) (node (lf 1153027620231151800) (lf 9297942726354516951070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 936833944174329870) (lf 15906709733) (lf 15906709733)) (node (lf 3457359) (lf 9395634188) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 98965710602275) (lf 90170020102166) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 954862086713409588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 7822239238048180518958) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040927441) (lf 972867689868099620) (lf 16040927441) (lf 16040927441))) (node (node (lf 783713206245908614) (lf 13087506460) (lf 127555697705016) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 954858784151683096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687700) (lf 1008911876090298432) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345131196) (lf 1071964473856475204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48929945346069) (lf 98966985834548) (lf 118760544075824) (lf 48929945346069)) (node (lf 4362575925) (lf 783712102304301084) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 972862740790706184) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 90169080578056) (lf 3309861) (lf 3309861))) (node (node (lf 15369281669) (lf 138551552344142) (lf 9445777915210640457808) (lf 15369281669)) (node (lf 97926681115943860034904130) (lf 105563719991326) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 828747553519894548) (lf 7449927719) (lf 7449927719)) (node (lf 3539287) (lf 8560172032700990390284) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 130851414065166) (lf 1204357)) (node (lf 12416508069) (lf 100065222246424) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 783720898263105580) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 936833944711200790) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 95662008287256) (lf 936857584211197974) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1179724) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406084) (lf 123156980039726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 972868789379727398) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 10603749406) (lf 127557308317776) (lf 1220629)) (node (lf 135802102669463) (lf 1008911876090232856) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 14362001480) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 140750777180288) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 12215148598) (lf 9445831945212029468728) (lf 1286173)) (node (lf 1564735) (lf 85767142080540) (lf 1564735) (lf 1564735)) (node (lf 942115) (lf 1130511268005314572) (lf 942115) (lf 942115)) (node (lf 3359031) (lf 891820487486242824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8559964871516177481748) (lf 2483101701)) (node (lf 3154485291) (lf 954848892573876252) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 13153894427) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743109) (lf 286744) (lf 13288898596) (lf 95117487743109)) (node (lf 12282388627) (lf 963856087935844376) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 1008905279020580916) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041811574325428) (lf 127553751547952) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087519248530) (lf 94568939356204) (lf 140753327095916) (lf 954862087519248530)) (node (lf 12416639157) (lf 1135023662652096536) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 1135024762163740750) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1130538761970434152) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 10939367496) (lf 9002983993249698086980) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 6715389548831227346974) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1153006726154289164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 8707836055084459556872) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 108861583654932) (lf 13221666949)) (node (lf 59926403915789) (lf 11543904300) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1135001672419491884) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 16846340214) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961593105863866925062) (lf 864776894858919964) (lf 13959299120) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 864785690750451736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 954863182198439990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1130534360702631992) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 864786796906020910) (lf 9445615762534310641702) (lf 118209782145171)) (node (lf 1564851) (lf 9297870667660967264284) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 16845438984) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 5534689829625983565832) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1335372) (lf 1153040265151250520) (lf 1466531)) (node (lf 140750441906360) (lf 810734799580200990) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 3277139) (lf 114358605185036) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 9664266307) (lf 13288783894) (lf 13355835527)) (node (lf 61026184060971) (lf 100065222426678) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762089264516544363790356) (lf 7896071250339426730030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248919761) (lf 1062939682415673380) (lf 17248919761) (lf 17248919761))) (node (node (lf 114908697059465) (lf 774706001822973982) (lf 13289160772) (lf 114908697059465)) (node (lf 65424767508531) (lf 819754091852234776) (lf 65424767508531) (lf 65424767508531)) (node (lf 15034163412) (lf 12885524544) (lf 15034163412) (lf 15034163412)) (node (lf 8658018415) (lf 1107993270875504708) (lf 8658018415) (lf 8658018415))) (node (node (lf 31337759285257) (lf 98961147322420) (lf 1098997064119550000) (lf 31337759285257)) (node (lf 4094074925) (lf 9297942725255005323292) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 1071941932593037320) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 13288669192) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 9445777919608686968920) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 963857187447832606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 138001998053396) (lf 15638257863) (lf 15638257863)) (node (lf 3490139) (lf 7969930265536739541004) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 9445480641351349747726) (lf 1204359)) (node (lf 15637880999) (lf 9664315416) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745161) (lf 95669054717996) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1130534358420930582) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 105564055535640) (lf 1107994370051588118) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 14228258900) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798452) (lf 1062940781927301158) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190542357) (lf 1135014319085289502) (lf 127557845188696) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 589848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 639052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1130533262801600592) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606860) (lf 105564055633984) (lf 1044943978355294276) (lf 10478164998020038606860)) (node (lf 532543) (lf 963856087936253980) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1130517865075179532) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 8707745983091911983112) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 101165002326036) (lf 4630618117)) (node (lf 11745452171) (lf 819742003264143390) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556239) (lf 105564659515436) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845393964) (lf 2056390) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 702640716170477700) (lf 138549404860440) (lf 135250937036836) (lf 702640716170477700)) (node (lf 1482805) (lf 774706000279355416) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 116560312827956) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 134150821412912) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 107213927071788) (lf 140753998184566) (lf 1237015)) (node (lf 516157) (lf 15033171992) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 117661971955796) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 1099009161364930670) (lf 3162383) (lf 3162383))) (node (node (lf 999886538786652302) (lf 117660831105096) (lf 9445777908613570691140) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 16845488142) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 9003074032256896827400) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9445615752638705991700) (lf 1006706695)) (node (lf 130303739125901) (lf 95667175915566) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 123156845821996) (lf 16309199059) (lf 16309199059)) (node (lf 13503516619794991923246) (lf 1130494776941264932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96216999387271) (lf 85767007789084) (lf 15972810800) (lf 96216999387271)) (node (lf 134702859493557) (lf 1008900880973791256) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 12214452278) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 138001998446660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118209782145159) (lf 107214061273134) (lf 9002983976757023670310) (lf 118209782145159)) (node (lf 1466539) (lf 7895981168451274506268) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 7969660047360073564168) (lf 3440927) (lf 3440927))) (node (node (lf 10773348927599370608674) (lf 138546787221571) (lf 1108019662040252532) (lf 10773348927599370608674)) (node (lf 1614019) (lf 9297969747952281223198) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1107970730014720014) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 140746884644876) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 123156242235488) (lf 130851950936086) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 105562780532800) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530437) (lf 95662746697774) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753462198480) (lf 1098968479434702884) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114358941237388) (lf 864780749256523806) (lf 129755526299716) (lf 114358941237388)) (node (lf 65424633258007) (lf 1008905279020367896) (lf 65424633258007) (lf 65424633258007)) (node (lf 680011) (lf 12885540928) (lf 680011) (lf 680011)) (node (lf 2105473) (lf 138002669551696) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 954862087988478004) (lf 1153052355081388080) (lf 10330428896601853558792)) (node (lf 8389107757) (lf 8264952078723155656732) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714764496) (lf 698136016963354636) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 129751499767816) (lf 3359023) (lf 3359023))) (node (node (lf 10847144912192639614982) (lf 14362001475) (lf 9445840970003470270552) (lf 10847144912192639614982)) (node (lf 1026937276495052932) (lf 10603823134) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1071941933398343700) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 5534689832924518449166) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 91268994875406) (lf 90119)) (node (lf 15503646887) (lf 16912769148) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 117658348077086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 738675561106538518) (lf 1908841) (lf 1908841))) (node (node (lf 1188989885655097348) (lf 138548129792067) (lf 891813891355901974) (lf 1188989885655097348)) (node (lf 91277957943850287122169894) (lf 9664299080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237781) (lf 1008901980485697582) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679251) (lf 137999849750566) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 107212987531294) (lf 14497136728) (lf 5570224147)) (node (lf 101717107957927) (lf 963870381587218456) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 138551351017536) (lf 2056413) (lf 2056413)) (node (lf 17249050849) (lf 129755660902508) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 13087703092) (lf 972886383511928888) (lf 1269787)) (node (lf 16980123837) (lf 864776895462899740) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 16845471756) (lf 843877) (lf 843877)) (node (lf 3309873) (lf 8707601867903835865096) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3482023) (lf 9076770939857856561166) (lf 1597579)) (node (lf 15637880969) (lf 774704907478728732) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 8264952087519248678956) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 16845668388) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 5100822552) (lf 9076770944255903072278) (lf 9887652997285959254020)) (node (lf 3691421747) (lf 783712100156669976) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 98961147363380) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664461525) (lf 138001057775664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 140751984918616) (lf 117108525670547)) (node (lf 1515577) (lf 138546787221528) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 14362001484) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 1130533263338471512) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873428) (lf 954868679756505152) (lf 7969930296323065118788) (lf 990895282651873428)) (node (lf 516143) (lf 8265105201110486532124) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1062934733606715404) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1062958372838277128) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 127553281785876) (lf 10000343173)) (node (lf 26941055131685) (lf 783720902826508332) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 94563235102764) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 15570526312) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 783715955829489692) (lf 129753513033766) (lf 1171471)) (node (lf 64324987412517) (lf 86866519113752) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 138550545711156) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 882806692436803640) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447000599) (lf 13087637548) (lf 891820489365291044) (lf 47832447000599)) (node (lf 417835) (lf 7084261378811794538524) (lf 417835) (lf 417835)) (node (lf 794719) (lf 138553498501216) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 76974940848136) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 5235114051) (lf 1062963874557165648) (lf 303139)) (node (lf 11806492703664571351088) (lf 7822203200455068467230) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549)) (node (lf 3539277) (lf 7231790286609372577804) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617434119) (lf 94568939913260) (lf 8781623037976501747732) (lf 2617434119)) (node (lf 1062952877763674276) (lf 98965710766132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936173) (lf 882795697320525860) (lf 17248936173) (lf 17248936173))) (node (node (lf 711647915559436422) (lf 1008895937198424092) (lf 13289062456) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 864786790262095896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 117659958689846) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719069) (lf 1130522266879852612) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963870386419851398) (lf 819754099167117364) (lf 972885277557686320) (lf 963870386419851398)) (node (lf 2056347) (lf 6715398554930970476572) (lf 2056347) (lf 2056347)) (node (lf 12987084341976450695248) (lf 138001997955080) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 7674521149379438624776) (lf 3195173) (lf 3195173))) (node (node (lf 11611185285) (lf 639043) (lf 9076770976141740277840) (lf 11611185285)) (node (lf 46734412161093) (lf 9297978755151535980574) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130493676355878932) (lf 7986815079) (lf 7986815079)) (node (lf 3408215) (lf 972854491231944716) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 13288718350) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 86871082516504) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 6641611587432091074604) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266056) (lf 882790749182656534) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1006739467) (lf 94562496643096) (lf 891820488425766934) (lf 1006739467)) (node (lf 131403384938639) (lf 138548129792072) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 8265105211006091182126) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 138001998200870) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 963857187447791646) (lf 16510402678) (lf 12013723795)) (node (lf 135802505339063) (lf 105558217064472) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 138546787237960) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 134153707413620) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 954863187500105782) (lf 9445669815625443835960) (lf 1302683)) (node (lf 12684992669) (lf 85767007830044) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 85221546786828) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 7969822176946659196936) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3277173) (lf 675621311187435540) (lf 1089541)) (node (lf 127555698213000) (lf 85771571232796) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928820162573) (lf 819749695013699628) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 2056240) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95117487743115) (lf 116553870237720) (lf 11006246948) (lf 95117487743115)) (node (lf 12282405043) (lf 85766739034136) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 1008905279020564532) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 114359611818032) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 140753058660456) (lf 117110136348821)) (node (lf 35737953542169) (lf 138546787237912) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 1135023662652096590) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1130533264412213352) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 13087801408) (lf 8560262135479863541828) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 138548935098396) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 1098963530625744908) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 8560226073697495678984) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 135249863294996) (lf 11074117765)) (node (lf 26941055082509) (lf 94567664287788) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060552) (lf 963864884029276204) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135037413930598572) (lf 15973179502) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43432789794823) (lf 810733699330375708) (lf 12348489776) (lf 43432789794823)) (node (lf 64325255864341) (lf 1134993975837704216) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 9298023804341949300790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 1130522266074546232) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546408279781031942) (lf 810743601377476654) (lf 8707836070477622345764) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 7895918118056491204636) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 698139315229851656) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 8559919828922833928200) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 123156241842252) (lf 1062968272603676760) (lf 1351843)) (node (lf 1153027620231151800) (lf 7084360459103108497438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130517865209397262) (lf 16443580645) (lf 16443580645)) (node (lf 3539279) (lf 101164465455116) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 105564056191040) (lf 10066722838) (lf 13355786375)) (node (lf 1062952877763625100) (lf 12080775220) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 8264961095818015064110) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248936145) (lf 1130522264732368932) (lf 17248936145) (lf 17248936145))) (node (node (lf 783713206178758790) (lf 1134992876326379548) (lf 129754720993336) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 963865983540641816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687700) (lf 12885491776) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345000124) (lf 1130534361507938372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31337759301641) (lf 107214463893556) (lf 127556637229104) (lf 31337759301641)) (node (lf 4362575917) (lf 7895990175650529263644) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 1130522262853320712) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326245) (lf 9127198728) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 1008922875703066708) (lf 9445831958406169002064) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 9298023791147809767454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1130504671472320532) (lf 7986798631) (lf 7986798631)) (node (lf 3359067) (lf 972886380559138828) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 134149948997646) (lf 1335429)) (node (lf 11208532105) (lf 105562780467224) (lf 11208532105) (lf 11208532105)) (node (lf 57730333810761) (lf 783720898397323308) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1044920335768289302) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 98966985670680) (lf 972886381230227478) (lf 11476787339)) (node (lf 1071961176664260750) (lf 138548129792076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 9298167915131978907694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1130522264866586662) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 13087522846) (lf 129756331606096) (lf 15944596496403)) (node (lf 100617327796375) (lf 12885426200) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 15033172040) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 972891879123910736) (lf 3219847) (lf 3219847))) (node (node (lf 10478020865789331144716) (lf 12214362166) (lf 9445840952411284226104) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 954848888547278876) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 108862054170636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 7674728314962298044424) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 90169885884436) (lf 4630585349)) (node (lf 11745468587) (lf 10470162460) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 100067101294636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590604) (lf 13154607172) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95118293082253) (lf 1335320) (lf 114360215797796) (lf 95118293082253)) (node (lf 16308953267) (lf 1008892084880637976) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 12080234548) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 138004279394352) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 107213927055404) (lf 135255903092846) (lf 954862087049461892)) (node (lf 12953526455) (lf 1008923970718318616) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 15033172046) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 1071986464089030764) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572064459407374) (lf 5100863555) (lf 9076770969544670511172) (lf 86441664369572064459407374)) (node (lf 864796144030826654) (lf 7084324430306089467934) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 698140415144149006) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8781623031379431981064) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 972858889278455828) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 810743600102408238) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 116559775957036) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 17181139072) (lf 7449927759) (lf 7449927759))) (node (node (lf 87420906365067) (lf 85766739353628) (lf 14496235568) (lf 87420906365067)) (node (lf 101716973740197) (lf 94563100622872) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1008906378532192310) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1130537659237564472) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 95668450951214) (lf 972886382303969318) (lf 100615985488007)) (node (lf 1564843) (lf 6420241642551826022428) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 738675560167014408) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 81372987424776) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 622659) (lf 1062977068696698984) (lf 1351717)) (node (lf 565315) (lf 7822230222052832739358) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1071941932995690510) (lf 15906676933) (lf 15906676933)) (node (lf 3293523) (lf 129751768203276) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 13087408200) (lf 114359276273686) (lf 11208417415)) (node (lf 26941189316623) (lf 100065222443062) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 8265006131814288850990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248886993) (lf 1130533259848810532) (lf 17248886993) (lf 17248886993))) (node (node (lf 114908697043081) (lf 878296495940796446) (lf 114362363281476) (lf 114908697043081)) (node (lf 31339772698647) (lf 98960878764056) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1135012667535753280) (lf 778333) (lf 778333)) (node (lf 1720445434319323198) (lf 1153029265336860699) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 48929945329673) (lf 107214463926324) (lf 1108004263508508720) (lf 48929945329673)) (node (lf 4094074909) (lf 810733699665920028) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130534357481406472) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326247) (lf 114358336749576) (lf 3326247) (lf 3326247))) (node (node (lf 10846928735012479320070) (lf 1135023662652096579) (lf 9076870059731589120088) (lf 10846928735012479320070)) (node (lf 125358554259650) (lf 10603790366) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257831) (lf 936833944576983060) (lf 15638257831) (lf 15638257831)) (node (lf 3539291) (lf 8560262104693537964044) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1152999578522746894) (lf 1335431)) (node (lf 15637733513) (lf 116557896908824) (lf 15637733513) (lf 15637733513)) (node (lf 5302231115) (lf 9297942734051098345516) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1098963531296833558) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 105557613084696) (lf 1153030366325374998) (lf 1155085)) (node (lf 1369129474381430828) (lf 14362476630) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002018649834291348) (lf 100067638165556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 1130533259983028262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 783720896249823267) (lf 129756868477016) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 5235114008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1008922871206674508) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1071971070926241872) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 105558217089088) (lf 1062958376864809028) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1008892084881047580) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 972862741059141644) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 9445615746041636225032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 107762072190996) (lf 2483200005)) (node (lf 15772016811) (lf 86871082860574) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407095882) (lf 94563100852268) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 13429788191944442740780) (lf 13959913552) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 774698310208405636) (lf 711654507528044572) (lf 140748495257636) (lf 774698310208405636)) (node (lf 31339638579237) (lf 783713199668314136) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 8265105214304626065460) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 138005084799024) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044108140563) (lf 954857689941966892) (lf 8781397866791225835556) (lf 17044108140563)) (node (lf 499739) (lf 16912449560) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 123159530176596) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1130537662861443182) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 1335368) (lf 9445804930211334963268) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 94568603549726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 9445804897225986129928) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 1335363) (lf 936857584076980244) (lf 1543577607)) (node (lf 103915460010125) (lf 95667175931950) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 138550008840236) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 90170355744804) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 107212853313564) (lf 16375513136) (lf 96217938927759)) (node (lf 101716973625493) (lf 11543085080) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 1135007169977630774) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025498824769596) (lf 936856485035114564) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 819742003734659206) (lf 954858784151855150) (lf 9445777892120896274470) (lf 819742003734659206)) (node (lf 1466523) (lf 8264916049926136627228) (lf 1466523) (lf 1466523)) (node (lf 70925010280529) (lf 137997836484616) (lf 70925010280529) (lf 70925010280529)) (node (lf 3473695) (lf 8707529810309797806088) (lf 3473695) (lf 3473695))) (node (node (lf 10773348923200854310916) (lf 138551552344140) (lf 1153056757825667190) (lf 10773348923200854310916)) (node (lf 1630403) (lf 7084369466302363254814) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 698140415546802196) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 891802895568371724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1335440) (lf 134150485868566) (lf 1122313)) (node (lf 61026049810447) (lf 105562780565568) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771155) (lf 1008901980485648430) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753462165712) (lf 1130537657895387172) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114358941237384) (lf 878307491057238046) (lf 134153572876356) (lf 114358941237384)) (node (lf 65425170161703) (lf 12080021528) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765570287955020955674) (lf 116561118134336) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8658067553) (lf 118760544624728) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330573011789929414664) (lf 963869282075574307) (lf 1153056753127964720) (lf 10330573011789929414664)) (node (lf 8389107741) (lf 98966515908636) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 698139315498287116) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506479) (lf 130851011411976) (lf 3506479) (lf 3506479))) (node (node (lf 12282355879) (lf 14362894422) (lf 9445804950002544263272) (lf 12282355879)) (node (lf 1026937276495052932) (lf 1008893184392675358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1130534358286712852) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 81373390077966) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 9529851918) (lf 548871)) (node (lf 15503515783) (lf 16912449603) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 123155906297886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140266084) (lf 747682760361295894) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9731907719) (lf 89620666875928) (lf 7969822184643240591382) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 9664315464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 11677581358) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 1130504672680280102) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 86866653634590) (lf 15570878568) (lf 10134659219)) (node (lf 101717107957911) (lf 1008906378532012056) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 116553870311496) (lf 1810587) (lf 1810587)) (node (lf 17249050817) (lf 138004548599916) (lf 17249050817) (lf 17249050817))) (node (node (lf 237595) (lf 1135006073083625524) (lf 1044943977549987896) (lf 237595)) (node (lf 12685058221) (lf 7822284264148849655836) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 738675560435449868) (lf 876645) (lf 876645)) (node (lf 3277107) (lf 9445480638052814864392) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3178869) (lf 9445804900524521013262) (lf 1335443)) (node (lf 101166211170440) (lf 783712106733486108) (lf 101166211170440) (lf 101166211170440)) (node (lf 59928551710733) (lf 98967589650476) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 11141341222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797121270128132100) (lf 13086851096) (lf 9445777883324803252246) (lf 9887797121270128132100)) (node (lf 3557187603) (lf 810733698323546136) (lf 3557187603) (lf 3557187603)) (node (lf 12617996333166656897046) (lf 954862082686779444) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139104664461493) (lf 107762541953072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 878300894926897196) (lf 129757942218856) (lf 117110136283283)) (node (lf 35737953558581) (lf 116553870327832) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 15033172044) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1071975468972752984) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873420) (lf 1008911880586788928) (lf 8560226106682844512324) (lf 990895282651873420)) (node (lf 516127) (lf 117658213859356) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 1130533258238197772) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 1107994369112064008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 129752305074196) (lf 11074084997)) (node (lf 26941055131661) (lf 810742500590780460) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1008900880974053420) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 16846225512) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750411) (lf 878297595318222876) (lf 130853024677926) (lf 25840603750411)) (node (lf 64324987412501) (lf 86866653331480) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 864791189114060854) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 108864000450616) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30238650327059) (lf 1135001675037114412) (lf 9445615761434799013924) (lf 30238650327059)) (node (lf 11584834534455200006170) (lf 711654507863588892) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 698134917183275016) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 7231754255613330292744) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 116559171977292) (lf 1098992671576195152) (lf 319523)) (node (lf 141300197744825) (lf 8264925058224903012382) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 108862054187022) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 891794099475218444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 94567664214060) (lf 9002983966861419020308) (lf 9597689991)) (node (lf 1062944631225090188) (lf 98965710798900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 9297969756748374245422) (lf 1744981) (lf 1744981)) (node (lf 16040960209) (lf 108862658273316) (lf 16040960209) (lf 16040960209))) (node (node (lf 783705509597364358) (lf 10940022812) (lf 114361557975096) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 95662612267032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 123157516910646) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664527037) (lf 1044942876092203076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 864790095440904244) (lf 1153029265336860720) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 783712101901647900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12987084341976450662480) (lf 936833943771676680) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3227941) (lf 7969669054559328321544) (lf 3227941) (lf 3227941))) (node (node (lf 15369347237) (lf 1597518) (lf 9445705857616602398800) (lf 15369347237)) (node (lf 55531042086981) (lf 7896071241543333707806) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 891820487754678284) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 118756785979406) (lf 1106053)) (node (lf 127005875298439) (lf 94567664025624) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745221) (lf 6715398563727063498796) (lf 57730333745221) (lf 57730333745221)) (node (lf 197919140249672) (lf 108862054252566) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9597722763) (lf 107213926793240) (lf 7674728322658879438870) (lf 9597722763)) (node (lf 855780147877691534) (lf 9664315468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 936839992360697894) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1008893184392585246) (lf 17181491328) (lf 14161207443)) (node (lf 101717107859607) (lf 105558351282200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 1008922871206674504) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 138005085470836) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 954863182198366262) (lf 9076770962947600744504) (lf 1269907)) (node (lf 16980091053) (lf 954848888547246108) (lf 16980091053) (lf 16980091053)) (node (lf 876611) (lf 828747552983023628) (lf 876611) (lf 876611)) (node (lf 3424565) (lf 9076626821371245559816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3162487) (lf 6789077440436839301140) (lf 872488965)) (node (lf 127555698196616) (lf 85771571265564) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928551661581) (lf 819749695416352812) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 12349300792) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049483) (lf 117660831105048) (lf 101166076067876) (lf 95118293049483)) (node (lf 12148170899) (lf 85767007469592) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 12080218164) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 138002668585008) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810733704834072708) (lf 94568939323436) (lf 134156257230956) (lf 810733704834072708)) (node (lf 1405154423445291032) (lf 1008922871206674456) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6241755165) (lf 1008923970718318670) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 1071984265065775208) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 1135012670153392192) (lf 8707836088069808390212) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130537656284774412) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 9445669789237164769288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 140747421515796) (lf 13221601413)) (node (lf 59926672416805) (lf 94567664304172) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206673) (lf 1008900880974069804) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 16846274670) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 878300893853155356) (lf 13153894448) (lf 43433863667727)) (node (lf 64324987297813) (lf 783720896249823256) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 963870381587365942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805122822326) (lf 1130531062167699512) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488019) (lf 810743594935025710) (lf 1153012772662280230) (lf 100615985488019)) (node (lf 1548443) (lf 8264852999531353325596) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 698140414741495816) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 78074452492296) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 123158389325900) (lf 1098997069622706264) (lf 1368227)) (node (lf 140750441922748) (lf 810734799177547806) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 972862741193359374) (lf 15638241477) (lf 15638241477)) (node (lf 3244369) (lf 107761535320076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 105562780491840) (lf 101165136543766) (lf 10134610055)) (node (lf 1433647) (lf 1135006071808557108) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 100067235512366) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248919785) (lf 1044925283906158628) (lf 17248919785) (lf 17248919785))) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 135252279214136) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 11677319192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564376788) (lf 954868679756578880) (lf 14564376788) (lf 14564376788)) (node (lf 9445872513899808129212) (lf 1098986071620747332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48929945346057) (lf 98961147199523) (lf 129755660517424) (lf 48929945346057)) (node (lf 4362575901) (lf 8264925057125391384604) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1130531058946473992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 101164197019656) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 14228414548) (lf 9445840965605423759440) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 86866653675550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 882790749048438804) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 1044943974597197836) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 135249460641806) (lf 1597573)) (node (lf 15637733541) (lf 9664266264) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852041) (lf 7895990184446622285868) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1130531059885998102) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 100066497314840) (lf 1044943975268286486) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1179726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 138550143057966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 64329148440629) (lf 1044926383417786406) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465171) (lf 1134996726899245086) (lf 135253889826896) (lf 29139004465171)) (node (lf 135801968320663) (lf 1135012667535654936) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 16912449608) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 1130522267685158992) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 936857587298205764) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 10469605404) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 138001997987852) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 7969876220142187741192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3309943) (lf 91269397528596) (lf 1409392645)) (node (lf 11611234443) (lf 774706006990356510) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9297978762848117375020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944845590572) (lf 16845930564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049477) (lf 548888) (lf 129753378816036) (lf 95118293049477)) (node (lf 16308920467) (lf 10469212184) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 1135006070466002996) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 129752774836272) (lf 7986896983) (lf 7986896983))) (node (node (lf 7822230220957683957892) (lf 94563234840611) (lf 140753461313646) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 14362001432) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 1135030259721961550) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1130534364192292972) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 13086851144) (lf 9445705851019532632132) (lf 105014031999119)) (node (lf 1581121) (lf 774706002158518302) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1130485979371716622) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 9445705818034183798792) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7969822183543728963604) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 819750799357165614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438002440724053245970) (lf 8265105209906579554348) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449927727) (lf 17181925504) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 107212853280796) (lf 15570108464) (lf 96216999387275)) (node (lf 134702322573461) (lf 94563234840600) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 12214435894) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 1130538758749208632) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 107214061240366) (lf 8707800042780114944038) (lf 118208171532423)) (node (lf 1564827) (lf 774704902915325980) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130493675550572552) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 6789068426640514777096) (lf 3359007) (lf 3359007))) (node (node (lf 29140078338053) (lf 1597516) (lf 1108013064970485864) (lf 29140078338053)) (node (lf 614467) (lf 8264952079822667284510) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901)) (node (lf 3342675) (lf 130851279847436) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 9664299043) (lf 118757322850326) (lf 13355901063)) (node (lf 61026184060967) (lf 12214992950) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974708232082422267924) (lf 105564793733166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753462198504) (lf 1071946881670430756) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79724123619464) (lf 810734798842003486) (lf 118760409858116) (lf 79724123619464)) (node (lf 65424767508519) (lf 98961281417240) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 963875879145553984) (lf 761939) (lf 761939)) (node (lf 1720445433782452286) (lf 1153029267149291588) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 48932092846101) (lf 98966985883700) (lf 1153040260453302320) (lf 48932092846101)) (node (lf 8389107765) (lf 810733699934355484) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 1098963530357309448) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 118756383326216) (lf 3375405) (lf 3375405))) (node (node (lf 10847144912193109418018) (lf 1008923977362178134) (lf 9076897081329353392216) (lf 10847144912193109418018)) (node (lf 116561454579844) (lf 1134993975838048286) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577847527) (lf 972862741596012564) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 8707836057283482812428) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 9445615749340171108366) (lf 1597575)) (node (lf 12416491657) (lf 1179672) (lf 12416491657) (lf 12416491657)) (node (lf 15772246155) (lf 6715425585324827770924) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1130538756467507222) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 107215269134360) (lf 8560226081394077073430) (lf 42333143932939)) (node (lf 167129056133164) (lf 15033565280) (lf 167129056133164) (lf 167129056133164)) (node (lf 1761367) (lf 9297978767246163886132) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1071947981182058534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004465157) (lf 783720904101576748) (lf 130856380121176) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 116553870311448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 14227767372) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 1130534362313244752) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 107215269232704) (lf 1098987173883838532) (lf 103914386137229)) (node (lf 4228309023) (lf 10469621788) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1130522263121756172) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 936857583271673864) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 13288767508) (lf 4630683653)) (node (lf 15771984011) (lf 86871082893342) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423588720623630) (lf 94563235069996) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980484331) (lf 16846028880) (lf 16980484331) (lf 16980484331))) (node (node (lf 774704907479523466) (lf 878288799225069596) (lf 11140464678) (lf 774704907479523466)) (node (lf 31339638579221) (lf 810734797835190296) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 117659824472116) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 135250333057072) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140551) (lf 1008900885470511148) (lf 9445480653445977653284) (lf 17044108140551)) (node (lf 516147) (lf 6346391615862070296604) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 138552693194836) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1108016360619688046) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 589891) (lf 9445840959008353992772) (lf 999903581552459918)) (node (lf 11806492703664705601592) (lf 9297933719155262193694) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 747682759824424974) (lf 7852630117) (lf 7852630117)) (node (lf 3440973) (lf 9445831918823750402056) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617319431) (lf 9664225304) (lf 1044943975134068756) (lf 2617319431)) (node (lf 130304812884133) (lf 954858788178526254) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 6715425586424339398702) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 137999715532836) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 85767142006812) (lf 16509747248) (lf 96217938911371)) (node (lf 134702591025317) (lf 1135001672419213336) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106505241) (lf 8265096208204882935862) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025498287898684) (lf 1130517868833275972) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963857191810515078) (lf 1008901984982138926) (lf 9445804913718660546598) (lf 963857191810515078)) (node (lf 2056371) (lf 94568469331996) (lf 2056371) (lf 2056371)) (node (lf 106390194929471084095537232) (lf 828747552714588168) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490079) (lf 82472499068936) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927598900822020) (lf 116559171977294) (lf 8560262142076933308496) (lf 10773348927598900822020)) (node (lf 1663171) (lf 819741998432305182) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 9932333076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490133) (lf 7674584201973245181964) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188963496369373188) (lf 1179715) (lf 135249997512726) (lf 1188963496369373188)) (node (lf 34637770711055) (lf 105562780581952) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530389) (lf 11677532206) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753327947984) (lf 1107975678689460260) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114358941221000) (lf 107212987498526) (lf 135253084520516) (lf 114358941221000)) (node (lf 65424633159703) (lf 1135006070465789976) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 8265105220901695832128) (lf 1827037) (lf 1827037)) (node (lf 8658067521) (lf 138003206422616) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330573028832560988180) (lf 1008905279020367907) (lf 891820490707468344) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 819740899189112860) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1130484879725854732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178801) (lf 134149546344456) (lf 3178801) (lf 3178801))) (node (node (lf 11745419399) (lf 15033720928) (lf 11745419399) (lf 11745419399)) (node (lf 126458200121538) (lf 10603839518) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781927) (lf 1130537656821645332) (lf 16577781927) (lf 16577781927)) (node (lf 3473761) (lf 82472901722126) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c042c5ed2611020e041800101094d861ea803507e14d6e1ed935aa6bf1d343ac52f9847a0d9a3d9d2f90f654d760e385ed05fe07ea9adc05307f54d6613a81f8a68709bc076481990321dd2197c2f5059a0cbc9a15357801e007c2ec848707f54d562db860aa6a716a433044b5896a12bc28d535184ee07e2974c5a90d5511ae1ea85c508d60fc2268c3dd25d1133e267850909a14d3e03c928ea69b1a242ec85b2a69711b41f852eb8bb2121c975522787b6489a7efc2ff268520663d288190c0d1cce019802f1fbd10163fb8732864317f40368404863f0c7c1a98320a693010c0779322a5bf071496f5343838e4d0a39ec8330e794d1e009800f02b94d16007815ea687179c03281fa87ff0f741ff534190461d02177c07308050bae177834b05d54cfe0c48545074e1bd490b81b0a67b14cc2a9857a9eff12dc1ff4c2986e20dac1b68c2882cb059481d817521d105960b98179208505860b2801b02c13dae7aa8f7f059e3daa359c107025d1abe359859b0d5d4cee382857ea67321243bcc8250ef14cde0d1810724554cd6241851aa6671a2435641bf869e0d242aa81bea6630ebc18c532f820e057a996c7a5103107760e2803904a60772995c10702694ca609682e8a64f023c0735325811e038a991c08f01791b3e369870c8d971b2c2d186cea47f063491f851aa637049498d5321839e08462ff8210a63f0eac9424583869a0d541e745818b0613fc2c047a390b60d1c3d887a2a63b0c0c42a879790761e5a1fec3db0bb20ff429d849103494c6e29d81a4a6330c4c26541a78316069a98bc5550af54c5604780baa62706440c580baa623116c3494829907e20a2987c08f01c94c360e8823700554c2e908812ea6130bdc0fd530787560f22982c01d0b651da63b4882d904620b2981c2ad06cd4c060e785fb0b654bfe075872aa5fb043c2578464a5f702043b2c76525f320fc3964815902a1e0e4198782a5ef18240fc92f581d62042979c83d0efd4bc600d802101c94bbe20c8d649dab08d41474dff9daa0b246ff52ed88e2211c3eec83b0fb94bae1ed92e980920fea973c5b30daa1a3c28d4843872e0ef2390c8430e421fec2b143ef87aa0fba7e2c03900823f12972c1c503b94b8e034808a8d171b5434552e187aa16ec20583ee8d171a2c28d52df859216f401e81de8f3316ec207860a865f0cbc3b7883d0f314b7635486eca5b7041c09840c3883a148421940bf817e004406152cfa59e158a96cc189073e05040d852d783120e8c06781b2a5670e5c95952d58d4a1a7c2d952d386f618cc36f52d18aca4b3e1e086ef9002200c3d641bd831a06f2254c4a907a71c8c3ad41398da61bb437786890ba616ca099c133002604e21e8c3d306920f42966c05307ed4b2e23080290036133426585fd08051c5600687150e254b2630e8420a58f024c05e440780ee101a962c56525871bdc960c84f0ff11d1e41d8746880f0f7426385fd080d4afe2e783f4a57b178c30652bb8b7a077294ec3dd25394ae624584ec891b12dc20244818902123428d52b7856a0d9a95ac2ad06354ace1b883c0a563041c0b1440187ba1002957c3db039a015401552ad8baa0fd2953d2a70c154aae11a8262a553375c6ea851aa54f4a8c40952a58bba01541fc47b78fee1eda951c83f0ec91b3634486cca5430aec19c44018972100294fc5f325294a7625c8404a53704241b3476d80a20b8c09a471f8e3e1db204dc19101354a6604b80e4a52f0f74200529587ba100a949c5f925231804148528f87ba4a3a944c1e500551d5e9448756a44b193c14a443f887e1d76392875c8f9748943e5528f8c02100a946c1cf04214a2e083815ca40b14dc902528990a21fe2943c12b024a00aa942c23505294a0e2fe928187ba101a93fd26b0ac949f61ee8601080d49ee0e78601042149e61c183ce8e7320cc39c5277870a0f3a934c18b24d11f1e42887c6903b20cc40e52758d121aaa939c535071649c636986eea4df20fc3d947e390a21f8a936c74d0ff51c9639287caa4d748743fd47e990061fa2391c7230fcd49760c5925ca4d30e0c0d352678f6e1fdc3b552658702492292ec53d24b9498e30592618f6620fc409525f831a0644072525d8722069a92dc78f1076211a92cc2350521495e2cb86c8a4ab1c9c4255253813a18949245251909e2102927c38107914936191835b0531492e0e881d306cd492611a8268a48f01bc0725245a45a0efa921c7a90e9b21143a6524183c60e1c131523f821e06f23c6c8450f1948f61ef83e10a3548ee22a8474a4731154254523785aa48ca91ac2ad246708d41c38366a463061c2988198a45f044c0bf522da43a1ea251eca87019e28f2915c1a703460e2409a52298a621b72913c5d907f5201e3b180eb907a1dba074c0e9003203aa3d7c85b077a1ca639487ae8e231c444038594a44b209442b477b90a21dea911c107005548860c681bea43f116424b521d908a210a90dc7a7243321443ab521790b21d7e401875e909f21444275215813a09a2909c3c906960c6a908c337241f0dfc1e4520d846a482e1c38264a4130f04903c84f10a21e9a902c38d034d480e2a1854717fd1c9e3938752878b294c0518a92834b062c0d243c3878a0cec1e15201830e14941b781988ad306242a383990361159e2b484f50acd47fe31183610a35) (ReplayFast.packedGroup 6 0x506e14094198102505e97f81f8a76303cc9d8808aa4c7498c1f7541581de022a01cc039049a4b92a09c03f0592077aa08c06505ea07eaa07c4b927a11f5e3ee87d6902b0a7c40a860ca81b13fc266540b8b2e4a52a04c3872491501e1d59210a80b205c306446d88da0fc2a01c06304ea179c9795401888e286a9ffc04704cd4ff609e870ea7f70e041e493f986aa09a29fbc48b02694fd602085bd0c12204c95192e504864d228a4c5e722914fce3ca8302a7cf0a342fd928ca73b0ec418e4485890a4e7230dc5bb24c6333a12dc36704b6186c9f353f187520f2a3c4c7790f114fbe2b187d10ff54fb615682e4a7d708f42d95261a4c218329f4c27914b94f9e0488240a7cb0eb41e753e38a6a1ba29f0c34d034d4e060329380a57714cc24a5149a2924d2a307d34b01d6183a093c1270221333e01d92ba97e717141f84bdf97be2fcc0a08cce97bf05140a18bdea7bf16ec406471786920c8a069c71701a54f76285857ea7b70e0c0d253d9875a06e29ebc3b103714f5604980ba8e7b0abc08847178e7a1c5a3e7c7cf0f69183e408860d8c1e161430653d38aaa06ea913c491244d4f460369296a79f344c0a48cd0a79b01249e5c5cf07f148ae915806d21654f267338e690a3549361d7924ca78f0d6c19153c588560fba8a4d2f525ed45168a4840b22894ea604992c8a69b16e4303534b80c64ea299bc5e703f14bde2dd8608a5c317e494052dd9022181a123c247057e1e1a95dc42b25c148ae94b90b2a3ff17541fc4851875e0c6a422c0ab005520fe38583d0907b0ec441dc555244120d629b8389034d20ce29b81a2904b17cc9404465a47a1192411c18b266d203e0c5922a901b179c97b480b8dae47fa401c05b2751200602f93588fef0f6c9a647f5838a4aea3f9c6d325b9030e22380c28333061c0cc41ad831206b20d9c1890365076e0e281da83c307140f041d9838a07620efc1c503bd066e0c3819a833b061c0ce4195830e06520cbc187032d0fae1ea83ea87db0f541f643f387aa0fca0dac189036906c60c481b0835f06240d741f5838e07d20fcc1c703f107de0e381f68f63103c9a547618f621d823aac7b10ea91d263d887488fa7200c3e947df900620023e1c8030fbd1e9640187c285571e94155471d8f4a1c7239ac7a50e691e7e3fb879e8e371fdc38d47c1904a1f023c7c83b0f1d1f4642287d08f0f21143c347bd908a1ef23eac8510fa91e4e42887928f3b208c3ce471990461c623f8c82310691f3e41987ce8e6f20fc39b47a1907a1e82387c83d0e1d165640785948fdf20342ca47ed9016165227ec7f509f91f5e3f884fc8fab1fb427e47d38fe613f23e8c7ef09f9115e3eb84568f431f4422b479f8faa115a3cec7d308ad0d1e3d083468f131e7c1a347878f3a0d1a155c78905551c663c382aa801b1c6400647178e2e0032387c70f00191c6e38d800c8e3b1c74006538b83164e2a9e1c5f907fd4f0629b9316a67b13a499e42ef87ba0bba988c6d5262107762e181dca5fb0f8497e4fc5807a3f12964c3df25914b5e2a792d6a59b0f6c96653bf8756493a200c07708014ab61ed92aca57f0f6c95f529d80ee4a72902c18b240904460c781108d271b54349424183a20902210c3df084106860c581a08347062c0d141a9831606a20f8c1cd03e10fde1ed83f68c471b5c31146ed8da61bb2375c6d30dd51ba636986e88573074c15c41bb831a06ea0e0c18d038106e60c681b88de31b4c378522986fa48a21fcc3db07f10fd61ed83f4a4f701e493d52a587b64a92417c35b06aa0c6a3ccc459099109b6207879884cf099c1a6826c8e2717f494a45939026204441f883d0e2620bc00685930d814d2e01f934aa77b01b49ddc5f925290c861ee84b706414ee62ea936ea46b0ebc91a47538ea60d1c40187a0a76f1fec2b053b58a02132297bc1c704ee4bda9d9c09701cd1e6601f879924c24d2a9d8c01101cd3dfe2fe8f7ea75f1fec3edc8450fb54d2e1ea85bb26954eb692183ba8d9b17fc18886cc88cb1a2c28d810f08c94cd603c927c891f123c99a43f187aa0fc29d5c5b90c1507ee0e381faa703071c2f39380842301d40e7831704214d460e393508fcf13f43f3883b0fe14ea62f39358a74f024c28d53a580e64a029d1c5bb0bc61822996c735265a18229d0d32d0e694e7e97f807ea6db130c9b6537580ee4dd29cec47f0a354b162f9840387ba01b420148098a8a4b123a1c4e1166100262f486150d8220c441c883f0f4a20243a185950012052a40dc83f10351cee41e873aa73709442e0842f26f54e663b7829ea72f09bc14f52f3838e4bca9adc5cf0f3712249ad474190a21e6c1a347318e82208c3985395870e0bb29acc1c726b14e4e34486c6a7231e943a1538f87160b929b5c04501151dd6360936b0ee9127624584f289331264280849ca71b0e0413143fb87b60fea41bc8370d814e2e29d81a2a5e707e4151876fa5e61dba9c4c34d051d4e1e2cd86c6a70b0ea418c834b07911cfe41e873ea7070be4360538185ea07ea9b7c3db26dd4dfe25d831302c14df6170848b0d6102160e38084a6f7185431c537985c204ca9bbc10102954dd62f9929ca6e716942d3802aa6e30f742e5936f809e0fe29b6c4bd0a3512361ee85f109194dae3d28838a6d320fc4048594a6cf1b049b2c82726c720f44175309838e)) (q (ReplayFast.packedGroup 6 0x39ccab48da49ce709341288e72aacf559c13c82751d3d559e28c850f0a0e14546df941984ee4aa275bc191031a03b249ac34f06c209a475b89351b191f361a7836104d21f3475b8d8d1e0a24d672e8253031e064449a842f2af23a9a782c18f0322073401583dd1d5524ee74482751b891f36782818f03221f3412782511b0e0734ab3493983220634076826f283123c697f80808f9b0d3c1b082692ae63c14abd88f1126a55dc22180c50c9e063c1ab8191031a24e4ac081cd0056167449d88f503e2153c20e9211088224b43e683990ec206caac0c66b045555f61cc83be926b063c0c88933126a00aaabbd577085a10a46c855779b3210bc76e4939831e0644abb8939005624ec49a957d126124e649c8933125e55f62228e3c91e30d840c783570322063414789212afe00ac49c88f12afa24caabfc18d127624d447a957d819e37142178d7aaaf706440c7957987b600ac2cf83f8aaef03cc92f4f05831e0644ab8802b0b4e4a54782557581e6038aab9c18f0322073c01583dd2ad63c12996c5bb265955c61ee8f04a54f4a9c3fa556f8fea55b695188130c0d55ae1ee83db1b2a094449a842f1db124860c781911242247c0155569849e361aab3c02b07ba3652ab2c191031e4abc6c8804700a2351c6be84130c12205c202808302e6084c6c747f38a720e2c3f955638146066aab0c4e11515557e22385210146066ca3f94feaabb1c0c29192450dbd556e1008602aab31b5c30e851aaaaf07440e7828eaaab14ec04b808f0a360d440d355538a4a526aaa8d25d00965482aa7c15102ae00aaaa6c545030e14943e8554b840a08aaaa4c2e3052d551e11d8294a9ff1484a7f55458c8a18fc2d955438d421a9c2d955418762155c0ac81bcaa7f168c2cb86b0aa7b0ec40aa81b8aa7749b42b25539836654de3ab8562aa6b168c2d285a70d624c6c0155533881a3e2aa98c1fd052554be30c8420aa5b021c07e552b87221bb223ac45509b211d2a81c53d2a05548629e9520a99f0db414d952aa95b0d341a481ff299d0a5e2ed81f085270a5c1aa8292a5a71484a5692d2aa5708cc12b55298c4a49c2a93c1fd063d549601585ad0841548e1d781fd105f20bc148552187220692a89c5352a25547e1d5829085071dec141551d8df60f42a8dc461022154661c29270aa2f0e1438483cea44b15441d386bf244953e6a7c8846aa2b0e9c2a886f6a973044ca5c550586f2522434c8755109a5412a89c70924e1544612282d0aa1f0c3c03a928a879b0dfc1e6522582921be490b81b48efb03149124287850e1d7c3be42c385860672a41c5332905543608981a0aa1707f414855098e0e0f42a83c5db0bae1bc2a82c6330a5a1b82a81c39124e1540629692d2a9ff107421a54fd8aa615faa7dc48b09dd53e63ee8474a9ef1abc8fc54f58c8e19042d954f387361bd2a78c3770d321b72a66c38f299953b605994eca9df078c17254ed815a00aaa75c1e3044d53a615682e8a9cf17541fd54e58d6a538e09d831ea9c3080c18c54df877a537691686dea9b714d437654d9883a10c2a6bc37724b61b72a66c535299953562ec83f8a9a714dc0d254c9871a5322a68c45d0221533e06d828ea99b1c14a5754cb8e0a52d2a64c53728ed531e2a780cf036953161be85310c4a1b7aa61c6e304c953060f182e6a97f0e04a4854bd88b2132aa5dc0b524b952e634a82e8a96f02d40d054b5889e1602a59c41d088152c608982eaa95f192493854ad90961f7c2af54ab80ee4a2aa54c27506011d763ae8440a94f0e14a4854878766521aa52c3a70dea528e90b81b2a94317f41ff549f8a9a10743e5549d8cb21bda21fc54f029210fc0da549b8232066292dd25b05a5526619b83d08f971bdc3e58440a92f0bb4a4ac35b04c9524e09681a4a9230eac1e7548f8a6e4f6aa46c6bf0de9522e1528740858b0b1412c54838aa6520aa44c3730a4e028c090819ca90f037441d54858a6615f2a41c4e90af9520606e8294a8ff1f043a847e98fd22162a3ec5fd08051e963d2884aa8f7108428d54798c664b4c05188490f8210d2a3bc0b5034d51d619a83c8a8e7014c8ff520f87520cc49075471866a0f42a37c48b0d5d51b609d86b5063951ae0fe828ea8d314dc93454678a6e069aa32c077252d518e2e48038a827016c03f476582e6504c3b28082a7ef041c02593f6a44701bc9115461820e4abaa2fc07127cd517601992fb2889516e2ab81bca8b316f4304545780e64eea5f9c46f17e551562ee936ea8a71d043c582d28eef179c305471587060f2213fc1470e2909ee2de80330bce016c396872b254603ac3fa81df10064cdc0fd82a506e609ec13f87410eee095a236c031082211b2a28c5c7059e01fc3b281dea89f155c910544d81fa02faa25c3670d1b1a3415c54498fca1292a23c04f07ed13162629280a88b16f401c54338bba50caa21c081280b1014a0254418b7a4cb2120c24106cd187e30f8240a87f16a42cc86b0a87b16f42f192a7007150ee017943980b60202a1bc10705ba04d2a1ac4b924f950ce02a83faa65b4cb40405431896212ac28d542f82f2020aa16c489259950ae2e7936ea44f014c91353518bd64d42a14c3230671509e2f58800a8470b2ca11542580ee4a7aa0dc5eb005e506aa11c5c703bd4f162e493c4a8430ab418e541f8be60bbaa0ec5eb00be) (q (ReplayFast.packedGroup 6 0x354409b86b318c22d9c1ee818f03220734957802b00a211ac7758def257a00bc409881724de101439c956b18f111ae1ee802f08d6204c40b926f080a31ec66787392ad6384a235d3a325ee17842f2846b1e7d3186a028c6098f7063c0c881cd255e00ac0288df5199e37ba63cc18f0322381470992af199e3832630c02f2876020402f805d2ad6381c40f8db496cf0934a22945d0ece016c02e8783053e09bcab58eb71b691ace6ce8d950d66361c01994050102017436646b39b2a0f740c78191039a175c957802b1b2200b40288d7d0d661ce4366d56b1b011ace396840524de205c5f993a325ee36b46d485e50bce185c6d88d8b0d124c02246ce39026e181472181dd0cce38ac312848d24be38ac1b0834f06ae0d7414a8a592ace1804946927d253a12dc18e8213066a098c53d829b149512360c6836103160d5c0c8844f252a3c4c300829101da559c5b38c7d18f231ec11581e903ca318460883752abd11ae25b928084db12dc36641379c56063c0c8813708d6351c6b092af04da3552235ce351c56063c0c58191255e11ac6c385bd006618344098817254610140ef8083057605bc0ba8d811afa014c359446b84da06440c792af280a00bc0c7818d010602040bc816f00be3984702848d1cb109b6a2292a32af104de7159405026e50bc93080350b760f8c3d883f108d6119c717808104da017c0c58ea126f2379a136c08302de063c0c881cf042609b46f880572ae909b60c5818d2a1e04cc1708e1c826f50bc6a38d5f026e17842f285e71af23564188928d042609bc6aa824d102904de01d85bb031e062c305826d1026353493792a307e211aca3184671aee35541708051026d50be2dd818f031655dc305826d1026205c93792a3080a50bc6a38d4d0076518c1f8846b1aaa119c6bb805105c604daabbd5772af3204c30655778bce063c0c8926f25461ec43068817080a50bc6a38d631ab23534a3181cf1aaa0144abac3dd005555c630b9300aad7063c0c684b902bd4dce2f2860a9e27063c0c893729e1b16843264ec78dfe33120eec1dd1c551f362158a4c83bb0774724473980ba059c03f446d811a029a0eec34f06c209a43e6846d03ba354439c80491c6a0944aba4739a77636520eecd8308da1f341a7836104d21ce401693bb04a23c040ee872d0ee21e0414f826f1e1a014c6f88eb71b8e4d2ca098e8b02ce05cc2fd928d1c1e0c3c7634f0d9db210bc2098c3c83bb16dc28c818f0a1e141c28a819124de4a8c0ee93c9255e3b64217841307dd3696a02943a8e7311b43e68da52af255ac2e180390ed610143b38739103a1d8c0e2825100fa00b41a7836104d255c403f957701f2515c77c8f0d085a19a431e86db1e2555de016818b149a2894433842d2aee027c029870f022a37d2ab8c00500b6029c2169570aaf319ac2365575885e3122ab5d56b04a20d3c1b08269189155ce77c84171df955ae016956b00a610b42e180390ed6101495f84870cd637d478a8175282655c66e594571df136962368251069e0d84134818f032236949578c492ad719acabb4da584a20d3c1b08269189210b433590b4903f06440c6828d01d9202e40f87b707dd1a06951878088db0d841ab846d05220a5413787cd005a202c6d286810b864b94ab4c7670f060a7a405c36106ae11b4148829504de202aab2ce0d1d8a4dde1879346901706440c792af2aca4ddc4058f08aacb202c6ca537784a20a7c3c0881b27363b64405c60105dd1a0628c850f0a0e1454340880a9827063c0c6817302ce3984702848d861e0572236c46d091a388a492c5472a71202e17793c88d031804733448d891a11b47268da503ba1d9c3c18c21032206340768db8891b304c1a7836104d21f342368e4d1b4a141c28785190a2a202c0168d871a8e170c972876301d612346c5805f26a1123630a8d870b8600b497292a310261dac20287630e7e071400a801726ee36842fa821b1b1e24946c883d5091a1c4434086130b6512362f48db11b2a1234a0f8d9d1af605e4a0949259b1e361c0e28015002e0d3c1ae80530b9e35f417285b305921a044928c0d0cae1c429bbc5e30c12104c20d8d911b2a3674029943524fa49ec6be8d81093e0bc479ac05d02ce4dda609cc131b053c160c8818d2ae9304e3e68049069e0d84134846d1c9a18546d28191031a304c2e181dd0ece20743c1939b0c7255dc61095751b89308613c829e982701240c8818d1cca10bc60982790112038c6de493581da4aa2236ce4d0f9a0d3c1b0826900a2011c0c8818f255e00b40f4846d04a224d46b08def18423a2474dc2770bd6017c14f8e738ede07e2610c191031e4abc10982171d8a3b9c0b985e318424d549d0808298430d5c1ae841b1db23b8c93d927d0c024a7425b831c926b09440c5842f0b824e6c6098b571842207c13b87b707de0fcc0908de71a9a085c2098df888db01440238191031e4abc0168d911a8e35f42e0846d1b16085c6d085e32ac911b60c8818d04ee17ac02f81f90ee21dcc937840508da36740768d7b282636540b384011b011f36724834f06c209a40c8818f0f9a0734015956b1e091f363e6834f06c209a40c78357032224d46d28e730522073c4a2802a9ce736940c78191124239cc79a82771d36073cab8802a9ce724840c8818d01da063c0c89567039e00ac1ed957e9b4b) (ReplayFast.packedGroup 6 0x9347828db904f231f209bc59d0b3e00aa053c1dd014a19c46c18191031e029c01583dd03ba00140528e2b069e0d5c0ec86670ce61dbc10c8215079611b409b892c8edf0d840c5835705223c14ab388c71242028c4ad41d98322063c053802b03ba00140528e2b06c20d3c1218263042a07641ee8f0083b30f741b083570cce0a447828e8b1b8e3c249a5876f1841029e0ee8005014a358c7158361069e062c1ab81cd039e098c33386710ce60a447829567124225544628959014e028c6d08da91b66103c3798d951b3a0c846d840a5800a02940e781d91c560d840c7834f0322086410a82630f0a1edc01583dd1df11ede85a8ecb069e0d7402280891bea0b941648a4683b3001405281cf126a38ac1b0818f069e062c1ae81911b06087410c821504c61edc1ee802b008a022417281d90f9a102c0538def144a283c08c8a468f9b3b9c737824d0f991ede3db8f009277499c1f747b78a32143c28385151db2333c3dc871f288a4f223c2cd99049a42d2053c0a71b2104de72a83b91c5d02960528137014a515c71c446d8a32143c28385151b2a09349e440a5814a38f40028e2b03ba1e1423695670cc632946b094450ed61edc6b18ccf1275358e2ea804907f135866e882751d2d329672c82751b7911b63c2835706c20a3c1a780a504c6062c236891f118a028c4ac446d9c7a0d5c1b0828f000a063c0c8807f08da00aa63ec089148924d60c7819107b60124015478586ae0d841478e3d000a38ac6ca8d8b1af609d423687379e264a52236c08914b629742228a5883b32a1451680a3149504de1b0835718f9029e1268e64814b06440c781cd000a011c015807f87ba38e2002cca51ac23be403f8d61000a3b642158d94800b01fc2368d63126a111471581371ac23c040ee851906c2063c28783570a0e14540c8818d07b64abc3318d9527923c2412680a708721e043c28dc70e6e4a8c20280ed03b202040418291000a073c052802b0232014c6f84d63831e064436692af10cd24d66b08d951ac201fc2158ed91c5635841b0818f069e064495782630322063c95785190a1e141c28a93c9049a314203fc07f08db35846b1407f83ba38ac09b8ca51ac23c0428c818f0a1e141c28a819108da1034ab98d951db24d6c9578df12792093403f80a70153198c78440a783220634610829f2686371a03fc02f0f021e1439b92a3080a029c05481d9000a046403f446d9ac236546b5846d069e0d840ea8263187911b66b085190a1e141c28a93c91ad600bc71581dd026e358478082171d16017c040872d0e561cdc075846d26a2085c331851906c2143c1ab85070a2a06440c68291126935ae6b9872b01d638ac12681dd026e35847808d6b049a399c3318f0926a2085c7454d6b826e35846b58f009ae738ac12681371ac23c046b38d6b80be3a2c10b8e669acf00bc04043ed8f660fb26b0c137253e39126afcd5f1dc6103478a4d5f8822105c76e4d599bee05e46f54d5581024bfc9a84d4f9d1e10347444d4d80be4e7c9a84d4b9e3a10347754d47805e351c7478e891cb2518c93393c49a8f00bc02f80810e5a1cac95180eb26a239dca318eea994b04dc6528e449a0f063c0c5805105ba04ba652c67103b931f61488eb690cf00bc01a8d908e673b642088efc8d9b00cc0178d868b270144aa4413783ba164c33381dd0b26185c09b8e2b06c2063c1a7835d0a2a064463d83db0baa4abc13186cd1a8e35546b3824d082a358c6b585f928ae4b8407c84b710ca16cc1fa864d0d3e1a4a366c34f06c206440c7813718f64abc13185931c56063420d84191e2a366439990b51df20714126944528ae4b843b1876b01f2372c25c840510ce28dc046805b1c264ff4a094593826e063c0c885930d9a4abc63dcc7b0826106476e4c7b9ace102c6b046cd8b2604dc7158191031a1b346a38d731aaa0934a2287670f06308414f8d4b04de03fc07146cd831e064420d841308323b7478a8d990e663c7485a8ef907b60934a2287670ed61e0c202829f04ee3a3c0e794350056384c02987391be9164e09b8e2b03ba164c63d841b082631f46ce8d871b22365401985d528e60fd46308d7d090e35ec6d6805b28a2059c3664c7d98f218142464c798a32143c2838515279231e47844c7b8b2638ac6a38d731aaa31e62f185bd2ada51122c9c137031e06449578c791a8e35cc6b085e3081e358c6b58c611a9606440c781cd07ba00ac0288d4d011a4abc6b0803b0b760f547bf8401252e4a546bc8d4f093e180403081011ab2181c17f859298f306440c792af03ba106c2098ee31dd63b643398ef707ba3dfc3798ef298c30d841ab8191031a03b494882ee971b37546fd8e19100604040b38e9f02960bc49464b679e4e4e8c77146b380b601746e7929d1b691236947822a88d7121c1fa41379c56354409b81dd091a1acc2358b670c0a146428785070a2a4f24a2e943d00be016c02e8f091d16371c70793e7061e08ba5b3c18f03224abc76c8ef9039a063c0c58191199e10ac3dc89b7171a1cd401581e90106014465281191be111ae6a881dd1c5604dc24686b3031e062c283851503220f742358f1516ce39ac0e692af00563b8c0288ccf085612546fb87b9171a341c08d873501052d9ea2e943d00be016c7938e93103e373a235c1dd1c5604dc6a886b316ce388c24681dd1c56)))) (q (q (ReplayFast.packedGroup 6 0x39249dc8e890106017c0408ea72ace183a0c2ce49013a06140c58191001e016403c8073018209848ff8e6501023a2413d8dc480bb09b471c80d11c92062c0c883e300ba1464007805900e61b3433380c104860984040870f1cba329430746cd9d5a1c7c747451980ba09b472485190d67199c747805f0d9a179c35989390e3f372c47888028d9b1b34724451980ba16ec1f1826d1c720f74068807d0a323a0c02f871f009a08aa38fc18f0316064401580c1039a090c3878e5c8a33020cab3851900b60204307c72b080a03ac40b93371a0d14666df851900be2032041c07d018a497c28c80f10bc63a3c02f88c680bb034471c83dd148e013402585bb04da392402e80831bea4e8c3338dfa810738e41ee8a4701a2012c02685bb00ba01e4136807d0316020c396872b24de4a8c075873f07e21ec4307881f0d6642d43fa824328991ace3338e488c1f01e41ee8a47009a16ec609804b00fa0d840c583570c1e0a5493d822f061e1acc72e81df02422ab2359c6010d6601e49d18b8d093e49f2307c0c50c1d020e1ee8a47009601342dd805d0c0201e4040808300b605d4359881f0c1f4e8c28cc5190a1e141c28a92a9199e3c72136ce3901a2183c40a800f009e012c0268a251c5631e440f8d550b7601749d192f71cee37ec2f287651e7e3b44188932104de09b43da87b90f061c7c15181df076e4a82136d3a317e61ec479d826d16cd0176007818d1026205c93792a3080a0fc4040808300ba304c6ee93772ad63562609cd83182535560c68e651bde16f477585e30c12204c40b92a3080a4b7c39c956498f3013c026804b07ba39246aa8e651bde37142de805b01021cb420292a3102e077c30482cf0bca178c7778ef318f23baa6aac04d0096110c1ee807d1c92062c6c380fd017e090c6c6872d080a4a8c40b87f527464bdc6f185e517e635526c6c08100b636e26c3c18d0f7249bc39a881301024bdc02d805d0bca36d46ed8317268d360e08e81de9aab39dc73f8e7b18f3185c34485d32601289606888150096003c3078e39144a0204041805f00ba379c703956b02ea3a4a512c0d1102a0134025804f002a183c71c8405102e31e46aa805f1449355620288170e5a49bc1ee8e491d12341c6f386170bf22fcc97b8ea10bca174c75186890b6531e67328e590b761dda40ace3907ba291c30780d1031606440608243102a1fd43b58405010224b602f8e26902b39240c8818b018209841ee8a471cba396402f80810e5603ac401892d266d183e71c83dd01a239240c58191005a00cc63c8a470182090c1308e590c1e2054496cd5504de24b26b9ce651bde175c13081f105ba08b263cc18b032231e26b0c243018135560c5819108da36f263cc02d18f1333e078925e98f300cc72e846d84c20302068ce49000a003c02c80d108da01c46b08c79199e362c0178081080a205c8ff8d06999f001423680711ac239240688c79199e35540178d949aab179c0028059001e3924040872b080a03ac40b93371e1209dc8ff92f71d4d333e00280591d66368474b8f2f005e355263ccc79199e3c026b0ce49000a034402c86671e02365477c802f0832510a236c0d108da3c046ca8dc71b4a333e20992a51db11b363338eac88db034400280591c921b3463c80810e5a4a8c7808eab08da1fd47334c799d563c046ca84191df2199c63c40d1800a01f403c80d104551fde75984131d4d0346002807300f201dc02c807d1c9208b40688667254a1fdc75c8ea71d0637047598d8d0826506a3fbc7f7199e37546e88dbf27be3712667cccf0e56101407588171a0e200ca138f2e9a0f3a5c74f93a31d111fde95288670fee35842098e891c1a341c4018def0ee6101439c4d618fee219c6d08e151d2e35846c147f79ba2104c6e240d180fa001403c822d06ae01cc1b0828f00ee016400780f90fee35cc0688dd10832372a068c07d1c92361c20c8c7b0836384c6cc8e8f29ce3c54017808d04ea12240688df50e561ce26c3cda11c2a3a5c6b0802f1b070234068872b1a0e1ce46fc4d7380e601dc03c80591b06368470a8dd11d2e35846b94d8380f201cc6c1956714b135ae6e58e131b323a3c667802f011a09d46b54d83803a392430b85d7003e17e42d9807300ee01e402c8d831b7e36d46bd85e7005e0204395840501d6205c7ef86091bb616e43448dd89b0701e4667872b01d64d2c7134ccfa876360a3fbc00500e601e403b801d1c923a0c6e08eb31b1a382475685e7005e1064a0e943b1d721cb439584050c2e17e493780eb102e333c7ef8ea71d7e1fdc9d58eba9af349fc36f4d77801e010c0024137831e064409b4d73805e50ec0468d6b81a21caa63ec27502da0bd4a0992ff03e931862ec846a98430d841a7818b032202ec05f804d04c9291e0c78191039e01e4015473b80960302387c5c900824bec97241c7831602fa068c1c70e7603ac0fc81f501a216340a3870e944b10642f3944092b709d452d493b8aa206ca496c0731d6d248600780ec8f9f1f3c1f748c798f64cb476e48c5953e1f363808a828f6f14c41be86de8f57486c1df47859b8e10e4784476f8ef21eaa1e2c4391b5107761e28a3483b355a4a2240a784ee4e649a840a58082172449d9462800b02940ee834f06c20014053804704c6199c71583571b0639340ec829518c238e20ecc0471c46) (ReplayFast.packedGroup 6 0x1df449d4e6ba4aa172a733d21d0e9a14c42e586df013a1894a044e658dae08e41b34e618c9e19e272ec841109a201c6d94e598d2a351a307c1e30c4a1a543074e558a621b7a722d21d0dbd390e0c782af246538f6298837d1c7a06626fdc0e11bf538f692a92289c6b533c717c7790ea138ae0f693149c4f1a5436e4e23a442023c6e54283872e4acc11982830f4d38766a084d91a79386609181290055385635582ea9c27339c1958b3a9c1f490c1e04e0d87124ca2704d54f0379381e1ad834d06c2379a702c35b069a0b9a6fdc0df005537e60de923f02c537de15886929beb0abc0154287a5ae0e8c1434df18d2a0bb26f7c1ff01c20a4a6f5c1a51bba069a6f3d24b27d60d9a6f1c399072a2f826eec04b0179376e0d381a500964c8a6ecc1e304553756158836684d709ac1764dd1903a1d9a16ac38705a9373e3d592d89b9706f4910806f01cd371e02783fa9b8b00840b14dc38d1e16ca6e0c235070e00bc91b82629b7f395491a42d584ca0b541b34dbd8d3a20b43f64db9825a06a2512c53b144936d61ca92449b671ca41df4db187620d9a6d6c779299d36a60f1868d05c9369611c862298f30e2463c4d998292152c0d84d9584761b326c7cd830ced09ae1ad826a9b1b0ab49ce4d8b871206920f7c38703de361e11a82649b07197432f85b2887f0e7c21f4c7d80be31f26c0c5e726a935f60c595549af70dc4aae4d7787be54926b9c3792abd186e205861a9ad7102c8a44d618bb20fd2387c5410e1d357e2dc93729ab3036ca964d55888e53fa39cc0310e71353e2a894a49a970dd4a4d4d47870e5302683c06326b11e7e1ec879e8f430f643d0479d87b21e7222bc3d908ad0aae0e582aa8e33072c38c432f82d20cba5b3c37916cd231e2a888c6902b0e8440a45cb86fa172a667c0772ad5329629494f0898b17e42624c7b871a51da63cc53b292531a61ee8f7e878b0eb441d435d8bae0f1216bc2d706b9304e1c2951297e714f4a954b8d874e48644278551118e06c435a813b09992d9e297956294e714bc9d69562948f14bc1df92432ac528f695293b904c528a60d39551017928960d281a7011e4a1a4adc20300ce08aa49cc12b035124b62a88841109a486442787290366545413c92b2918f0e9c37a487786fa14c43a6921d033252e491448678a52046c1be8198903f07f499848158a925232403c5512432213c0d882f90de912f62fe84bd2501200e38085450ac520063fb85b30daa0ac491947f78402197c92c47b9828215a23dac5410a4a158a254c4a903611ec61aa8785869209923b9c54b028606c23b2c70724ed1cfe2aa87378e1615fa399c5630e3f4b0437a470f89ae48e2366c3af28d51ace20e852709f91a361ad834b03c60992307c387292a0b9a2e5c53103351466312867a891b078c117446d8d7e344a1e2c04d04c207c21aec1090d190d5e02f933684ff01a4958427b828605145f14083831e0644041426d8baa11aa068c2bb0d5d02a69ab9294805f00bc71c806d1aee1cda02eca3d14b100be0178d5080b301042e492e4805f39241b0818f06ae064403e805d01a238ac054827f005e073c3318f090ce209b41ed93b9005601c414a80f906ba09e46e3402f9c9201743318e4901a202a413f80591d1638ac7848277005d01668ff8732805f3924054827f1e120d841ab82911c56017403e827b04da4ee49ad800500b20d7407c806f08da1dcc20283c5005e00c46be446da6a23a2a1e2cdf10e72383a1aec18d01d229743c28ef884ff38ac068805d1c920f74523827f000a01cc331956704f60d5c1b0828f00fa03e4530427f80ba507c724805d0cc60174a1283dd01a2291c715956706ae0d8414780a91c924ee41ae827b1a9e357c6a58f7f064638f42068dc51c1a3bcc21c82ff18d102a6724805d0ce238e405480d100ba39241ee8a4726e209fc4968e3507ba06440c7802b039a062c0608243091909fe054805d1c924dc41ee80d1148e38ac0c5819100b2198c236827f0316064473b8eeb1ac21c3a13fc18b032235840538e590e1e3a22054ce2b01a2392402e85cb00fa0d841ab8005003e14640548a4700e60fe413f828f01f2198cab38d4714ba0f146bd40a981a238ac002851900b2392402e807d1b2a00bc040872b01d6183c0388e8b26a202a2307c36106ae371c07c86631e121e1414a93e884ff034471580050a32016400f8e4900ba172c03e836106ae291c03b807307f20a3c07c886701021cb4110827f1b1636046bd8c7d1b1d09fe1ae8357063206343078e891c0e36fc1ea842b011a21dc51f827f14e5183e366860f1c1a1acc6da46cd9d8a370c359c42b12b5183e1ab835d064a0bd463e83191b8a10ac539451980b2007c77c8a4700ee01cc6b5448d8e1e388a1f1c01f260909ee724867100b903460688e3884db3b642068ef8830b0614508811b14510616090811d14150346007929f00bb01f472480d100ba4ee43fb8e45082631ec76c8185001e0134246418587ba39240c58191148e4c4c0608e8901e2090c13085e71b8a39944008033100e1fd2041c1cd009a00aa02ece4501a201f47248e3907ba01740168035006600c452393b91ae501761368e3901a2392402e818501061acc72483dd148e013c3338edc8107034471c805d07ba020c523804f009601346aa408381a238e4136805d030a)) (q (ReplayFast.packedGroup 6 0x1ebe3d78814879b48b442142bd866e0f3212ac5571c1106b60c382bd04aa06720bdc17b285e06b2a92c3810756549249cc53b071a02dc49c53eb87424faa5d0c119174154ae1d7952aa29f027492e42818502453aaddc36b05a556e61b886dea4b74974aa88a292646551a370d25b0dc10a5e1008296ab6f51b478a52e78bfa4b9aadac11d08e956ce11983730f0d3b2e15283291d951b861bb86e0a6a7168c9a955b186520b4aad7c011004204d2ad6c5590a3556aea909551026956a61c893e4aac70314ab14e89875e07f41d38551103e3a2418d55a787064f92ab2d565198556961098262a673008c00e9338ab470e3c1b355a183ce099aacfc1e704513c9e3098f2681c7008c00e80e2ab3b008400d80e686070ca4181559b8c4a099aa45c39d291556666a5839d0ea70a943a954cf86ea0464a678d4aaacf340cab38ce6ab2f044c1685443874e510aacac2b50635564e0fe83af1de5564633b82170525563e0fe83af24b150761cd941cab1b118c349558b9b661bdaac4c6d5056e0d9aac3c021002602eaac2c0210175560e90c884f0ef955fe34c8529023a535a697c5490a9a34baa3ac3a928e94fae2a493ea974304745d0557baa2649546524db386fa36caabcc32d251e352a6d9c85310b6187c6d95577839a073c1145575808602eaab9c145023d55ae1d6956987020f3aab3c32719850a5e114829704595596681832d1675558e09d86b50c9e49320cac1190329557e1d4833507954bee2f985b28f130ec497d425585920afc3c48254857b0dcc15e555d875a1d929bcc1fd249920be1d38551075607f419a9379105e1d7c37d885907960d2c1a6831b1d4e0a42417c3af03fa0cd49bc875f10b2231ca8a86b50c9e20ba9bcc335074e154449d81b1018a04ec98ec6cd06b6207a918d3790e9d187e1be923085170a2c30f52138e961d3c3a0878f2a210af63a587510e821de415e434583fa0eb49094297808e0a5a15ec345057a095208fc3a10d7e4c7440a4117822e047c38e4245848a0d1aaabc32919cd5556104828e862b0c54147554985660d9aa96d35f127554ae90c884f1cfe0d6c3be5525846a494c42987590ef948c63a6921d24620b34914551386ea14ac0908198a9ff0e541df525386fa14c43a6921d24a51df61d3877c9b330e7c6cc54f18b2e1ab2929c5cb24a61b7aa70c74d0331533e3a7878f05a153063c7875aa973173435654b184621d02a52c3ab07953f36298837d1f9a172aa51c3e107b6124aa4ecce70d7e3502a4dcebb292b4d7c5b3549387561d92a46c00f026151de1c580172a860ba402882e6a8e70a541488071261d51b600c800f017946563659194a8d74f9c3a548078742201c3a5545d8aa20e9c0d8545187161aa429c86f0a89b0e9c403493b874e24ea762cec51675384e7098d02a8870efc90d8ebaa8830dfc983543d8d2a52c2a1dc22305d550d632780c5052550be3a3875aa84f01d4149541d9d1e1bdaa0dc1d1039e0a42a04d515074e1544a51533981ca555a12cd33904b15016033930ea7fb080414953eb8d7e1be297cc6d725f14fa61449330a7cf213c9f3864f2a294f9e1cf81892432213c49d82fb018a1d04118829482ab05540a7802a85f70e842a888c705f606c26eac6d51ba93a7e0258e9ea7bf003c0735291a5222fca30fc0950c3d4f266a293c58dfe340a9d5c4610a354e7e1c481291d3d3b4615683b11da14e761b683c09c1b1aa470653998eb64de63a3817ea6e71a540898474939f27344e7802a9cff15441d39219109e39fa9b8c3b106353b8e1d88ee29b630ab46d8535990b21be29aac229045e01ac9465343808a04c2717c39b0781095e7178256a66f056486d532d80de0572994c23304a94c862ab81c0a62748b41e05305a45a48a297fc3ad24414bee2ab815903814b7e2ff86c8a57b1c9c42c52b39c5e09527e6c7551f994aa61198752a54319246c3529185c25482947d243077d12a622a854b095149de2959276a4ff14f4a9082e10de11f2e2a687caa4fb14ac1b7927782360662933c06700d60a3a16ac6d3070e0b54132850705be1bc20f6c38703da3b72930c55702ae070291cc3870d4e192c3754e898d6a04ec74452378e0e192433b418183021d6a919c37d24614526114866f07a13a0e1d385511d065452779c3a71de5399e1be8e66a1b70ab418c41818e8e06027e6c84d0dc13dfe0de806f24413cfe420884f10293cee85f90070502436a797c06902b93c9e30885b29e3b0b941ad82629e2b010c0454f098be21b22782c54b074e20540a48e829e030e1c0f6812905c93bf603481629df3010c1314ef3846a0a3c92c80c50c9e3b9c49d4eef875a4842775c11305d93b9e90b95149dc70554a7041ef8c8e07ba76ec0b704c53b6626c92389da3056418e4ecb82820c0a762cd1509ca34f26dcc53b1b713afe09d83229d77154496c4eb98a5a10b436f4eb7872a0cac1df4df1822637c23b4c7690d393ace1ad82ec9d5b0dc436e4eab8d9e395a5aec2350716192437882df04c918f61b7836d16b918ee9d681948b0f18f42c3863a9d4f1ad432786f89d470274750c1e304cd3a7e0f482e49d2f43b485782531f993a4e2a6949c9d1f36cc42d4e8ba69e133a744c8c71d07485c0d84e7f918e51b40d84e7b8f520f0273bc1d31be939be10592589cbb0e6c72e477daa2a) (q (ReplayFast.packedGroup 6 0x3cca6d1c5d70cf12a1636b806528220bd49a885e103ea2a147984d939b2203ac10f86d71c5a364c6d185e726963bc47698e0b1b6e019c7a28e1f1c223f862fe82ee9e8b143428986b505ee13340fb8e1104ee4b8470d4ef1a696179c7788e0b1b6e3d1470f82f703ee384413b94571c353d161908e109de3179c36b8ed380ca50447ef81f926a23b4c76b826f1511131e26386d09b4708547144d939b26101c71d4d93842a087c6c98e291c620bdc7294da180d2367e079808a9b3b17e43304d93842a087c1af8359063633426c8c223102218347234a8d8b2e1b1a544c5f70cc12a1e36b86d5039a0f6c2ee85b2950b09bc3304a7b8bce3a3243ace291c5a4d2c6dd47cf8b7616e4778444d885217043e7844c8b27164c22780bf10ea3d12340c0590d020a72532c24f25c9296640c934a90eb4ef422780bf1fa121c61278fe08b27113c05f8fcb089e02fc33585931fa217e49dd83ff0032003c2a992c910ea368c6d08a4b1fea10444388fea949715c4a1848758826106c43a857109d20fdc6c98d91286121d62a98fe91b3e3674438c3f707f2123c3e2c5d9243d164eb43807d089e02fc33586670cda110c438887514962a1c5428a2d083a1f143198a8d0a6a49c460986e906920d341c58a7b14ca0a6c52c822b0cba197c147859325aa515c7e3812115111f1629784350f8a1d545b35687889e02fcb42d34f1fa15a0e38094f2ad030e0c0d053598cb21d7c9ac431586b60c52b3fc70110061bbca7f5231823648c493b567d8aaa0eb40de539982824b6419493988987130ca50567b80ce022ab3cc03301014e6e02f8080901710bc01d880b2735078602081e0acef383c90055e1abc253cab3ac3832b851c7e2a2871ea91b006ca465673832e59c69368560acdf0e14375566d8a3e150423a93af0ac109561d68254acd705041cf9536acd314dc0d4521f8a6613a490f56678a62157c9359228accb48cc9af81b0acc7352c9af8772aae70a94ab956618a4a28d2b2fc327077959762f983fea9f3329434c94f8acb745b42099162868b0cd41a253c58dfa4f12697c5451a5d3a4e1d28e92aaa70dd4aa9558d856e5632262c077098959661b0802f0c4a0d3c13455358b2e54d2539c37914e5591e1b79646ab13063cac4492d872e24b2961c5452586158a7d8cf9708163ec2b2bcadd09ba31623a1c4e70e8559561bd86dcaca70084098565186f2066ab27c39306cd1e8e11987a2ac9b0d2418e564b9cba5402722c3711c89592600c800f018111b62368cd0ac8f4a3c0cd5645a4aa5402b21c3990ee5485643b85cb06b64852b20c279127508fe11f862280ab01541fb563fac463e82968c54525a158f603b81baac77165c94056398a22140c24b55e1abc2216238fc71f0ac958de1a9834905cd58d6010801301793f4e2178fd2ac67042c0985625839a5892715c38704ca38ac13456318a7a1bc2b05c39b101136e61c48db88d47582c545412788ba049a158c2b10d4558be20991a49b6306346d84a4786f2291ab16c64928a158ae1f085af0b4a1b2426456299c320692b0cc2772c31589e1b7819aac47588c8e5562583a209922dbc5b70c6d588e2099198ac4304ec267561f8c4a00ba548c5210a3e2a42b0ed2a507ea4b342ec82eaac3714f492e808f14514ba62e992e90c995836b068a8aac3317ac979560fac1e0fdab0bc5cf07f558561c5927eac270cdc38647c38f861eb2135c5250a42147c5ca405580aa09aab08c38b2a861bc2399c5450e65583e1c48129009e068273bc3891cee0ba417381cd1c31256679d90d312b2112c4aa4a3f8422132251bca3f146d57e60e695f8947f288c5b38a3eac1b112c549560b89ce287a02bc1e900ad21b6436886590d20a6c4324bb59d3e0302157cbb516ce2d12093c2af024d3c362cb8f0cac0b4a94b0256098a4614942908b988d471a8c98856078a46148454a55d5abaa13742738d12ac0b12541718492ac07435488890c32236403c6b590f6ac0333cc61d8b67171557fe4de84e113dd57f606080faabf70dbc1b88bacabf3073c11355f7818203fa141c29b0505525e1c394969b8f17546e355f586a60d2417655f3808a0bb2af8cc2100092d861b7836d06e22d823abc757036154de2a39537036109ae1c3804f00a609aaaf7d5d3166e135c59855ed86b60d3417655eb89c6139c68855e9a8660bb2af3c06f00e2436aaf2c5230a4234a267ac5230a4233d26fac3890316492c6fa8366abc701b407e50c784f209d486355e18fbe1592ab0d5611535577e2d185970d554c4e1b893131d59577656584e31805450e90e95009fcb3f941299142abb7151c1cc95d98aca1d5c0d955d7811e010c05e4905962a138c67e48f5920a23d4a80891a9a43148c290851f1a4154e62a383992a71575659b84db1635574e26e84e31a7512962a084a4aba313746804dc5803237123bec84f243208d41d7877cab9f14ec63d4d99a6be3662ae6cb6724864e72ae5c5af0b3a1ac2909c1870242484ca89559b8a724b543764e5586fa1d3490e85cb1caa0274acd55c982864e643b955c7854a56ca182c367060a0a3aae2c5db0d59570e29d81a685730cd419b82b8ab8301bc0af50c1a1820bfc8374edd83ca3b729efc01127bd56fe008800f01c9370e91e8dc30a3556f608d8cb8a85f074c013801d02be0c8a704c53924e1) (ReplayFast.packedGroup 6 0x4b06960855ea2df1d543595141873229ca7f5c6ff14113cce287857c93ef3ccc50448d79386299446b48b18aa6132a457cee51381136e26d88b109be27da26dc4db09ce22ba7f1ca0309ce22e279ec3ad289d3cc68b7914104a63f8a772d2ef1e623fac77289ad0cea0f42798cf3d1e613b561d58ed49e7b3cf4207939aa5df3cf49778f309dcb0f6c77292fb0df63cf4207840907ba3a648834feb844a3faaa08c3b921a14e8687183b9219d4e6e1ee9106a5f73cf47f583dd25f60894798840f220d4bee97d8f16a6c31554984c5370af94bee1ee90e507720f7486852ef87ba102488152e7849e016296ec24d1fed4abe9d78472a4ab588c20d8411233549162078fa29fd73cf47f583dd07b63fd620890f29fd70f747b94f4585c6099a79ec3dd22093cce53288ea9c730ecc91043df87be27026e8c363006209921efc3dd07bd29961ee89c114ca0f7e2b78e3907bd15be1ee8e3a87bf3c5c79883df07c215bc6e8856d0ae6146a6e8c3dd1ba23a646e9456f87be0f842b785750a3529961ed8a651dcb0f748794a6593820f745328e99220e103c50185670ff63b944eb4e9987ba440c33a910e9ba310248824a6593823cac78b83dd0cd219bc798840d1d3244247b990d12216170411190b30082093c6e88a649e630f741ed90f29e570f741ed90f30816441a78bc3dd221d3c4608d90429ba337449bd4f0f88263e7a759c38703c63acc9204e6b9cd648ca785c2ad070e53ba784d64516cd3bfe0e481cb0f0d3bee1d981bc9de30dfc776c2ad066221da772c74d243a172c21787b69db71d3c3ee84729da70e6c1df4ecf885a43ea766c54313cd3b261be8eb58e9a487475c85ca9d53275c22389e69d3310ac2148d669cd749543db4e318d2a387e0898e3c9adf189404e8d679cd61eda1f9c46f07e518e62dd84131ade4d822c5cd070b1618e23d9c05f1ace1ecc1f74e1b8706524270bd65b1f1138461c18a24814b10ac05243ef8b820fba053c251014d374e6e991049bfb41cc250910c9be71254a6a84969baf170c5324dd3a20610548834dab8a6615ea1f8c04107e136861be92450f6d23c62f388f09b3b10e468d4d8184ee0d5a6b7c7b3273517469a785d08bf717ec33043ef80760fba6afc4550fae11d22ffc6d50bfe0c443644d53a5de3bea543c063014d00c601887cfa69e38ea2eec051286d0bde36a82f6806300c471444c786ba03fa042c6d70cc100c604280311aa50bde2fe84b70d8d00c601880eb1022131c17b92a50bba179c3e786068063017c263803108264a947548edb26a2174477647779e3e3beca2b8dcc80630bdc36a86d31ade1ddc02f84c7006238b49a8835704de3bb476d86d71b391dde26380310eee205c2028035273529ee3aa81968eef1f3c3bb45dd8daa1b4c6b740319c5a017c26385e705ee08849a88a7b0bba0b7c16e8f3d1bfa16e401888f18c124e849cd45dd80be4d442ee83db0dae145c1b2850d0a0a07344788f4125ce3c2a478c05f26a24d2c6eb8a870daa1b4c35a8fdf0c06386c0398d811b56359c20288171abe23c26c0c05f06ba023c79b92af1b02041c40b8dfd080a00c40404a7b898e0bdc54385f70bf24d2c36a86d31b923c447ef8e1114f6101440b8d5f1e1e35be16f95c494f701bc02f8d670102365c018808f28c237ca478d5c51e7921d62fc8f028ba31b5c1b183590bf2515c1478660898f0bdc1108e4685ef0bdc042822c85ef18440e685d11b4629ec6d082f7010a1b5c36a835906be2a1c2d98edb1d1a00d447884c71ade0c6c43a8f109adf1b546db48f18daa23c436384bb1ade3bfa478ce8d00be3c4447893089adf05e445c4a7b94f602140e68d6f0ba2368c6b24db789761b1a6d1c6d70daa0f7497d4da19d921b5c36a81cd07ba29ec76785d125f529ee042860504590fbe21783ee8fcf149c3f342f7810a08b430881cd06be0d6418c8085045a174419086d70daa16cc1ee835f06b20c647468f11132e0bdc17f8e0a90eb0bdc4cb44c79dfe3b6c2088d6486431b547844085842a087c2638da1010a51f4190432f90ea3b942058f1686430c841af83590632143428984cb0d950c861908a7b28664bac2448ec91d1a0cbc7084a7b94f6368a542c48b0d5502166d084c7043e08540428a7b150a368e7648e8d1c223b6c6db9380865f3c3c1978df2810b36842868513010a13349e84875881e105476f40859b42131c042821f042a21d471f8e311ca6380c714840b0bca4e0471b80eb25d620449a68e5090eb01b41ee8da1098e085402383630a2e14341ac835f0a2607349dd82911b464dac08881bd005603a404d94551ca621d471b85e51b6f03ac2dd92dc9b4701b41ee821506be3684263804706c6145c28981cd01e603d404d802b02224a542f085970f36113c24e87cf0c0e204407588749b4338ec20080851c76101c03484c7043e08545428da31d2a179c9dd8da09b47103c71b4da19d2a3ac47668f2b1e523b9417b82770b7620640fb4d9384ee31ba6c8cefb08163b6a542c0470bba0fe2263c2231c8d02161118d931e06364c1118d9101d6087c76782151d323ad45428e170daa36846e9827500c6341c0fa80850bc20bc42638f329b43088c10a821f1b263ad41ee8d9101d63b3c74c8a851c2e011c36b851706ca143428281cd28ae3cc46d085eb04ee07dc6d182f725ce))))) (q (q (q (ReplayFast.packedGroup 6 0x113c07f4017803e113c4578017004a0d142a984ef0ade5334b4f95f6868b113c2d2401f889e0d1433e8225043a3c5c2d28553003d16962bf85350add00a6a9094fb17e5007e45785a50052007c2d784ef0a6615fc363856f0aaa1fcc0af85ab063e246c87745ab80fe22e44d6832d13091676282850d0afd15be03f88dc87bb03141ee44db87522522140d01d050245ea1f0c3ab24b10f768638f3a87b702d4131407f910201fc50184db2d560f841a285a507ba16bc1ed856f016a49a4b449683241e573c27f86c92d1e16742d5962b123647d48da917523ee47ec7fc85c5101644c43398ea923c916ae03f83e10ade573c279459d87ba13542ce456f80fe280c2d584db87c201fc32487072a3214e447f43e18ade136c221807f140626dc1f0888f1dca13544538a6511dd229e37e88ee911f235c50143e1936e01fc50184db1d9a0edcb05856f0886229c2b087fb0e9a0f8444789311316249cb22968e914f135445743e186f22d9c0cc88a70226272c08c83e1119d275e37e9500936f15bc475495786f249da4a4c331284125161d587148adf15bc03f88ffad1e27022ced62b12ad15be26d89e70a7649a407a809d18f2167447f807f1406514c0c5856f247a14fc22183dd0b5e0f6c4fb86ad294613542af87fb243a26dc78b86751c2e275c2af87fb0f7a005c2ce81f107ba25144a489eb1aaa093c8594945a5a625124fbc07f2d56280a4f3c53b070600946f549c3874e1dca4dbc931136e54044e145abad5627da26dc07f14063aa44f3911500fe280c2d5859d0c9a23fc26d89e78c4a01fc50183450cf61bec38389e71dca135450489d7128a3b3496948d7ad62235a4f3c9b7126218cc4e1499f8e421b7a4cbc031216a093c757407f91ea22bc00f802500fe15c44408997297e55ac076899e932f01fc29a859d068a22bc2b885ab132d268620c8f9280ff26842a9807f13ce0ea4a8b49e78b4a16bc363891b07ba44324d0c57f00fe304c31286d3115e15acb52407f915e26842b5807e9343279c4d0834507ba2776881900d0872442a4d0c3450e7e16ac2ce801f004a03b4a5f8996933f0d141e880fd044a19f203fc3dd1c7601fc91e49978c9a19ea48dc9970d7e27f248ad2512a0123f62948455023a53e246ecfeb13590d1644088dd068a280c227969491eb1bec1ef48dd93ae279c22289c0917f03b407e4345868a2202450c187068d136e4eb88eb128a35cc4f3434593ba16ac2d283450df659c426d83ad0cc20374afe44db868a5aac2a28ea9068a1c04b38960b0df6156c47f88b911d6245426d8fe31381136e2b0898b0ff2261490c93f12d190d16754855b0c9e2684a2983452d6622fc1d996ad133e155c26d88a0917f382440483a711f90d162d585a50cc222fc4d08ea90a8a277432783ab1c361994b5088dd01ba0d1246ed45311ea15921a2c383260e0eac014801f03723cf40b18313068922fe3278ea91342514c46e89dd0b56169400b802510120e9c45f866101ba03ec07e891b01812686b4588dd0e0e3aa44d048dd91ba3aa42a296be933f3aa42a2899f0abd5a2e47f8ea92d75582ea2988dd11fe5a2a704c7012c152a1654282e49343277488c499f8c9e1fe442787c70dee0e6c4d0899e93bb1514704866d0cce5af44ee84432d7f193cb058565133e1fe43e389a193425ae620e843c9c1338241bf96b8a7e30dfc9f84e09ad7e19b433396bd13ba110c3278545101215941d387fb0e9a275c48a95a711d627dc5b38e0912895afe4ee84432d77193cb5d56bda8a6540c46e56bb93ae26b4290960aad7319b42d585a529221982b5bc3a110115ad6a1b955293bb2774b3852ef89c64bbab59c5ab0b4a1982b38c701135927762d585a50cc2524cb5548efa8a6277447789490a8a59c45b356b18dfa270ab57c545131538e606e8e38ad5b037491056ab8dfa2822b54c42b08523f52b53c32528415a96017923cad4707c411556a1816a03fc133821f0e295a7e5f9848b2a410ae615c83669fa743d47e9911492373b5410c93be917f246c45f569d86f209440cd48f58ff21fec427921d2a2a23d2b4dc03106c60d44132503182e640c2b4cc371259d486e292898a9377590c90d957c914326ec4504f2b9e565a52b4bc36f246126ee26e89ba89530524254491b94ca246ab4ac3dd22055a4e3e087fead231c0c756568f89e63b92ae5c6ef077d38261c796870c923824ae55529888e15924bad5291ae5233e4ba892716ce233ab46d2d9132d57f693c8017004a55a4afe568b8a42267aa29c5230a4227729bec11d2731262e2b0926d2aa525b608c817e91bb149429088dc92af22e426e89fc91ff1c1c5f986952a0619242ce85af2a42386c089876507a2569c1c983a9064a4a449be8ee51262255c4c5896d11fe0dcc11982a50312514ab44c59d0b5e1ab463c86aa945314f41c88a292a055a1e1c786490dd552be1c794ae9453192451456838052005c1c69682850f08cc0678286ad0702d4ae78135034159ce29c965b8e0e1924a8c56458e0e1fcab11c39103514fc619893f0a9df0dfca7742e987160ba2ae2cf8b082645fa1f0c3db07c21aa429c849a8d1b1a346a35243a4860662a77c2ad06620ba2a30c3711d6d5156156833107520c62a27c44725a550de93685669397272c08d88a6a7371f1c3a552fb8a8a5a0a977c11b2ce5) (ReplayFast.packedGroup 6 0x170402280310dae1b541a885050116184430985b3004e04bc09a81a709d203bc91585d11c163a1c76b82ff0ba631ba2e8c2cb1ca117060228069020e058c99e8134885b0d641a883c905ed0fae0188ea51cbe0b2c75e42f78a1a141436786750af50b3601882f71cc639f41668de485ef37fc16582cf1bd907165fb8b47179e55ec5f8405980b2247c72340599c76247c3e783eb00b21f3c716836306b2174414881c500da25a40188e291b0a38942e981d8838b01b49d840d18062397a02cc0591c5901768a187a880b3016417b804923fe0172042c5312c8d017602c82f7010a0174068821908590346024850d06b2022c91080170092034436b86d50a1a0d6406e80ef01aa07140de83f9125e304461f81550b2e553c32c8c2d0cc2310436886bf1e8110b604280590b8203441b18359085a0a44147864f018a515c2ff9409176d10b648f805905ee170402e80850092034421685e30bc23a3413a85ff1821178e2f08dc8885b50540e28c3d1c9638fc2168d8480bb021417b83630a1a0d64035806900ce0704147808700ba36ea042c05905ee1704068836306b20214035806d00ce3a3414780871b9209d42ff8a44810b247c2f08f03123e016406882f70b82178410c85e30092022c746867906c60d642de8085051e372413a8c1b0bff093c7834085a5d6012407781c507f20fdc2cb84890bfe1d9c3c19397010917fe01c81db1b5e0b3c6bf45e39ba617869dd86788ba7145c28685050a2609d4a0c42f780b2247c01882f70ba639a47818d530c1a204c95187f5006635922e9c0310ba64ee4734824d1b2d174e7838031049e39a217bc91f05ed0fc64cb8f1a865f4d3c11542f7a69e0faa0e2c031038a255473a41c5849e09346d340d180620d8c1a882632772374202cc91f1c8e034472b80310dae1b4c02c90b51dbe17243328f1f038a0bdc9d188130c9a174c4d68f2085ef00c485a86651e3e178c76f85c900820d641af8d91065e104c17b8d6900da0fc4a2281df1b360aec021808b01de08646e68e9127a2500c25c83b728510fc601890b50b9255b20e2c031216a3b7c02082430fea1d9c951878310264e8c2098d6904323a4413b829e80b3034472b8e370cca393c2e085e3081616ec36b86d328b2204c40892a300b2090c32685d31ca2010495181df24de0fc40e283d50da6261434b8d0d0ca21c422e0c0311c490fae018822a81a338dc48f803101a217041f585df0bc217fc3bb90b5132e0104ab747778bfe10a42058d088bff005c018836306a2099436b86d51ce23c641278429126619e443a85b28bc3005c018836306a2099436b86d50bc216cc2ff8e711e32093c21489328bff073c2f285e7136e3a4421489b287d7247c068803106c60d44132877707d617942f389b7137a10a461e824f1d0217fc72d49bd9e4617fc74849b78816364419782f71e451dde018836306a2099448f8e7113823c621f5c5c100620d8c1a8826507d6102c20990b5132e35a402087f50ec61d9c075881d0eee10bc6cd93491b9a341c10c8e908eef265c9bd82190eee341c74843eb8b8200c44db90b5085200c4369860924c6204c01f926f1bca0fac17084670d5d26de2e08041049e4a9a068c0310da63c6c73a8f2d0082172420589b7137a4bdc409926f25460fc40ef846701a126f62f285e7226217fc74e49b7802e3cb401886d70daa177c79c89b70bc2179c2d981cf1d3926de0188e750b921b4c97b8813135b261468b491f8436247a4aac2511b11247e72b8e3b0cd219d44f3803106c60d441ac82250cde0a4413289bd123e35d47948f1f135a105c49789ca923f00c448f89551cda3a546b689b71e49247e01890b51d22247c78d4955806225546ad8d571ae2247e13b824f123e272a4aac031082e255474e8e7513d709dc2f5805f282e59e24aac9cb006224bc4aa824f04ee396a4dec2251d623abc6ae8417137a272a4f3c36306b20bdc1488e2d06be0d649ba83231c5227ac4f38e5293d74dd470149e79c9e0bfc6c949cb8c26368a4e0c24f085231224dbc24f1d3526b60188e79049e3cda4c5c5f10d8d2616020926f25460fc434c81de92d303d478a494985fe3392498c6d506b20d7c18d83190be236da493c0310daa0d44369835f0b9a2a14a5c491b808a4b8a47fc10b247e0d240d248f5865a26ea249c45909d2124a477c11b032d23ae00b826904ca023c944481f846a1b341d78367103e00bc0378625010609920c8c017075e08d415692351c860644b2c8e9f0056579caaa48dd86b60d3417241d9849a076246bd1452169211600b80b11089233e8378f6f02ce40ea45cc0170bae55c2041c017010600121f6c03507da0202457c0132689229e3808cf2913f1a24aca442b8856227c7f984291fd1227e216842f234910ae8f08ff7085646ba447c36b064e59fa440ce93242e4b5a405c3252a551efe3ee87be8ddf0e6c2a285232d31005e00b88808b5f149440186ef004916ae06e83b3250916961b5832d077d15be1b6957c87bf10e496143458766520203fc5571c71005e4e0807f002e280cb388f17002e3b94b478a0300fe59c438685391d520d141c89521093a1bc474c86731e550d1600b8a0300fe1c34754968f1fc623ac03f96710ace3a644028f2b0e5219cca2885ab00fe009444f96b512d100961b78ed2802f23d400b83de803f)) (q (ReplayFast.packedGroup 6 0x55ec4c04d0d8a620dbc1e08d0d262539360e881d31c9a393c1b34e6d870e37c2491c923110e38f2731c1d3039a4e52705c5071e6536de1998db69a1b1a543d48d0d05d5219699c88649be3074c0e68dbd85ce38c4172485d87360dbc29886ff10b927e61cd836f03a6073429886ff131a37c46a9485d931a50f46a941c391ce0dbc2d381c30b621b1c731839b1cbe217450289f90a92382c45a898903f600946d0898d0f4e16fc42786f729e6185435d86b71b79382e0e783251c160c7a731c8e71cbe39a401287a7109e398a734c993065622d2731c9f9102a264a72fc6ff1409379629984e91bc9396e3d38e53a432213c4bd4de5889e4c5a129cde5064a074c0e6811305da0e2c85683c30f521d3490e88e7140a172c3db8253128137962d395f9080643424d7cdc91faa26bc6f28fc8867f37d419f957e9c970a94abf4e3fa19644b48709101223235ac80c4dc78a465a424c6d305077d26261b7928f24f925ee49d94352a29257e49f829b12bd25c62a984e90af12536089921e91c355f43d387a924321d3493e898d25b2153c4ef48d9839e07441d9894c91472364451955312e1232e2718a029157371c4ff48879196221c45548cb919623844bd49678a7a588a44bc96712ca26241968896817338fc19b81cd01720d2471f81d305ca044c17386950b3e005400e85b12bf25424355812d0916022c72586fb296a394650286fd13fd392e5028e3d11cd38fe05c8e3f075a244271fc0b91c7e0eac4b14e3f9c9602e41d4899301720e4c4c081891c7d392e05c83930aa21d640d983ab0b5a169c0e7866107b9391e32c80cf244938fe15295b3128138ee327828104f209dc80d4e378d7e27e2712c64f0cf502e605c8351079e1bec02c40b9802a074400e81d3004602e41c28dd106ce03040024e198ac649b4b2840b9928202e4502863313a5385e5028923924626024a6c0dd051d02e601780b92495248e34c89ee8173385c1c1837f0172386447340b9839e00540e885b1039a008cabb83d1124652e433780b901de436487690b7218a44bc1479011059609d44a64e1987060dfc1db8015004e089498589811282073c0e6887d116a046481c9037206a41141268fc3280603bc7fe4e1787060dfc2cf81cf002a009c2d881cd04564c2c35688e7076e22d44c081cf039a3dac08c9039206e411c02f86632c324122491c3d10cde16c40e68fd521da42dc6e494b912460b2c8974e1183a2074c1c096252c3e0d9a44ac4e31e21221e44a8121110d238608c88e09c17073c00e802703a6057c9b881629c0f0a6c7499207108517062e091049c07155400e802327a606f41d980e69bff0e3405e4851839e074c42843038d7e0c0a6fdc39b0dfe37d6652922d0b49232e08d811d119537b67ac905d081a41626f3c3752af1259e4b38329064e226a4b3c8950656259a6f2c24f1f9537460c586d30722492a460c2c91301222e491888b023223026e6c1711eed37264d790b7049a43624d7c25304a242b24c3c8bb130e0cb44d74dc78e062812181c2a5060536ee2f993a49b6f07f495a4933852a24cc1474daf852a506c4c24da7ab061fe26cdc019001e02ea6cbc3ad2a2d1eae3d581b09b270e5c14d95cc9b230ecc41d4d8f82861374a9b4d89876603740dc4d85820e06926b2c6331ac9360e1d98c409aff11cc0898d8a8b9b173493a4d7989ba158a6b4c3830a6e519c6b481a49aeb48847bf89549adb150450147b589ba1ed26b4d67d17ee0f126b2c37129ba0f02390c5450a3e1bf43908ca49abb1c042d24c1388ea304c3b94c2d8e0230b26add14f1aa9355e1b88d78917308d4942828f249222e41314d5386de490c0124d0d82261d349194d07a43215a20fdc39b06d614c437f95788003204c40892a301d64b9400081fa9883155441d8017037930fe1c586ec987b486496b4c2d87361cca609c7dd0eb53046a1186830ec64d8c3604bf7811e012c00b4bf1a4422a161a481a694cb17dc938861702711e1611a878524b128960319350941301cc94b4a038a3e158a4fec4550a82129a3ccc5530f311d5e2a387570ac127de07893228de3013c6e383fb0bb21bc24f3c6191397024c2104017802e488a4e0c0171c21095600b8254937b005cb1449b7802e39da4d9c0172c2126b600b8df4933f005cacd4997802e38620aac01702a9261600b8dfa92ef005c6f3496b802e381a4aac0171449200600b88009267005cab84931802e53d2497c0171b05249e00b8d8e923f005caa74875802e55123e7c0172a851dde00b92868da3005ca764697802e4c32306c017260117fe00b92d48273005c09c45b3802e16ca015c0170055178e94a85a10841178694f85d3801e4f2a2e8c5e5269917067fa8f72885b1c14b4f94ca87e3148c2a2899e80b31f3c02c43eb8a5253e21afc04907ed0b364278e9280b30b343028059006208a217bc32729fd0b3672382cd00b2184c00b80310dae1b54afc85b30bea089a166ce4700b2395c018835106b20d7c1e482cd05ce249c17b42cd9c8e395c02c82cc86430caca2142cd859a005c33786750daa1b5c793803106c60d44132896b12e2248c4bb844507e10b361ac8351079200c41b186d50a0a1b4c15d94b9059a01141f5842d043a19d438689310cd219bc190829104ca170400c801b025e021c6f545c1802e0aec166821d1262) (q (ReplayFast.packedGroup 6 0x445c6b58357a53e44aa0fcc0331f0207e47ec910d00da25a20fcc06300663e0488694630ec603ac9a88039a77a44d2019c1f9225600e487f8033221a0d5c2c2d41f202d07e601c90ff0b9200cc20988f08073017c8868039225607e49a8934b226a515c80b41f980661dc495194451bae3f649dc9130807300cc02f879b13d6405c13a94390e5a1cac95180eb1bae07e48988585277200e47ec49eba21a515c4f591348f371e6c8918417150e445a3cdd10d0b9e17cc019879b253a413483f873902ce1cb46a692a31cda44d21abc2751cc6375c89883572256198c3389135222e10344f543578bce104c1ab80eb14e1398e02f87630ed603ac2029351269650e489a912b081a19ac88b4a87a21a507c80b942b1fb209345438e629cdb375c33191309cc719ac89a4a718b7a204430442f5a5c6089483f81f321de0c7c17a8a70944b405c038929f2219098610a826121be43249a48a25202d396e00792969caf0e44b184a85837606e427f8a849c9f004c00781628297040417c8169029539360c786d12cb1391638086fd162d38f611a86cc9c530e6c2a2958a9bf30e642d248b9875e08d414782090da60e3c45c86d1031e552245cc38f0da60ebc11a9659256e22e26f2c36f0f4e1ea490c874d0ad205ac0cc49fda0ae059c7c648f589ae27f2477c36b11e90fce29588ee807f00fc1f949ef88163c3a18ac35306292766194957292e314cc4b8479989d21e62249c533092507862e481e0835f15440d7486986aa21a24acc1cf12b126f61bc9212835b0de40d649879efe37e2400c1ef10010c161d7830480ab4ab402a496b871226f2496c1cf285d242600a947692031bfc49648bb98f2583a441c39f1d9521a61b1896a85b30ea43b242cbab96158a164c38f13dd09c633783c72aed038e4a082d904e20e04b12864901c50b0671d902704ea457a071c3812c4a07440e68263058202d44b181cf12020eb407182c90cca0f746f242c9a19609d480c42c1940a07440e6838104c60274b1286251ace239a138c2d9128207440e682c92c4a099c9058369071e0e344d48981013a239c0e18963072e38f44c38187013a073c0e685cb0e961d54426922905820b2c3a0827121550b2616c894113520b241a481d1039a098c04e86250c9221f40e881cd07b6239c6b38a048593189401781d103a607344e7886907b62424473852f12c6074c0e88625005e273c0e683db11ce0dbc1cb890105920e1c4c09579117521a631281d303a200bc4e788691202220c1c682c8939f1b4cad142c9872e239c1b781870c4a073c0e687b71b42210442583250e4e39b49198981057e0b243a0827104e644fc332913c921307340e883db0386239c00a801d004e008c4ec89cf1ace1edc04e884b0e4e490445149018c4a00bc92581cf1c52395c13b86651c990b6616c89a91282073c1f0890912025a6a16cc2d91281245e4c0832d116924063328e5685b30b6443e481f9c8a1ea216cc1d1039a0f6c47381cf06de0b6470b88d903a2074c0e6881f0da60e3cb1282631202189404e852f005e593cb23481f86de073446c89171caa1ea476942d9864a07340e883db11b20edc2cf81cf002a007401381d32aee57e402c8e4f112e04bc40f885126620e3c16c933302be12ec9e684989c9f0c940e98387103e39a271ec015003a009c0119647171a14944e743db871a0f6a70bce5b2af9385649d82792a2938460e6888b06723a5a6f8d27f067123861ee88e09bcb404c13b90049a1b01949a891351fbe44a25c6c52f2c8d27e670880b893e70c9c15295ba93df1924b1249df8a8a54ea4e3c38f254124261d58e1091c340148098277200d221e1cd88869157074c0e6938e910f1c04968486585c20ce242ec47b25f913d6333829285b70dbc297819885b30b6472788e685b322ac0e1c015004e070c16c84e902620b6c44384e91c2e167c2d886ab20950b6e47382db1cbe070c16c84e90b3e16c43558027002a04c473189c7116a397c0e182d909d2248c19288e70736262216dce5f03860b642748923064a0b6c47342d98386239c16c8a0509ea23844918e5f039a217473481cf039a24246f8834907363434432844f2679248e2cf8015004e16c40e681311c2924261d8933691c328140e188e70b3e005401385b111c113d650281c311ce167c00a80270b6213d4470c6ad025e487c70b88871cbe38f227aca0505b2239c72f8e6c85b30c940e188e70b3e005401385b11cbe0b6449142db85b622ea16cc2d911690b6e1cd898913e50b661cd88e7038613d41b78e5f064a0efc3d389df0d6a154c4708459171a245c4fc82d905b6487a470c8e706de0efc3d392191312167c0e78015004e16c40e981cd02621aac48482ed28ba0d2475f88e093bf239c0e18e5f064a22d443e8de5073626244f744f591ce070c27a8e5f07360c941b783bf131a1ea434a874d2466044c90f89df10ce22d24efc36f077e1e9c42789df1ce31534a7944f59cea070c4738e5f073622ec192855306de0efc4c487a913e61d3422c84cd027639dc0ac89170f5613d47388199129b1a544a64e778aa60c9445d898913e61164266801d004e05746f28882938f271c784893c9ceb169c2d886c9064a397c19981c311ce167c00a80270b62248e356812f243e248c44389f30a56354a738c36f131a2812727ca0513de) (ReplayFast.packedGroup 6 0x73c71f42fd81a202e492e81cf002a0074045842d01de1e6c17e866f0cc6406487090cb226e0a4c03183dd0bd609c497942fd872214f405c81cf24e219a4149825384e226a20e9c1c318f202e41c88dd10a7a073c00e81cd0046089c1158339075e074c93886fb0cd226a4076827083a70e4429e82c9003a008c33888bf1bd5070e0e78027039a56ac0e182270456585433792908387009cad5952124ba0e446e880b9039e005400e81d3039a070c11482e7244e022c07782fd2a06198c149858512c6073c1ee8f3b04a60ee48044585839e268c4cd899912a60f941ee900a85fb073c0e6822911461bec382866905260ed413888fb1136268c4d385510b0a1fe4465427192c6094e0e782fd1e75070e92e8dd1059202e40e7961525220ccc33283b526920a4a000c0d10172000463c8a051222182c1998617135222d40fc89928003034405c8617140a000448889a9073622d4463885b0e5216944c0400181a202e40e182f10b3e16c4356861704a626a41cd83710c360f04870800104e22502000c1cf217e17b40e690ad0b8e0344121838d000258942e8866f21ad186e071837b0d6a0a6c13883bf064a21444b142718f524874a8089d284a716b42cf81cd21ba42e4071824f0486193489741c39326169c2d886c90066073c00e8027112e057419c90c08173169c00a80270b6202e41648253066a0cdc36481c30df6264c0198e51291e04d4a418e3684a702e41c09625039e07348a441c38172090c07183812c4a38b4870827113f103460e781cd01a202e41c082432c4a070c0718e2d21c227e41e3866f0451070e05c83811026027416486fb2abe0f3c1d68a0511ce172c3a588b51326244490c8eba81a3239c4d480d103861b9c39588ab21c2094c39681cd215a0054013812f118240e2129c36f11560f043d4874d059200540138253025e40e444595cd0c35094e455836f07821ea43a690e105922034371876304a659da406c2c9002a009c0e694510262203481c9627116a046c6e4893c9157038c45588e50e5a291c4e9472d839e07341928e69045219bc39648ab922e038c1b783bf148e1ea43a6861a8e571b9c0e188aa8dcf1e6c0e1c9a9002a008c0e182c910fa03040e185350da6169c2cf8015003a009c2d88023000a23c437d8819102e532c22785090aa603ec363928101da13bc3f9812f07f2126c373924b075e39a419c90e48dcf0054013812f05920d24373892d1cd20ce439548f18e0a23961648015039a008c87090bd01c609340608fda915707343868a0521c242f4071824d049e359a17ec29b01c5034606880b91145034645182c904860e4c2d3859f039e005401385b113f248441c083cf07921bec19a930b0d5a038c3648de91d7a03447428ec1059e0bf44b248a3873626a240cc555102f14d4227933a902707440e6938d017120461c586b0901b149429589ec8f371e6c4d447f5ad523f3a3cdc70113fd1d8e472893f14e62732397c0a31c6a2d9a396c015004e5144199813111551cae708903a8d573f4cb548ece8c37228c4e646179cbe26a2305c59f002a00742d880230d5626dc4914585909e48642a885850361182629b8015004606946ff88328b77005400e8027004635da2c2d4e5118d126622c84e909990fbe0678a9686af0ecc4e741e783ce361a17ac17102da3dda130c051093107e61b8832081a719f430b867e814b08b402382288073018404680d280670294895803321fe443413085bb10320294895803321fe00e42098f81221a07e485d90df277a103c89182f5097241fc686872a85eb0294895803321fe00e42098f8127a2443201cc2f521be205c202881101d6443401990ff00723e0401a80a5225650e480b945705de44d43008d8121910bd601990ff014a44ac2dd860b221a0986052912b0bce0bd201cd10d00720bd2020c2b32a3500e688690df0072010480b4039806643fc052912b0b76018c4068038808301b402090bb06ae44c402380a52256179c01990ff28ae44d49d1881101d609847ec861b1b3e445a1abc0412176011c052912b0bce00cc87f85bb0c12204c408926f01d60fbc7ec821f21be43bc9a59381202e41fc07792e2814b02947c085850ec64322052c58521920d5c052910d0e5a509483f472da21a1614864803321fe00d4a0f90df18fa405a2c2c03321fe087410b821b1f0242ec87780350b0a1044206910d2246445c9ba941f20fe405c0b694130e5a4a8c3cd4585a21a00cc87f821d1f0200d410d90ef21be085c85d85850e5a1cbc95187831bae44c43378663227644d41dc90df144a09e41514585806643fc10e8f81006a50e42c2479b806643fc33890df25ce44c23b1c22306ad1cae10a90c88b7b014c9e54357808242ea0fcc1f900824322019c03321bd0bd69a790c880674a9485d8033219207e69a7910c814b08848774041a1be00ce0198f81221a4b1489585e70b7a010452c9016808300cc7c0910d008243fc02482ef0b2e0fe2020c0331f0207e480b80a5222e03cc02040a583f2405c88680a528ae44d2052c1f9202e00cc7c085eb06ae02947ec804301de4fd417a912a86af44340198f8100da102c1ab404183f2405c02080331f024434a0f93bd225644d439587f50ec64a8c07588131a1a4e8c83f840f281e448a395c243049a575c7ec41f980663e04886806d03f2)))) (q (q (ReplayFast.packedGroup 6 0x1f4e49f846712c6260c2278981124614b4431885f0dfe0dc41eb83d903121f4c42586dd07361f443ac87ad0b2216243b985a511ce4d9434e49838f864cf44c18913116e26fc26f83d2930726e44f1896b088a44424c0c44f1109248e2a8892292d727ec4b2c4df116d258e2aa893f0f8621fc6d546d1871a481405781a5016e1b424aac53512a9257e1fb83f5001e502a4a9c3d507b2329434c92ec927f257c49f89530f864f0443fc44f10fd254e4a9895f93e226fc27288b692a727c429383d507b20f5c48981890aa21f543a587d9108211c423986950226257c29b8953140e1bfc6528d8b1305257e3e183d511d2544c5b3898321ee01544a149558e0a15f24a9c18907aa0f641eb870517e61a5423887d90aa21f5227cc4f9289124f62cc84208fcb279c40947c389aa254c4aa87c309d2244c45b855507360f644fd8549125e26541d881bd0276129c3f287eb0e5216944c18c7911d2061c29784f8925f0bc449749318d9600ca3e1c7c30db2254c49e47c3940e13bc4aa89530736135429689f107aa0f644898931116e23a46fa85371306362caa08113132a11cc3e1946092b31f5c239495592a61bfc49ec913127a281a4a9c4d50aa2255437d86ff12b2254c4f84959831213541ea83d907ae149c3ea874b0fb211c434a8a07299a2fcc4a18b6711d1255645b895509aa24fc4aa855103120e6c1ec83d712b2257c3ea87a70b4a260a4afc3d50a4e14b44fa87052a064ab4880495992aa256429389f092b325542a889f107ae0f640c487d50fb214dc26a83d51afd255626a895389d222dc1e989fa918301242a5c06d01150f4e2a588c107a6590a4a3c01107f1250672d83f6927f24c4474493d903221fa49ac537071a481437381a4926327c445b83d507b214ac08d8edb24f924be36586bf006524b62a689e4925313e43f284a6924f1f0421b49238a9a241a48fc61711d1245e2aa85370afd244604e926891ff044c354963891e315441d3877309b223c247dc7050b0123c63ad8723118123ae1b8957c91cf0e642c8858d10a61d643d488c703624e0cabe48db8a6214b446d48e58a96236646087eb0ec2270a460c3d90286129a23bc47709ee11e245fd3c90e024f2437e8d0491730ab4199939f1dc600aa45ac33329d122ae11a834b05660994924804d0055228e1d781fd0522385c1ad83251d11226e8ec84132345225e29d81cd0935222e90c884f1c290ba615682e889f30f5c1ec87d087d7138c65283eb109613e43ef88ca90fb0e4429e925a90f70e3405a924890eb0dc46da8eac90db21b4194832b194521b657e832716292146b1b90da8feb18249f0809a8d571aac3fa4845998634f434c8d448683012cac28130849715540aa81bc84930d0412582491c1e066a409c18b11fe146a406c86709c650da400c3912c351f3e1b688868f3712848424777805604bc09a80af2b851da61c681a68ec7037414941f583ea1d8c556812116311d8e08c811d171d07d65ba8af50236329a031c27500c607d2396c2cf0ed2077a000c00111711cae0008e4c8dcf00045fb46e380022992368c0011b051ab60008c408c3700046ba4617800235a20c8c0010321182e00088ea8c13000442240178002005a2ffc0011381095600082548bd700046d145bb800225aa2d9c001136516c60008dc28b5b00044cf45a78002265a0aac00102a9167e00089848b0b00044aa42fd80022002164c00112610a1e000892e84e300044934253800224d20e9c001123d07460008874839f00043e741cd80021dda0e1c0010da104e600085fe81c7000409c40d1800216ca015c00100550196032935c8173189473040278342068c1a4802389fe06f200ec659050d005622780fc8003034400081d3002a21f4129855b017207440e683db11b200740e140158002034405c8253002a21ec0e881cd07b62364138401583a6000406880150172236430b80e3003b26a414d8962802b074c00080d10046155429b80b9031616ec7018609002a4d8430b8059096a12142774015839e005400e81cd0cea0b22011c0d1017214dc00085550afe1bec0718243039e00540e8801d039a008c013954100b2022c1138339135a0ecc436402781a202e429b80010aaa15fc37d80e304864f040e7801503a2007401381cd05fa19a404584ef044e31e419c83b11b5e21b217ec1cf002a00740e682c9811608aa129c5a7003a4a5486841d38002034405c81cf002a00740e68dd1072249741d883b303a6540c6f886fb0452089c334808b01de02e412941d381a200046e883b30762548492e82c90172073c00a81cd004602f440c879b03a655dc1158865067203d40778bf318f2199417e84f321aa256476242fd8592008c068925d002a02f40e681cf000237441d883b3103202e43cd81d3045655dc19c8c7909e6167c1fc80ef01ea09c4aff960284e3257c4d341d38592008c92e8015017a548405c81cf039a19bc3318bf310ca089c07790e1058209c44a941c39252251c49f870301c5000606880b9003a00046e8925d038631e40e982fd2aee0ce41d7858501de4c922c2c00101a2070c63c80b90a7a074c17e9577067237441c883af0b0a49c44d486fb0b5a169c33082708b0b0e440e18c79017255dc19c8dd1075e074c92e853d0592008c6f59349085a03d43cd89a92772161433282708b0b) (q (ReplayFast.packedGroup 6 0x53629186fd0a8a0f641eb93ef067a0fc4005899d0c6624acae7886e8017148c1ec83d70dfa15149f7833d0ac61fec90e86dd100a1ca41a187330b2216342c484f928c24d9c34e4007804e27ec43c88e9000e281c3df800b1225020634a94ee801727540c4853d0a8a0f541ec83d70a421cdc3ea86fb0f76540c3128911086d001e503887911d2009c46989ab07361c0408985450e120f541ec83d7000e002c290855f0ff21fec3ea87bd0862189472b9227093a3b82005c8a5119a159c4e4880510561ca42d28972800f044c00389c5089226d2003c521088e112c45485450e020f4c2c8800b000e000c2c68563185a0ee43fe832b0e8e1b0441c8735272202040a6817c91a75484474449193e2244c0c48490919b0f541ec851f255e280a415c4590a761aa4a28812d1b724ee424d47d787b20f5c29487d70feb0f541ec852908e51fae2ab83d51e7a0eb4b40808f037a095402790f7097243ca3dfc5571e7a0eb492e95210dce06f23a4c0ab03a51cf62a1944e8e6f0f641eb81890a8e4fba1e6d50105360f32379c46102a2048c39e458f8a8e148c2c7469b8bfe2a1231ac633086e1f0442489d68bff036406a802a8b1f1c0c1e944db8a52254a248c3d507b20f5c28f8958804f009c45b448988660ec429d81b92442053c28586090fea13aa219c0d92a790f4e1ec83d703124fba013c02711d10ee61ec83d70ac612443fc833d0fa9009e1dc814310f21504013849f086626ac24489f11226051409d8a07132a0f4c9eb448987aa0f641eb85230e060dc49f7849109b638cc72081690912377a1e9c3912a42161403983d289f30dac196849187b20f5c165834327dd10ce1c18143027610cc0d2853b11a6242a219c143092215041ea83d709f2242c481853b0a4249a404e88d5086513e609d81430b1e05149ec84f90bfe27c22c7c3830256012c48581a7075a008a219c5632d2610ca27cc13b003601cc03883d3026a51544c743d387aa0f4a248c6fb09210f4e879848922090ee643c83d311d2163c37d83b90923569c48943fd8dfa281a1dcc58f004e21e447486fb07aa13e4a9083b917e62694b4f849121ed0ee61ec8541094e1fac3a49521022605fcaa886fb17e60e441ea83b907fa433a27cc3d90a82129c39187fd0c6a13e450346358dfa26c22c7c8790a820f6425387230ffa158c29089d489f3148c381856287a70f642a084a70fd61d243b0818907a624a428e852111d206c41c9899d27b6044c0bf83250e2913ae0e6938a850707cc14144d187060eb430d402790f2009c3df851f0a92119c24f859107aa0f642c4858f07ae1cdc27c89290fb211cc238811d02ce4fbc37e86f30d3620ac40e8635119a1c2427584d1239a3e84468c04929cd13462688fb51f664b8400794e689a301b4b1d84d0919b1c241ea84eb236246647cb84a580da4b82013c51f0a920f541eb8027094a233421844a5888e12943dfc467093e136e38484eb1c81129628f854907aa0f641eb87370fb211c434a93ef0df61bf446f8bf313d1009e01384470c4a147c2a488f107aa0f6446887f90ff620143f187370fb61ca425284a706860cf423984710d6a1afc09d8113023a05a434a84db117a237c72b87bf1361136e46f88d311ee136c47c48d3875a008c9ed48d19ada1bec37e88df2a0627a2013c51f0a920f541eb8027013a10cc466c7bd276d009e4688027119a234a468c51f0a920f541ec83d70e020e6c2b093ef0ff21fec19e87e30fb60b2c253816908e5233628f854907aa0f642b087f90ff620143f187370fb61ca42538343067a11cc0b4811312ce1efc4d888bd8e020efa3dfc6fd0f7d009e28f8549117a009c2af86fb2b4e23a2013c51f0a920f541ec87f90ff61f8c3ed84a5094e11cc23886bf0276044c08e8695004e2344a7788cc917b152447888bd11b3147c1ea83d924ba5a0448c81130dfa11cc9d7855e91ab1c244878885888e241a3dfc8790a821efc50148798e1228023dfc52907b20f5c3fc88050fc61f5439484a706860cf40b483bf13551cde1ec83d70a921f5227cc3d909f11c2638489fb129a21e439b87bf137e259448988d9116d21e639b891f12991efe38485490aa2238c30b890c8e6f25340c38709137e27ec45b896b0a922394489967d1b2e04ec503853112511c2638484e913e21c2439b87bf0a5e13541ea83d9116e046c23987d9030e0f641eb892d0fa91efe39b81870e1213a426a83d507b20f5c4e488a50a56046c23987d9127e271239bc9d50f7e110c4a6855310f214dc39b48798f7e235422288de8f7f2754474894d0e1213a426a83d507b20f5c29b946927b60274089888510f2149c21987bf08e522164a6870b0a6e154c439c44f0afd2186a8a843912751c264a683d50e12218438591252202520c95f83f7225a012420d8f8290c3236c43947098aa61bec98487088f871beca5a47098df6154c38494830b021f0c4768885089e2182476c44f10bd22161ea83d9089e21cc442887910ce046c2728eda91b71c2ca5a47098a6a1c242be47c38a3a15f43e188db0e12234c297899c91b7236c476852f13b525363e189aa927f15343ea492987b224a2491d21d0e9a48cc4a6922891f71c143f944998aa612623e1c7c313a9239e25088c690ff016428d486387fe4a5c2cb800f07f11f4e03b92948f8721fc3e987c311f5) (ReplayFast.packedGroup 6 0x29dc50f966b148103865418a911006201439480e113ca550453b49e5873621b445e836b14d903865418a9115262a5c07084db14c1278e1cd87f9100a513439488bc93c3500450c49d3871a062c1b38e65046a19824e4ca210b4a29ba4e0c9c91382581c35189d30f12151463c8563100a1ca45418a41143e37e453649d38d46581c4e949db888e2a5a4eac5012819274e2a28563100a1ca45418aa1143e518453b49cd95362a8434c8a6c93832704039838d0b0a2726ab0855b0e1a27162799124937f55844df49c18ab61c3488749bf954229b43908a9a93730ab419143e38d8a1b0c1f149b7873635724daccfb0cb231da05bd1c313de465a057c0af016d0fae08e83ea9137226c7d449b38ce6099a05bc0b703a5026e281809a935308d44d449b1a69e515c92c49ad88be1a4a4d5c02108c251ea4d4c38d1db90bde1b582f6911f2f644478be2923f02bc48f49a7871a062c11a83af11c619244e38e570bb61ac24d2c6492491268e69584e31655267e15989ce933b147c2908d1e9337345c1f28d3e8013213c46392190ad2371cadc88eb0d0616fca26800892c7078c4e34939959616945ec461baa82155c1c6818b08b214ec63c931b1272258c30d8d7d034a1ddc00b835900e6146c2698999884216a42d086c8932f192472b499586e2221a4c9c3551efe1a5a4c7c557076648840de81510b3d261665b8c6709b632c243ac3270d3221d24c1c6fd1541260637e8c0a92f30e8c067874892e7111c53f496b8d322cc24b2c3291c95258e49c800692bb01cc0154959a8fa13324a9cb372aa632fa4a7c8dd29860baa4a6c20b0525250e1438292927f279cad6492d840208aa495c01b001e04d2120c02102120902494d5ef1a8118ee19681190c75249e4788b36822f045c2ca410d821a0a3a48fc0b7005524669a0800c92274ae489246438c96190c06849118666078c1568db111ba3b8c7808237024600aa487c3af2a15187e1b8861f2af9243672e95b89217323c7498d30920f0d2471149039d2633da47cc71b0fdd23de291856524d65402479c74d242923c61968cbe91db1534a0e48e99caa1ea2472c5bf105b1a7441687ec91c71b5495b48df83c6482a46dc3af2b051fc634186d18d821fc43f640398a6e1b42001c0030071045e0018116801b000c006471d80061c72004c00300111fbe00187ee91b3000c9b44595800616523f6c0030fd91c4600187108e37000c38d48d58656339240fc38d103d23364668c0491a7305c7498c4c919b323c96b8d30916f0e04aaf46ab8d563f4a456c39f0282046cb3248aba88e4b3441948a98aee43da452c389103d22762988d4a83db195421e40e1846a0e341d9818d03de37540f68287052a36bc07080df1c8614142dd42fd870e0bf40f186411b0d224e2a18b28911b0e0c29d931b127206943bb859f03fe3b52246c337091922262a28564910b0cac6e74879abde13b486a486f98b23c24692485fa4a61fea41cc6fd1a8500a62aa89550e0a00a240fc53728ce069402588078762092c047883a8feb5484373925c8fd71e946aa47d7859222aa3a4c659088e527a39bc3a9066a1c5239ac53d2cb51c2694883d08c6b1514307c4470b23107496b80cf0cb21d722c7c38703c60ab46de458d89da449227cc1e31ca9043608684f88b131964a0e44fd87360db4749829b241110c6291843089f301d40b144e1850e0a5226dc44708e319647044431aa0249aca9442fb874e062490c884f05f61d021fec3250c1d0f6615683331d110f5e298874b10825a743db43d58e16386a1e9c52f074e2e34403962680171d2c3fc88410b963ae42b2400390f2151400580030a4a0f641eb954d0ff62794a9489d48017000c43c852507ae0f642a281870faa1f641e9875508620ff44ea86fb07aa2d9c4a1965b2d0e14e434a89f1001611c2248c3550ec90ff61fe8878886f0e142d6443190f21c044d543d3800621e4292818707b20f5c2a284fc8773249c3a843438662510219ec45f1bed000e384800314010b3e089896683831524a0e414d8aae074c0e04027903e1692001c003116e139c4df400b93e213844df40078aae116429d818b037648845f881d306b24e9a001c02711d221e400389fb0006217c005814d111a0e34a5b414d914a1bf42a292d3088e22a2005c6fd0a8a044c005814d00a60b3c45687f50fae1f641a18189109e1bdc444807f1126196445442cf8a760494167414d82260534456853b024a04ac167c89d0b1e22240bec5570bfe06ec3a48bf0829b1b6438483d50fae1c3477a400b8226148c2a283d907ae002c0d581890faa210445289d70922573c446400393f6148c37e854507aa0f641eb873700064fbc2b1833d0ff6487436e8e331c8222ec9528e21285a1fac6ef82cf11ed002e29183d507ae002cb40809d016a02c40a6400b8a460f541eb800b013a012c05a814d81560954481863511e5002e08986fd24d213fc29d814d120627241d68f3d00fe002c7bf80d50b4d0536934853b0a8a0534485888511b1053629d84ff02261bf41eb9541075a3cf403f8f7f018a03542d3800b131e27844ae83a10cb2111c3e5400b89b61fd44bc894f059a1f62001c00b1356148c1ec83d50a8a1bf42b187fb0fb611c4402872907ae4fbc1a1873308ce000c2c683b928c2304471994331c41002e0a6800b1349))) (q (ReplayFast.packedGroup 6 0x55042ab869b1086026c00380d901aa161427583490162074e0e981bc81371a6caa08557079a031491081bb069205440ab8609013606840e9804501ed0f361e6874916060c9c57b43cd879a1d245818af7164e2b5c34c82a5071a02d4a8694d690872cb45858aff064e0dac15287491d26031442a885b03761e5c394813b2952210a53cc55708b2001c6be80d901e213aa379ca7910250f361b883cc800f14ec2ab800701622fc234dc5570de61a6c05880ab0bfe074c0dd469b8aae1bcc53e869b03a617fc04d4d6b8c5a1fba610d2c11d252b0e5868ae5161e25e45614a7d871204a40d048138aae1b4ca81853d24ba55444f3881302f929e62ab818b0e1a1b3c29e839124ba5484aa8817d02464c6c40989ab13ce27b24cac523132928ae32c8a5a92e725cc53e441f8a8623da04dd22106aa026c5f840b98172507211fc41f047d28760f88051009a259a501c53d2aa2069ca36808a83d707ac2ef8049045520be10f85de8d0308a411680470115083e070820f0d0252fa3ebc2350fad1a06070820f0d0255044178a408d03038410793bf01c2083c50186fb0e0e031453c8a2b143a19941f08381076e58343404a79ac0e29041d3960d13e928ae4d4898e94071c1c37d83ab07024c7c76a865d0cca49943278daf2c0e1514b0685652d6e1fec53c925314550ae60178c212cb1083e15c80e1140659cc10742b9857235aa479d21d11e50fbe1f78a40857338ac07083ad07020f240708557075a06341c092ff037a05446bf8e231b964f7c339823704c600c415c960d2205083e4c1820e940738b4070949901c226fc39a8a029c5b038438383811c5a0cdc0f19211241e0d54b1b82652bbe19bc9aa4e2d81c21c1c4df43ef87de2982715c6fb041d23cea6288f2947f49ec51f4e218d86565270ad2a5147a099231cc0350c71084e3fb8235042607fc9558d87123e562416442c19f5e428c0b3906285030b0414046978702192434b92369c231bf464b4de989ce37a2707c6fd1be1380e2738c7e8d2f088413242b9870201cc17786970b460ae26ffc4590a72146a6c1cd83099d37e62a194b29beb184c0684df1975a5abc6624de98dfa345a6efc6fd1679375e37e8d289ba31bf469c4dcf89c6347a2c1c21f0b06098a6e4c4e31a7d370e93886eb0a7254fa3ebc2090fae020c1b34dbd846a0e0498f8ed50cca084c1324db587c251ccad24daf846a07fc0f3891f2b12183250ec23507022872610c62518411a0611a826f0486084c6c38673147a434c85a868121e91f5e15a820b0fad36a629292ee9b47025ca974d9f8b36495a6cbc1e51df1360e22f86c89b0311646c18d810115360e024804509293606034806d2979084610884ca929f078c4a7404182a601026bfc3810aae3cf47bf81bd02a24f7c305c6970c1535de6748c0b2cd62cf214ec5ed1aee39cc14e4d7787ba09dc8094bc5978a320a6bac96b167928769328a1d04c911be23791729ad755ac0704d6982da3d526a6c07100ce08b20b2c1651eaa3dbc0bb8f769a1b063c94d4ca783c638149204c6b9b363c525fbc5230a422c92069c67d01a619825e2c5670ff248645e2854725b2317c63583eb18e12f165fb8bc4994b38ec4044c8395d62b843908af098fb14044ea94ab0991310613485d704c53046291852119052fde5e58bc107d62af2070c55b118a0382543c6132b3d29fe2ad88be94e30a9408c95b090bf106c2078f9481c3038454146a3919649b443340e18d4629fc0708a71150e2fdc32483872cc2583451a85450aca217c5504a878c9e0384b308a8697ef08d41c382651c5656420f0c1e1220128064b1870c8d471a8c2ad84512c1a4462351c6a309aa0384500855b0e1a192453880e1070e155c5fb959d27be4c544c9826897ef155c5389221171f0d5446f41e1a5460782500d66114012dd69a392da841f083c52046a394fe1a8a58cc635152d1a8e3519124950b298432c8a9694ff29c453f962d150929feab0855b08a2583453f4aad870e36a2548d2bd25f52a1eb068e0880ab0fd42ec8054950b156c3864a7f89e64442538ca832c1a0384b308a710a8e576c2b280c50ff2201490c87290ad204ec536836b05ee55f453b8a97064a033c98e8a6094e3290453680e1146a598454b85430aca1fec402874d0e52554c17b9541142529ae1aa8dca94cb1514af04a59a866099a237d05508de45921abc23506ad28962928521172d287602693149407156c2798a0294330ce443690f0940f43cc88384131ee528160c793aa940704ccab09043030b06145198a1d023229aa500ca83152e290453080cf2a7127fe54c8447152927ee037928a93f30e340d249f58a8e57624f8c86d0672439a4f6d43f1cad27ae30e89e5812e1082436c9e510da332a4f2c86d13c927a60ad815300552796584832d193927066948caf16460fac68f49a78656336a30dcce906562cf2170cca31a0a1a6467e40e18d462704070882b15060b8430d86438a422a4a30dc39b2586190c3278a9714ee1964ac78a6085c3186c070d56101c1083e1708a9681c32a4454189c101c2083c3218a77134e29845488803111f1fe44278e93152d190e40182f1111e29b41b589e285c32204530420f9382265c35080e115062a4461686b50a7a0e340d2876902460b84171891f13ca056c18f9421041e0d54321920a93cb) (q (ReplayFast.packedGroup 6 0x2e621f3c44716550f3608c966487870df475a87fa859b0de43a9409f888e33ea003c09f0e0231dc04f8701000d052e2a387570ac205043fc8c3d19b5001e04f8007114e18d467d4007800e2faa070c6270c5a1fc2061c5e90f7a062420e80c90ca21f4434386c107ce20c4a6c863111b1027e16683cd0186127c0038c110296027c1e183990a8e159440287290b4a3204632854701c2325c47b8c1a81c3151c2b287fb243a038405a8c972b72189475043c398222f0c5e5839b0a8a159447b87fb100a2ebc90e872901c202d4adc85a50c4a3a845e0414b95e22af41cd85451c12576c2b287f90ff6201490c921d0e5206c40308008813f304404f8bc90a8e0e640a5409f813e2af2061c2cd0186148464040c389b60f3423c83990a8e0b342b288050e52169463282cd19020f0c415847909b60f341668c870732151c2b287f9243206c409e95db00c21fec3ed87bd14ca38242f48189083a1f4434389611916138c06144db859a2bba1e1c2cd078614942908b688787127c16683cd08f20e6404f8547029715943fc87fb100a48643a6872903620f0c5b8409f8732151c5738891154a148453285652bb61fe43fd880524321d3439481b12402589c012810100c2052c01b809f123111e616680071791028691486830b961edc050809f0c4e18b447c40c38a42032432883e729b2030c312809d1cae259c34a811308f10f0e1b7920102d255f2166c007059a14841e183e99102346a1e1c52117f50b361668397000e151470485650cb21fe440287290de60f0c1f4888b132a34e21f4c5450aca2ef43e38c0a87870b341cb84db0a8a159440287290b4a1bcc3fc92191c1219642ad83e9111651741e18171196a216c62843e9800e2ffa1f3c3e907ce23e242dd62d0fa91fbe4cb80b51e8a259a3eac4f321a90b3e09d815302fe182416747c98082182226dc7d5000e136c3e4852111022c723e4c7d5000e1f2426dcac50a42136c56347d5800e2b0a3e4d5db019e2caa3e3c3710ff6201490e87292b721b7449c83fd077d1e7e2a18bfe89f33334a808c2a883f2c3496c8cc6879b31dc166ccf3000e14842a282cd0ac90bce5a28d4b17990b363fc921917d64b5c67d4261a54a098215fcb0d162e23dc56941ed8a42147c58f41598656009206cc5210799001e00382f314fd001e17980d9000e320468d854302b20b342b2852309fa312a0acc54301c21fbcb0495cf1a41001e17980d903da0afc003841f02b23054644854511ed056629085432a5220143948c9706e223dca308c0f073629946ae88bd0762056435a96a71819001e29088430f3e001c27c8888800f0e5c34d80072a821f223cfc88718a51d2660e8c7106da3ada20fcacf15d2107c57844f98ff6487421ed501149d0afe06c82f303da148407095cf0d3655041cd8007057e10f43d687df111110f62d28c5f28c2319a15fcaf115d62b8443a8ae2800f550434d8521000e210c15f85450aca201439485a528c2326215fccb71a5a3374196836b09c659fa0f6c49f057e10f442d8b270a42150ca9487fb243a07b45b989d716a907b629085432a521fec90e874d0ff21f1c20e8b67240249f460e891d022a3824532954d03da56e432886870f3e35aa21ec8430ffd0afe24f82bf09f2321c29085432a522014394874916e610f41b8839b14ca357445e83b102b21ad4b538b628e9314842a195290ff648743a687f9083a127c0c3920124fa352c08a8c972b723ab43ea862d0d0a1e84413869c89f31484552889115d22bc40c38543083a382453295290ca219543fc87fb0faa1d3490e8687240256e475681030c5a11a43a442bf857e210c5cf8521072e379c65a8d390a8a159427c87fa91e70e1c47942bf872e148442182bf165a15143128d56964f30546448f0916d5216e5678aa51e122bc23ffcc511a723c245cf447185362b7221ecb7328c22d92179c0d90e020364179843d08e21ffc6408d1b09fa29323ffc2f308e2298429082f3087a036442185450aca20143948c510de70e5c53c44718ab61bca179c0d905e6320423887ff16ae13f45c947ff8a4a1ffc4438c4488e32e5c23883970a4a216c3ffc5250a861fbe166856488e32abc58e852508e10bce06c82f30a421ffc64385432a521fec3a687ee94fb2b3c5b38aa48fff148442187ff16b2221e1b6829b110d29e614d939c85e7148406c82f30736321c32482bf173e216e32485451bce15943fd874d2c4e027413381e319690afe558818706de151470488870aca09cc3fc87fb100a1d043a687292402589c1df809d057e3a8457b42f3871e148406c85432a521fe43fd88050e9a1ca4324884305e619245b8838f0da6155c0c6962724fa02741348237047210846ff8c8a85e72a940c3836f2402589c1cd8a65117a027435a832504d208c43a082bf05e62b847688ae29087148426d47ff9b2631423f7cb7116ce306a3e4ca7913e11d263cf87ee81b333ec6798c770a86036467a855b117e54a4166c2cd0ff103662ad80d90de62a0a21ed4bb01c1036606c8cf2879b028c97740d998ee148458a8b8b19f6150c32c80d919961e240628df90f921c943a687ff2c02352c2b086491946514448240d98a420e9432c88090df62e2c0c380d9120a14e43f994af194630ecb008375054a4aa206cc5210cb210742a185610ff2026e3e3843c800f) (ReplayFast.packedGroup 6 0x150e00680072aba2fec59186fb0a851276006814b000e11a4aae8bfb1646151437d85671a3e138c2b0849d0ff1159eaae8bfb1646150eb228caf02722e5caa9874b093b486496b8d1a88d3052c6eb800c81a7034c33f42cd84660b345b34207a6be3aea0a5c00d0df6001c0a595a70296003437e86fb040e001a220c3a52b8d081e220853d2a062fcc322820724f24f6c1d483d124ba4a4405581390d6224aca9f935301da4a3447042079632290209cd5030c8a1cd450e8bf30c7e04e41c1925d263618243088207010e08aa220c5451a72183c6054099870a1b4c2ab83ad031a1164b22853924e21bb428d863f0842025c04c87892895052e00686fd0df6001c0a58441159618d4595444b9be21d5c9f8814119d1052e003800d0df61bf4220814b04ed11062a2955d2ad63cf469c8bad18ba031420e84470cb22d9c9cd844084ef151437d898116a22ffc22382772bba300c90d80d91b522f645de809d0c923a8213bc3852ce614e44ba8bbc82970e9400685450dfa1bec00381890c6a34e45cf844b134609dc90d814b27e232d2225c3852c8a59cc65a8c512aa60dd41198727068e0a94aaf8cda885f148c69443e98a4a2e5a006c00d1902001c006842f07d25574694442f801a32040068523085e11262248d1a885f0e9440486591a350fa61f48bfa884f111c643400d8ea60032069cf0d01a509de2258d0a80772b742718c54801b003401d820f04ee298c52288f70a862972155cc972a02306a150caa12a02292214eca5315423c2451a427780761e72081c54324da2462050c79f0ac902361558c0a8077148400380a1011a13543a1803b08b2040c14e8469075a155c79e81bd21c228fc8658277226e515c887429d8a42023401d83a313ea033c14e410389aa55042348545074a1c7c2b289f50d6a1fe40629219194a51749a79620811b0284003800d011a040ca4c849d0e41040e04680a1000e003408182a0855754045de42a18ace1fe44278e9317fe569cab587fe820714842b387f9243206ac4a58966811b159c3fd921d0e9a0284003800d0a420edc24f83a927e249e4046872116e206242a38b67134a265c3db92330b9648a472a8427085e4a943e8810322cd0236aa085670ff2213c1558567011a1fe2050c521014200ec1d288090cb20a7668584e7165502861508007001a028414e87211dde2f22390c5670ffa1d1c5e483ad0aae3cf47bf81bd02a204ec2ff872109a21c543048c83064a48bcb4047218ace1fec5b889a5132e079472a429d800e003415080a10ace1fe44278e930f420a745ff8d390aae1344695872119691e867778bfe853b159c3fc884f1d260a741d685571e7a3dfc0de81510ffe17fc0e1808903ca0f764d980fe853b159c3fc884f055502862b387fb243a14841ee88c32a021fe490c83b70ab60e9c39992c31276517435a864f018a018409d849d014231e427987d5099e49ec14e90c28143159c3fc921928ba24ec0308521074e4b0c39985e90ff648743a68aef2cd604f44a880a116c9127629088c30356159c3fd921d178a1274ae787a091872bc4b358c708f431484a808add2cd6303a24ec5670ff24864a2e893b00c214841d392c30e6617a43fd921d0e9a2bbc5b888c3027a02844d243dd8a420e8c2b387f924324b5c0a58b2a85431484aa082a109aa00ec2a283a50e3e20242b286b50c9e1fe41ee846997ea139c56543dda43224eca2e813b099e4d3c1ee42a1800e1cdc15042ab9d262ffa080c5670ff61d343fc837d2466599c3a081010d060b1c15542a18ace1fec90e80072a820ea400683350542483c24e9501249e2ef2150c007066a26542b34103854211a434281030f421dfa4d2caf12d6a319a4cbc5670ff61d345b38a7d2d6a30324cac7f907520f241a58e7e92970e8c0a5449d959a2f6cb5a8b52801b1d4c0068007007614841d288090cb215142b287f90e0e55740468bfe8077380c577400d800e0034221844b088e31fc383855b0076557438385210ab615141d2856325861fe43fd864f0e9a19ec33e86490c7e127427984370bea38ec0628925176e2d9c5a3449da2ee222c5f7400d800e1c1c006855b00750036003800d0e0e156caae912509e659cc2b387fb0e9a1fe44278e93011a03365dc8b671695023644590e0801b001c383855b001a00ee29e8bf327b61274892400d800e55742b387fb0f7a1d343fc884f0e0e0e14290849f0a8a265c23385392c8a59cc938899514fa189420e8d5529b200ec461894b03120e9c46389f50eae4fbc343808d019a04f4006494b96825ad45e048c391865ad44a549978ab62712108c2110991223e0e78df68f3b14842a2888f0ac900363ce800c932b2dac5b38c14931b150c48c4743abd61d0c58d496796562b2c96b8aee92c316bc2738d08925f1c045324911871a244245ec39b117924762928de492331484a94433f865a0cfa47cc37514e1135e26b8d6c84970ec41254891893e24ba444c4d911f90c0e1d083028b5f1c042d74887871e269243ac20f1539216e1d78db6807f171401f4831866e1aba3f8c36f13191eae1cc87aa8e071374b364303828a0c0a1f8c6fd07e11bbe38186ee83230e1c0c847c78656335a003c7c71a361f1c0038449889234223e3c0070ea7112c2238d0a81730cb405c80268d83111c5ff44dba6a61ac223cc37106de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c031870d08d22414b3589252a6e4b0c39980c50276193c35a9379199511a692e80ab2a42151c0e684690ff2246467d4469a432213c0ff897a80c7156c870806318f224144e2406384de286417881fd0546432c3bf80eb00c607dc2f68d4e87d70dbc1f5891d2afa1d2c0b88d0685e71d345f68b451cce0bca213d5830692494a1f5d20106de24740bb957c85c71df400540cd8ab609ac00380cd084e0fac37d88bf0ea60b8c2a387011996159cb0042e38ab6271c44386492d0e52bc2ed85390b6e21b417186a1050e19ec07a84f302c90fae23483eb0a8a1de45de8b6716a10fae23480cd04d60faa234c0070ab609ac080826b08d214842a2860f0ff620143a6872917b226dc1794469800e09ac066842708d2221c04e85470a42136cb1685b70d0a158c48c89a28d0b1fe43fd9219289a1d34a2e8169032e2e0a2dbc55b09e657ac87444db800e19244e386d90a8e090c290826f10da43b4866829f0f02206c26d87f90aca10a495290e289b7090c90c884f12f6545410b86150b6e43aa234c0070ab61c340808a18884f033413580070ab60ce421386fb117e1d4c4b187f30a8e136a213c007019a09ac19c83250ab6040434283eb8a8e0fac0f089188203280408043eb99b633ec6288b9f06f20c820f0c5470ff211a490c8b8b0f722e0a080d0e1057609bc121823503c60e1c14f88df217a28f40f08780819b001c13583eb0ea6109c08080410a8a03343bcc74d0ff6183a066c521019a0abc2238e09125e193c35a952282031d4c1d7849f02020ebc0fe958f0fee3884543865d01a11d4e3808bea884f0c9424f842700821a165de8beb16a20e6c52344278ab60ebc3868427020304046054427875e38f43fb80db252a443a1f5c00707d601042a3826b084e1274273870119d9127637d849d0fe6136e3808c3b171633ec3428cfc893b1c045c58ca3093a33ea213c00707d609ac3bc80410a8e156c3a987f909b6109a3bcc5470a421d4448c8cb519f62e7c1d38de68ea7213c90c83af2b065174463897b047a04ec35a820b039e0cf40e885b328a213cc4ea47518ff21cd6427921903fa25ea020c6d3075e08d41c78887000202cc05680db0056343402043eb800e09ac1f5855b117e151c0fe873512321ffa39ac55b117e394c3fc43eb8ab622fcac9426b800e09ac1f5949318161c6caee83ab24f21bec1098bbd0e7a2ffa109c3ab0e2a49e41c1887b042619941f04721870659d498d860887d709ac0039493075649e437d852107d61cdc38d8dc91aed0fae1d592790df61c541c187370e360cdc1f585210e421a2cb358c9c87d70fac390868b0c891c861098ef28e370eac93c83832cea4c6c30486b183fe036c6ac86978cda0a4a345c547007623dc22389a28c8b0ddc1f8863318a909ae00380c904d61912342c44701b11916a4989808897086c33e426b819209ac225800688d31fe43fd92190e9a4b645b38c348897524c1d386fb0a4234e42238de908950b5672182d50c4a192c0178dc11baa070c06d89328193001c13584690192190ea498b528193151c234826b0192109e48c8b9e8193151c3fc921925b22e0c00383ab0ff2560c427921912f608f411d834d0462109ca958331041608243fc921928ba04f409f884f118e545449d854725b21fec3ef8521093e2eb438385ad02660104015802d16fa17a41d38189173e107406487d10d0e2d7c1b9834703961c6c41b4469800e09ac2348545079a183c3fd874d16ce2ef2307c91917fd17be6a58b6717610f362a283ab0a4208d41e687fb0e9a352c5ec94411816150e32482d489c71c1c9f84469800e09ac21385470756136c90c958308d24b641a684e31232336a271c5210ff61d346a58b67183e30dc38383372949136e2a3874b0ff22d9c48c8c5088d3001c21385470756486442795832a5625ec11e8331041611a448c88cb0ffe34ac383843688d314843fd874d08af352c5b38c26884f151c1d582351b4e0f3648c88cb1a5659cc69c400b86fa148400542df82820e7c1e6426b8dfa001c24f86d9075609ac080c5450ffe111c08088f7101a2d7a082c0fb01fa010c06041018a8a148420e8447123223dc3fc87fb16be2ef490c884f0e9a4874aa6818706fa4f9c1d3958328ba231c0cc92290d0a041422b823102d60402135d20307020eac1358919173e54945ff426b846a1fe43fd92532b062d420a5c707070a5a1c324967304ca176c16f84db0d2d003658482a515f9001e0a58c810a42052c530800d0296384437d80072aba09ac0c5853d2a062fcc93c8645075249741e889e7252204e4358868b0a7e2bbc5e48c6f18ca11a4645426b9c221bec1c28aef16e22f241358c1b16ce1d2c90c8ebb2abe31ba135c3a70a8a2bbcb398c8b09c6109c3ab921b028231949f88c6e8297052c32185ef001a1bec0a5899d0fe6001c09c85ef029614842a1826a8bdf57940a54567a6be4b6212bcb670146095a162c37b0c662d9c051874b0ea23f343a0877905891576044822a893b111c90d446989c64df20a5c46902962a4a234c00708d255741c2814b001a1bec5918bfb03121274221855d0a86159c624955f19ae3aec3ac8441293232ba2b3c00d1a3e2c8c00385450df61cd4b438649172e19ec33f811b0bde159c66b8ebb0eb21d349cc83f31d4632ba2b3c00d0df6001c9f8943f0cc1) (ReplayFast.packedGroup 6 0x213c49d8d9d2a29026604c80070012078637e94931a510336b048230813303640048b230012001c04c83ab24f20fa404c8007001201fc1d59279019a083c2a285650ff21fec90c884f0e9a0f2c5fd8c492b064b644bd823d16fe07844ab8cd2879700240038099075649e42a285650ff61d349f88231972e352c65740cd80fe15140d487f9243203342a281a90ff648743fc884f24320eac93c960900fe083c24f82f11892346c5fd8189074e560c49d9515118e08c432a865108761f44694868706f61b7c3a0862f03961b42107c545075608d4a4981a90ff2560c5fd40d980122a4a04cc0091526001c03f800916461c1c00380090a8a02640d480d90e3634846e78bfb2cd6335a0d4c42f0ac9036690780090e0e1fe45fd8009000e06a44e040998012001c2a287072c1215943fc9219013203365fd92d919ad02662a287072c1215943fd921d0e9a1fe4427921900763124907809917f64d3c4bd4099ac122e5c1bc8d4b19621b7cb4e90d080771df45fd40098012026401d84690e0225ca004c007001200ec04c94930aae38e437e89fe813300ec04c80cd0e022c52066c099007603340034099807611a43e6820f08d2002401d86fb000e0ecc2a2898301320e141e595a7146a0e145b380d90e9e34ac3c78d730c4a59bcaaf83370d2a338447c8cba841f11a41078a52807711a450f84692c1a00ec234820f0a42139c2a28565100a1ca4529836d117a05fe1958a76807711a4b06803a814319942d9403b8142002400384e708d200ec3df8521041e0ecc66596b70c9e21f201dc20f0aae00ec2a288f7154100ee61d85210a8a15943fe87470766134438a81bd00760c9409d817f280e176c08e8c268bb734fc3228c2281430284234820f000e1484a4981c2814311a4050456793d6176c21044e7aa82002204cc7070da6155c0c685390132546431f89aa88d300242ab8e39000d10de402872916be056461a41c393be5802031c1c3110d0026031800915950b3e0e6846901b62fcc72b86650acd049609581250acd0afe3a68060801300240318007053b1c0458a80cda926377a030cadd16ce2ada004c063019a0a74004820f000e27841d385470a421594404864f00c20afc56e8b1506da278c50942bf875e21f2030c7fb0e9a283c5b38a0a8013083c290849f13c20e9c2a38565101227d415f87f90ff6201490c921d0e525174030800914410a7614e8007019a018c1f382cf0a8e14842b287f90e6a2c541b689e316110b3e56e804109b6221c04e85210a8e0b3c2238ab119f60f4c58142cf8aca1fec58a874d2c4e2ada14ec0cd00c6148414e844700c62caa14ec49f074e27d42a385650ff24864a2e8061100a1ca43fd921d10122c540048b3c819b033403180072926083c2a38add13c223dc51040cd800e018ca4980cd07ce151c47b8b3c819b2b741d58547046a084cac187f912322ac4a928b2c8193197c9fe40918dfa3172031c09100c61f34003809100c60eac3b289828123018c06680631482018c064809105390a861d79302812349741c8820f0a7a37ac04887f9000e48642a392d911b629da14ec7f92432151c96c884f28ba24eca8a88c70276031432786b50ff64874031820f000e4de4150426ba926001a0f0c707040210da064c063019203362a28919152d0326031820f0ff61d3451b8063041e001c064875103c10286107829c80c70284031826b0ea61c042a38521019a027c2b040cd89ce33b2050c063019a09ac380855b117e1beca8186250ff61ef46ad8cfa80c7018c050860f059e018c0668007100a1ca4290868b177a0db445e832b17c51a2e3fd921d071a02d426d868a859f0b3c03180a18a421b040504779875e062c1c68235016a492462088e305920a1c73742cf8c1e201439487fd0e8e1fec90e8063019a001c3bc879f10565774167479f873624e23bcc521011a0e3405a868ba4921894adc8c0a8c1f09ac0318bea8bb708f414842cf872214f41d7818b055a0d9c97c82cf0b66074422f86c3111d0b3e15683af0cbe1b1414989b90636036c19282ce8adf04ac092c125027f035c06d802a827b07f4093d3c70d9900c601887d681872104a804063819a09ac0038063024e136c2a385210c1e030c2b189190bb60e642a3836b110a336a061c3990a8e1fe43fd880524321ca496c85a50ade20ac90c8569027a04fc2a3839903664b64427849f2a2a231c2a38521018515be436856f183d183e1cc85470a421d442b189190e6a1e9c2d285db996a20ac4d143678da6062c1c883af055a0d9c11d92f9041608240e785a71169049e003826b019a018c2ed855b0e1a151c29081270ac624642b284430ef2183c63c868b1b91183e2a38c2910da183c3ced41d0c4a38923bcc0b510f618943078db91345183e1cc854710da35ec6628ce906d62212093c5db0732151c290849f0ff21fec4029219109e1ca496c8569127654544bd88c70b4a04ec09f813d0c1e327409380c399b6111c6708991018630d2093cdb9024e07fc304460f8ff248642a392d90ff6487443d86252b7233a22edc3990e6a1e9c42085a52b260f642dbccc52a02309a031c0cd04d6018a2b3c3af0526551c10481cc89b702d444341a9875e14ec90c884f2b0625ec1a6823b041207343e481a880c7018c0034469839a1a9434f80db0412250a031c5210ab6)) (q (ReplayFast.packedGroup 6 0x305c5b38b6c8787001c54e85210132290219dd50119210cc606e808c85e7044c35494e8841f1b4c0e1d25d2aa2090405581551b1102361d89221037213fc046414d8a42111c61040d984f62f8c35f90a480eb0e0ca4880dd1c72362427f808d27b609fc03a92b0819b3134a808d32811b10cc244814f0c12203c07b8045034502060408521000e156c066808d0a8a57442b187f90ff6213c90e80d901ba36246808815029a4974aa880ab02aa332a0a6c2af0e1a13e4892848909d903660038081019a02346808521029902361d59279011a037471c8d8909fe4f6c93481070c1201a403ac0750d2e03f2046c3ab0eca084c290854501b213742b187fb243a148404c808c81b3151413587fb243a0eac3b28213041d03362ad800701020364ae881c3055e14840668eab0a8a158c3fc884f102a332c1798241a4ba02aca9083910a7a062c1d884330c1207342dd82410c7e27b2179c70d059f13c489242afa976573c386858c819b15142b187f9109e03320e1c521000e03640a68be718e618d467b414d81322faa06cc081000e0364aae814d055e137429085410ac61fec90e87f9109e0534aae88150e6e070c15542af8a8a09ac3fc87fb109e4874469950119223a4c699414d875a1c54ad380b518f6573cb4084ff25fe06f406a80170bba01141ee40d98ab6036426e814d0a42151426e85630ff648743fc884f013220545f183a90eca02320a6d5cf0e6e13b40b0827b20ed03662a28521029a09ac3fc82af0e0e036487042af8ff64874107cd432a0231620a6c5450ab6573c49488790ac61fe406ccc8f11163012040c081000e03645c5814d2aba092410784dd173e2d7c39e8bac829b1514290814d174e137404c8563167e1fec90e95010c8505361d58521046a053404c8b50829b2d345cd95830ff2246206cc081000e053406c85210a8a57442b187fb0e9a352c06e83b3031a580411a9285194607bc1c381019baa0a1a06cc14d01025574124800701b21ed444887fb0e9a2d9c0808c3481b3001c06c424981ba55ac6de93be829b020429080070a8a0534ae885630ff61d346a5874d0ab63aac2908d01112202645ee8bcd055e0ebc11a81910a860bca0a6c14d0f6a1fec3a68b670ff2213c2908099102a09245d985ef055a0dfc19893f110ee1c1c5df42498702494c1e6414d800e524c06c8545029a0e042a2824904d7246469842498ff21fec3be92531815083e5d48b9b16b615142184099874e363a040c521000e020404c40cd920631ca040c521000e0204066955d0a8a57442b187f9109e31dc7498cfa819b14840668545041e1ed43fc9219109e270c40a8be2841f156c6728c051a024b64b35875912521d34b228952819b148406687b50ff21fec90c874d1386352c5f584e317b1033616c8d00810314840038099000e02042908545019a15943fc884f1216205463781c39d26336a0a6cce5180a350c96c92190015040629080d90f6a1fec3a68b6708ae58047788c5c81b321bc6a140818a42001c040809996e22e9c1d284dd258619645cf40818a8a1484066856501321fec19d83a50e9a48740cc8c9718ee352c914811301023192066c4471a6234e41e187b4813315142b288090ff61d346a589b5241e319432c8cb4800f001c066403b873600241b88e5d05f609243db40098f4e0f5c9ce40078132002445380d9000e01fc080803b0012001c0a681c303c20dac11a80b5248232ba0f0cc4906da070e5fd8cd70a8e06a61cc8884829b0404004800717f61cd43d389b707b232ba080c099001233ca02dd52124ba02ac167403b80122a4c04c8009114e00ea020c7fb0e9a08c201dc0070012026401d8101088601040c6855701ba1e240a683e90da6151402d856309aa373c5cb8cf308b214e43e3839b1bce354c28d88ff195d05362a2855b0e1a31245cb8cf31a520de43e3839b0f3a35ea02dc8050e521fec3a6805b2c0101060208101807615140038009013206a44028729029a03743c481010a4a2e140e18b56820300242a281a9100a1ca404c810083871f1c1b688bc829b00240038545035205345fd41a987d215920a6c7f924324b6439a8cd68203070c02dcb970f8e0092020c00907d202640048bfb1a360104107403b807600242244041972e0fac679403b800e00ec44380b3015a01041d980dd029901060038009013200ec443809d0082271c4b18a1913e20ce4436866d0cea03c407a8101052643ac9a792a520123dbc28f95c521c6016c1f6410181321514004856517f61fe43429219083e4b644b08b7e8077582400382350a8a026400481a9007603741a287890c9e3824b5b8cc680771fe404c855b0e1a001c004810100762862066c009164502660048b23000e07840048a93019a026400383ab001249e437d87070e3634846e78bfb1a36083e1d383df1249033600380cd03c301fc06c40cd800e00240f0820f0132001c00480cd07d20eac5fd8cd704d659acb228dce84d72e5c1188caf19ae0dd4a35420f800e00240f0820f27e20264004826b07962fea107c0070012083c03f8a92841f1c1c37d8099000e002421780cdac120eac5fd8469041e033415d8c491a520dec4e88b9719ae255c9f3814110824cfc3db96550d7a1ae42df84e78c5220b2234cb972a4a34a2217d20f17f61bec38383cbac1208c4107c74b2432) (q (ReplayFast.packedGroup 6 0x270c3ac83a70a42598c1e68cba87973404a498c05191e18d4698433b800e009c4c0883902861374290833b0787111c6e8433b874e1d5a179c5411af10b9619990da855f0ab41998e0c855705140a18a3a84e70dfcaaf816084d731e42769077241e058208acb511a962f62070c2ad0666078c17293731a8d033605a833303c6490446e82370b4e021c10194ea8103032498e890902a9009e01380810a42038406684dd185a1afc08a8a770a42137440188050e5230b435a8a530de6216c53041158102148406684dd1006201439487fb243a0e6c961864f185a1afc04c80e1004e0454139826b0de65404155853d18de2f8c1d980dd1bde551c2dd42ab97ca1d246f783b301ba38e4aa384ff0b7509ae29084dd10061fe43f18c2d0d7e02645d98c79186209ac6078d89027623d2139c0270102038406681150a42137440188050e521fec90e8c2d0d6a026413986f306da540445e832505560abc1d7836725690abe369824117910aae42d82ad17964e7c1f64273804e020407080cd022a148426e809905560e6c29092c30c9e09cc60d8bbd06ce1d8a139c52110060aac61686b50ff6487413942ab9086314208ac52109ba200c3fd874d185a1afc08a82ab16ce2e0a155c521086e200a135c843185d045629084dd1006201439487fb0e9a30b435a81150de62d9c42d8b70822b0454135852109ba200c4028729073630b435a82bb16c20f0414f87811052216c5b0852109ba200c3fd921d185a1adc60e8b551b8e1b7c1e6862d0d3909ce42d82aa822b0454135c38b0a42137440187fb0e9a2d7c1e6920106660bcc62a41158736148426e92c30ca6200c402872910861fec90e874d0ff230b435f86bb0d6e0aec5b083c104e62d842908c5316b224dc36f8187240218b43a081150e321fb2066c0e10102001c0668545055e1eb43ef826a855f31641b688d5117903360138081000e0abc1c485210ab603343d487ad243a1f7c4018c592a02350c494812d0d5222d2066c2af055a14842ad83df0676323c62c836d117a0c9442d86b525f624bc4298447243a0334706892886770e6c2908c2d25861ad4327833b191e0d9c1d782930fea26e219dc52110061fec90e8c2d0d6a216c19d8c16855f0abc1fe87a70f52213c3a692fb07860f2a1fec3fd191e2e9c012817710b60b6c35a8a9087fb148461688030d6a1fec3a6885b07950abe2908843055e1eb43ef8803174e364cb2b43df90860abe3798c4c81c3009c0408521000e038415783df09ba30b435f83fd297629da1fec52107be137440187fb185a1afc1f9d62d07d72e0c1e68ce087bf2a742ad962d0c92235449485af0fde2e9a157c0e1004e020400383df0a42026436982af2976244452042afac5a148426e88030ff61d341578a9b24fa28d2157c6492c5a148426e8c2d0d6a0aba1efca9d0a42156cb168649125230b435a87ef055d064636992350322141c5ae42af83c60ccc7508aad0f6202cc96d942081c3009c040800701c20abc29084dd10061fec61686bf07361514674921d06e2371c36f83fd05950abe07084dd055e0ab4550852107bd0abe07084dd076e156c15783ea87db36340a785ff01190fae29088030ff61d341f58387175a0dbc900819b03c60ccc089809d1e390fae15683df90061fec90e839b0a8a0dc46e382cb0d2a0c946a3431d842e4ad2070c5450a422a74070831d1a86518467240e187be15141f580e10ff609aa1f5c779191d0f7e4218d30863b1ea43d687df1006159418e8d431d922e9a18ec0b51b72574a070d21d0e9a0ab41c381e306660b9c17286950226371c9008ba8804f0204003802701c20f7c536852109ba30b435f80990a42200c40287290ff61d3464e8bd9063a309c22b86f316fa0cc4632431d97b20ec440187fb0e9a30b435a83b70ab60e3c32482af16fa0dbc2d7819b064a027418e43df997e03862908545136e1eb43ef836b065a24641cd82cb09ba34c2013c0810a42001c01384dd1006201439489b70ff6487461686bb0d6e0e6c07089c910d60dc437783f12a02189c31687110efe0a7c4218a6881c302042908007004e137440188050e5226dc3fd921d0b6e0204003802709ba0edc2ad82af0a42137440188050e5226dc1cd92c30c9e30b435f80e1193e563c4c240e18486148426e8803100a1ca44db87fb243a0e6c3ef8c2d0d761adc2a283710dde0fc436e86270c5a0384388877f104e0a7c34e88430d462de2070c1c9039622844644027876e156c3868927197e0384221839b0a8a14841b5941d1a86193c28c802681c31514290892f0aca38242f487fb100a487439489b712fa33041b894610dbe038436e414d8fe61632040c081029a2a0a1e1c6b510b5053604083c3000e2a7426e814d0ab61c1c5f983dd922654821ebd20f14ed05360038a9d0a42151426e85630ff648741eb814d088e10f44ff43d787ae151455088f714a50f5e003814d953a13742908099153a14842a285630ff2213c40a8a771482483c2a289bf111a2a5c0a68a60879b1f6c3a684dd0a42115408d83f32a9a109423943c381020f0a174c6a905d10f0e1e183ad0eca0f5c1e684dd0a8a14842b187fb088e28c476489fe863b09a4133835b046e07940aa831c87af0f342a284dd0a42157c3fc884f102a29dc1e6920f09ba151451a921b14d90f360038a9c8797) (ReplayFast.packedGroup 6 0xa6507802905e60a6c11983971442282c29a87050a5e1cbc5398625035a49c41c58a1080530a9c2aa818b14421b4c38283912a062fcc01489551452497448b8a0304da024c50b86711496281a153ca0f0536283400e8a1a83af075c1538b0d15aa2b9c37f84fd16390a9e0eb8aef15ba2c54142c6ff04d5075e59d81d710322cf212bcaf315ee2bd457c841d019e111421f41d79676075c5868ad515ce2b1414d801d1639075e0eb82850a6a1c1420f8acb15fa2bbc12b838b24e2189455b872f15b9075e0eb8285962e2b7c5788acd0536007459641d7883e2b2c22781d715de0e8c142847116290a161428ad31556028c119852f03590a1656e8ab704660fb20ebc70503ae2bbc238825795a62aac5b3874b24324b5c58741d7884606241d182bf11322b4c555837304662d9c12b83fd0aa21d2c39386250c6218ac0eb83472432213c3bd867b05520a9c49d864f0196031c14286f90e3a17b42ca42bf87460dac1dd82bf0f51108e5728acf22822a9220fc705089e10b440b85810aa613ba1fec0a325662d9a1f9c36d0dfe592a135c52d04d50fb629780a3035a29ca1f5ce8f29e5043608689ce87d30ce411742ed855a0bb21efc52f2c4d0f768d391df08223eb21e5c38f07950f3694a82ef2bc50f2e32581e687872cdc1e0c89116110dfe5048302867708d41d7899e863b49547c943038bf24d3c14942f39416028c50742e99d262caa13bc32511d509ae14d83971ac907861cd8db32a2a0dc430f83c10eb259020a6c13b093105167828b0a822b171c3964099ac6a51b40af404180822ddc08e8b948083046408d8caa804f02644ce8041022a07840138145000e34940a68c79195e276466b414d80820784013814c83c3010408a8099004e078437d88a7133a1fcc09c8a9283c3001c0138d2509ba14742ad899d04d633cc13b82af2c5a078213bcbfb11de32ba135c3910e0e0f7437642318e0e04e208ac0990a46009c69440e18f260c0a04cc0e1008202640138115028b08c445341158132038437d8041004e001c45381151525038604c80271bad026602080990722009c1358277028a13741798c2d0ff6201435a86bf0fb61ca466b82af1a3e216c0708c810de631220e1c6d32976070a13bc26b004e001c69282f3100a1ca44db8cae84d7009c0038d2504d633cc118c7072b5102661188041004e001c1cd8545076e156c3868d2509ba02641798c2d25861fec40286b50d7e193c90e872917f634a466b89b706e2371cadc83b1195e0b2c34a862507120ab41928677063a0b9a139c8550e463b62118c0410462009c0038d2505e61fe44278cf3102a483c66b4231800e009c69282f30ff2213c40a8cd7004e001c692809917f627040a6c09f1525010601383e900820edc01388a7004e2e5c00380270082053469284dd05e61fec3a6920102260dbc40287291d6e49f42d783250462335c1748d1e829b2e5c692847905e620143948eb70ff61d346a5927d243a13741cd8c2d25861adc35d82730b5e0c946948cd7029a1b741568e59189109ce4b78cb107e21b7430a88e4829b0e6c2a292cf10060fc43fd874d2d39010601383e9008209cc01388a7004e55746eb4041804e0514020827719e6001c2ad84dd029909de0208cf3172e0bcc3fd87f9109e20541bf8d291dda335a020c04105e509ce0a282730df6009c5128dd7172e2fec13b87f30286270c3ad8d1f0e4623d213bc3a72cc632ba139c02707d20514013826a829b1c1c0a6426b85e61fe490c89c317f5051600380271a4902460a28ed8804f0244380802684830cb44b640d9828a1afc76c409f8866122406a858509d607341a580b10c120554a68409184ee009c37d80070122036404f95a91a02156c46286d324ba554444880ab199605546c48240813f001c013827701b2148413587532ba234040a183a7013e1d5a135c027000e024437d8115153a13742908a4102860e9c4ed8756822b2fcc1c8853d0ab649e4a5393db07a24974aa883a925724a4405581610d9604e44959535006657bc9469077218609ec4a440d981b2001c01382770122151408a84dd093a009c003955d01210456aae8d0081b3001c0138277012209ac26e8545093a001c0138277012209ac003802709ba151404886fb0ab60454b2293f109da09cc13d86cb01b242944e186bf07d61d6208ac4dd0a4204542b08447173e0e1437d852108ae1d2c90c879313862f64181955f17c504563fc87fb24321d344e1811484d734041c286fb18b230145d38b670e96486475d955f19c9024637d855b117e20e426e80912b4e156c45f83ad0df60af429083c31c1d024641c84dd0ab622fc048898102860cec135809110720cec4c0855b117e1bec37e89c3198a1d6c3cb830324f20ea4674433b93021bf44e19495175909de003802704ee0f2c19d86fb295e14e4b4386950c92540c1e685410a422e2c67e81870236357c3818475084629ec3f043cd804e1becab543cb8df655ac680433b804e1bec2ad956b117d09de19d80270df652bc29c86492a06001c2ad95ef09da0f2c13b8753028641dc45792db1716225467e4277804e1beca578539000e57bc37d86492a0609dcb438695295e14e432495030a42050c1d389c30eae1d643af844310b219ec32793eb079a4fc41f943cd93861d643ed8521079a2e8cada8b7c879b)))) (q (q (ReplayFast.packedGroup 6 0x324c06e92f90476349c5d58a47064a020212dc39b0536349cae68baa83a3016c0e1869b0849038e681805b0052038c0e88ce705ae1bec3f982d282fb05f45d541d181c600a412d805b19260a5c5f986a12a06074406480d701b6169ca9042d786da0e4214bc36d0df60e4212dc18b1c26016c1c586d304de0ed414b8bf32a06548492e82d704b50a5e1378de30df629e43d3884f1d260db414b832117f9038e213843f01c6324a21fc42700b614f423a8bf30d4e1a8464983af06ce0a1c21f829301b616ea23ac05b084e1bec60383d91925007614d801c88af0c0c94a443f81ae551a213c43f180d09161198740840f220467c405b80b6316a0bec207086d016e02d817d00520e14383955d048a109c29c86ed0d2a115c5bd8bd7293632b222bc029175623e43c5879124321c9c75d8b6717f1109e122955d00520b4e5d584370e96486421342458e0e557493c853d27b6386c5f983d10726044c34a832519860dcc15282d30f16324c11987410312301a02dc05b19cd05f662d8cc31a0605f402d8b3b19ce0e545d582451a4d11261b9878d2a221e1a213cebb180d0ace0998ba1207505f60be8c5a852f31b47038cd882fb330c02d84271c260ce40be82b31676115c22486fb17e6540c352869f0c7e0344308829688930dcc0be844888af115c37d8bf30d2a340c6038d3d19ce047475d94c113e5115e1b984499a060e46603832119cd0ace02d84271c260ce4224817d8a7a1b4c92e9551215e4334212824f0aae05f43f290ec80b70b6402d410983fa03743b184331b121b340a7823b0056022407b80fd009a560202dc05b1a0502ae1d380aa80b7016c31e845703fa559415980dd0ec6032436687890c9e19741a68d2f18b6507437d85ad19862eac69a8d271a82042469e42b388ae016c071c39b18b62eac6038d270aa22d9c3a580aba432213c49d945d018a04eca988ea70279016e22b83af03fa1b4c0c5853d07220cc4213805b2a42497407195ab01561bc4159810b25f2108428d855909661b1436189770c2608ac07a80ef08d33b14b014457aaca115c23444718aa21642234cd0318b6324c1cd829b175629cc6934457838611266818c071926316c21fc29b003a34d221ec6fb293110de4ab8b671a3910be26f8d14848b061c1b68119048904f61d7813c884f0e4429e950714391096365949d00650b461cd87ae848b14bc05196510e9e1e3c3938327054a0b441228a72884752ec5d541cb8392072c3a043fd8d7e2c22069c65901a50fb61bb837d154d0f7e37f8b3c85d318cc1749500868f3cfca8042e99b5a2122131cb8f242107ce0f9829283a7155c0e94109830e522422a916e81c75484aa883af2b564cac08481fd0645034e06787ca80532cec01480d301c61c2ca5f40e381c6287a12bc70b2ad5038e12b8381299a1c2c227956b2ad220fc1aa8acb167a2adc13185cb0e9648640718aee84c70274131821f01fd0b362518b3684af532450f40d380522cec50f8b2301a6521c56580d307aa095c3a5806084af034c3859491074e15441a6883f089e0eac90c81b3018a07861478139843203f2069cb23143e09f409c82570e16113c166883f066e034c11280fd01fe592404780ed0e7e14cc0f08b3c84af206412b8816859b14dc30b857f04af2b042a98891159104e613e83a7031220fc385844f066e04e417482cd03c225c455b8aef15ba095c162c23305890b3655c8aff15e22b7c1668b0a85d320fc19b83a7102e154c55b8aef15ba095c1ba8b670e961c9c90c818904664b5c1a382a5160504e641f833704fa0e9c2a8870b296a113c29b857f0aa604e4069822501fa03140d9875905d2095c57042e9874e06245778add001a56ca09cc13909dd09f619a883e83c31abc0998ab715fa25ac8258121166100a659d802903c209f458a42c78a66125a13eca1f290e2b2ca6694c9167a1bfc1cd82352b262adc13e886d11d61e9c21387a884fb09f46b788de83c32c8c58a8a1f167600a4a6494cd0736078459e852d06e21bfc5778ab715960b1c04e80b307be359c5c688070eaa1894192886d109a389c34642c78dfe0e6c13e8afd1b660ba213ecea104fa18941928da084fb078c9208ca71c6223720f0c39b299253340c48b3d0a5a0dc437f8aef156e24041dd86dd0dbe172c16d8625013a3a8457e81e11b660b1c3d395150e82486413e893a87770e6c3a5874d111639ea071d2d7165500a659d80e300510e5e1a6823b1bd50dfeadf967a857f1a840e840e3943e2c8c0718b1485530dfc1ff40e381c62b72142d2ad257e19fa071d487050a038c59e852d0c661bfcadc8f0910822a8c90c884f07e625ec0fe8aa881c70a14071426d96ce1d2c1cd880b148d038e29a82bf0736521c2278acb156e01843a5921928ba24ec09d80c50552038c192826c81c7113c29a82a915fa04eca438acb14e6038c584800d029226f459b89711661038e06483af03fa54c4366865d06b60d34071832285e7074493842bfa90e1bec38282bf1e122ada15fc39b15722b345b380a3148e0f4c3a583252a562c2a154c38b0dda49c435386a1050e074433e82a78bea0a4a142c36d290e113c29b841f167a0e6c37f95011082213439483bf1ab2075c192886d2a562b2a136d31d10d9075e1c48d8b024606b630481a680532cec0eb8b2315de28540148285141d) (ReplayFast.packedGroup 6 0x2842ad854305a60d0c38683431d5636fa0c8d44107560e1c11a86d305a9028601380370576051c15780a10686064472242af8576051c01b855b01420d0c75582b92469028601b8875004e0f0201bc0370df6009c00380a11bbe1c043f982af09c62c52157cb370ab613b4af78acb0d9605841fe8489161107b600382cd167100de00381ed004e0d9cb2b803716462cf47848c79156d00de00383672cae07b401380a10576051cb228b15006e0abc5658b2304da2ada01bc02703da59140038b15014231e41e083d3006e2c821b3c54503da009c1b38bf70ac61fec3a68c79004e14e21b3c36703da0abc1c54367814207b463c8422859b001c1ce8b2115b210c4594403795662b6401b8b0483db009c15d814704de028400395ef059a10ec58a838b03da0e6c565849106ce4b0c39989252ac654da248c0070922148439983fd166d10ee00395ef0576051c13780a1004e0b341c587071c350e2e2a280270716158c3fd874d0a710b362598acb0a8a06242b187fb074e487496187332a6e24942f48b3d15ba0dec1f886dd1dfe18a42df868311b2208432d843b059a4fba259c5230a3e2cca248c027000e12cc248449d893a2c82211c027071615142b180270ff21fec427874d0ac2108c1fe88c68847001c2488423156515865628aa316ce2aea2afd2f12b81147604381ff00f50e2e2928521155d0c76a7087fa859f58fc18e925524890a8602395f2853b05a46b440a18576051c0508027053902860d9849f01420b3a080c3b3031a08d40f78387020216aa050c2bb028e028406e82da81430aec0a3818d0a86156c90786cf246a009c1d99221014213fc386838b054208ec28e8105143d1476336894d0a3902861c4818d07660ab497c870d0a7a0d9c149865f0141150e01383c1036514e60308b228a3b19cc33685b30a3308f414a450786664c7227ccd830995127624e8ab2828f06cc172839109f2009c28386fb093e377cb2295ef15960e8c9f88b31028e2c22283c4f9241e0e440d9802715963c1458444fda0623d9a27cc42f0e02009c1728391159613764408b2a89673c1458044a982922c2224ecad91e122ce20d9c0070365125e0038d248923009c5904211a4f608421e9c027159106ce0138b36828f1afc254403781460f4a001c5472432213ca26856903665454b238d53028e10e401b80028913052485244798b4653c2213c9151d250e461c8842688eb08b405292e288d34f7cb3d443f8d7e2e0a21bc6bf14ed10be0138b1487230e440138eef1629109e0138afc87230e44172442396ce2b621dac08901fd0e762a088928723009c591884316550e3e1b6829b26510dd64218b2886772b544218ad685cb009c57742db804e287a167c55b2baa0b3a16bc6bf102a1fa438742c3818203da12cc53106e6028c12c95011082212c3a0872705850ace152839d2b664fca12dc3a3298d096631980a304b254020e7c20f039d08e61a58716841f083c42f83dc841f102420a84171f31076e88e8f7b02ea411a0e9d043205205bc7aa41cf9f623eaa0acc05307f1038e0088920812310bc6a0405b80b6038c0f1809102b2192446f8ea10f6208dc05981d308490566a5d825a8123038c04894990e0e024602d80e312c6024206cd239046a19244439687295e1a8428182870c4619dc33d81cf0bea03c4149409180b6038c04887f32472078c1c780d90dd63a8413286a10472034430886770c1a0b9206cc64900b5024615980291c26016c07181e305760e3c37d80d902b20e9c324962d11be3a8411c809d041e050416b81db292e1b940e786f10c220b9493d8219140e0244687898919d5076e32482430db221945ba907d20f241ac2e381db0ece207431b86151d0505660f1838f17d22d3c5fc8be11bc605644c48b8d0f52300404e874d0d52490416d835b1dd5083e6648de3041d0b9602d80e303c608ac07780f500aa13cc23442d7871e253c5ba906e85a71b4c000923501b61caa159c0e300b6036412dc64911be08e41aa962d0c923a840f1833301662ab470292db039e0814172409181222dba071c25b2926096c1698cc300b600a4b2d851d0c920e3caab8c93074a038c67382a505650b4e02d825b071e51d214bc00f025d096e681805b04b609bc01482430db2192426d888703a2559404e833907360a5c87690cd0a7252bc37d829f0f02206c2c38b8d17550ace08c8375030e533c0cc81d50e9652c4132425b9a06036466180291926016c324838f04b61becb4394af1b862eac29c8119026650fc69a866109e63b1432c906484b70e6c01485a50f4e213c7498b9d04b6346214bc133056640ecade8b7a84b714bc6f3420f97022e3466a41d18002036c031872b067505f6a49814b8e0e0f44248814a81c7108c02d40d9a976016a048c8811739016e02d8c5a8103152406c405b80b60204b22955d0e0e4fc40148709180e05f467340819a06038c02d836d01021fcc014839b03a2384c6938d3d041e2eac21b8a730e960a6c3f18c9301ba0ecc048932102763b14918409199ce52746a085490121083e3f98d3d10261b2ca4e8d4109da4a4426c918e83a30204071820f1a4e2eac5b395410eaa016c3f98d3d030e35042a484550d6634d2040c6fb01c607441cd80811c26349c5238baa8103038c1cd81d10df6063402d838b0da60ab41d88db104b6)) (q (ReplayFast.packedGroup 6 0xa1c05d9589027d0b5e3128647005e000a169c28710d20a52168c6d50dae0342166c36f275a49f2165c34927f109b60008424848f00045d542318a6e362a107cdfd2209081e00086af040d073e0e7820f04620f7420691ac84631064b17421380023452105cda501a1081e422913883db15342c441d1800231d41038be88387000467341b9846a0e5a0d9c00118b5052e54382868293000460341478002330a0a2d3d3037a0d246ed41178a6e15544198907034904560008c92821b0004a4e410b800234f2081c001153d032e0008d02818f000467c40c38002351205cc377073602e204dca83154207ec50f403182ba13e2001c235075e238c1438235075e238c92c820b00620b2413240018006000416d4075821604d2031d35f1139018698e8d4d0d01009e21f8ba68007009c50f80030365002e1d6945a800f0d2cb2640038006002ca4980068017000c005814b000d002e01380030df6377c1c2955f0006377caae800b16122b2c6cc8538806f4a5ca328073037100369e8929700e603da005c6fb000e540c29e86d30316127c2ad80032aba1c2493493db046256ac085893e800f009c6ef40038e0210ba000c075000600040038027001600345768037042607b201bcb39093a5494559400d8002002c003802700c5002e01b802715fa0034013807500060004005821316462cf456e837706cd002e001800d00ea00041d580270a8e018459182352b062cf40058ab6801b00dc0138afd0136000c39b800c813701d40008037004e12242a38aef16462cf44598ab707da002c90c884f05ae24eca8a88c707e20c7406580c70cae194c35b862d022d003601383fd00020e9c03a81470312001c04d95cf167a2bbc56e800d118e0ddc3d1409b87fa1b2c2ad86af2bde13b40a4896b23ed01d60019493013501860138b23156e2b7403a80608137000400380270136030c00187070002001c01381ab02c20ff436584a92151030e16c800281372bb4031c49712f22ca2001c42f004e2c8c01380630912026c01b8001000e000c57c8aff1e0a0dc45798103028a030c5684003804e018c244809b000e043459c81ed0002001c013800315661de443d8b050c4a147a001c26f0002151c003802700060454005410d821a026a0a2c2d72a560c94165410d86d60432081c02700c6122404d800102061de443d81450c4a0d0cadc41038136018c0008f050a8e009c0818523088e2cb41718b0280c7009c0318b22822b1df45824063813600dc003802700c6136c08a8af915a20db408641158002001c013836b021a2ca44c687f9022a213c1b98b04821b0004013852502073c1429083a70a8e06242b2871f0ff2486416b85690596128c19293ef2a56107458140638136000401b8007004e018c5538af91e0a2bcc081826d15a1018e000826f000e009c0318ab300062c14081826d15b1018e00083a7004e3c140818521004e14944fa80c500c5040e0e88b088137000401384dd05c901d617b83c08003009c565800100ea0b4a000c10d0002026c003802706620f0a04dc027162a026c01383910002001c0818ae716422b54379829b0f5a1f7c26b8b1f013e0b32081c027000e040c1ba8aec8207148404d802715de150c2a08565100a1ca417d409b8002573c0e14001821a00dc01382d315fa0004013810301ba009c292806380c6001c013839d048e2b72031c007004e2acc03182d10c9e54c45544001800e009c2d5839d0c9e000419d8b0d15562c3c58b8447083a026c005433b944a009c0318e090676111c28e8b24867714745964063944a148c70440018766037411a828f266a06341ab80010796138c27082b700c5040e5868ad31556040c58742fb804e1bcc19d42d3804e2c8c01383e705a50b3658682cd1601070e0a380270722070c00380270ab657bc276870d0d5e35d48fc41c3a976001c01381c30a8904360138aca80eb524c124800700ea009c0868b23004e158455b82fb165515860138b3c821b009c56e4001846a000408642fb81460bea2a2c14710da1b2c19c855b09e257548b0918f07fa2bb4588829b15b1150e013852587ce2c8a291caaf088e2ac2169c007004e0b9459b802716462cac32c82d31d250e460a38391157d0b4e42b872505a5147e1b8890c8a3b1bfc714438b86d60e2a271c0db0a3912ceae98e1c841f135410744918e863b121abc18d06ad12265fb802888770b9463141478576051a218c4ff18f9063e0c789aa822b1c044f1403d807a04521e9c3d308473f94128887087a7453496e9170863b151c18e8562829334fc0a48ce88783151c29080a31c310e3e67e83e519d90b2e2a282ca87170e54b2f436786ce5402165c39b05950dcea8a864f1145091e292824686cf18cc1a1c84105ae0fc217dc6330fd6275a123c5650ff62014394874d2c4e48040c382468207040c5b342f78e960b5e90c884f11ce5172001c36f05ee000c3d3411f854a0c9c08f424786e60e6c3e7824711790b562fe93a484b308cc0c3825885a71504b5c42cd86d60b32168c815240e0bda166c32705a10ae643486228293052416b41c98de61dbc1c74037857600da001c5470a4a278c2b283990006072417d42af8e1a46420c8c06f284d03663558a9281432a744488a76806f051c01b802701420abc37d819101b239120c8c1911bbd0abe01b82bb028e) (q (ReplayFast.packedGroup 6 0x4cf41fd45638f36462205bc563016e27bc4d04569a0f215a47bd4585999e14922b4c167208d15962b290b90b8a42c22b2c5c90b8e43f21d1c17920ed074e0e983a302ce05d483b43a39eee05ac7af40cf8746153c06781b50cb23b9a2b1c0b7233610347d144db89b606541d183908ac3033c3ae825a8ab7140c9ee455786de18ea1f5c39b07d5151e22c84610269151629a8c3e895314c46f343dd80b6030a1b3c36709520f744ec82d88a8738e427f8c7a898313044cc851a8a834ab452c42738a9209cca7941b18aa20e9c0c081b08a7b052427ec211048d05ce4678f5f02e640a20bbc53d09fa05e40bb8f528a7b3d848438175205d14966f08d5102ce38020e3c70b2921020e002808306c20d3c017862504ca071a108c6170422040a268c329054a1a6437042118a4a0eb42ab81bd02a213447bf8f3d2a82185c1c1807f0bfe182493c853d0342069c07f80510a0219d42798211045514f602280432d0114e625982da8a4b1cdc30b826c887705541cb80cf0875111e1cc80cf088d081e3868206819b033416d43319d260532066c4dd064a032c19681470206016c19888bf01990cc6065832d028e040c02d80c309ba06cc1988247117e1c341cd8009109e149408a829b21c1149642d814d0d6a39c2198c3310292016c06180cb117e0f6408a826b08dd0cc602d80c301960cc42378115117e09aa066c05b01860ab46a3838703c6033434a93ed1c3e091a291c5cf0baa19fa290c7390e623cd228fc2210cf11476206844c800300045d040918002024202dc00100b500a6000802889c70004422444d80021132270c0012acd13760008e1289b700046f144d78002338a254c00115b5128e0008c18893b00045e3449780023252244c0011a3111be0008d26888f0004636443f80022e02217c001193510ae0008cd4884b000466443f1800234721f6c001165d0f9e0008cde87bb000462b43cb80022e921e1c0011a450f060008cfe873b00045fc439980022f821cbc00117ad0e460008be8870b00045894375800233c21b5c00112fd0d9e0008c2486af0004656434380022bea19dc00119710c760008cbc85f7000465042f780022cd2172c001160d0b8e0008ab485b7000459d42d9800230ca16bc00117750b460008c4e856b0004623425d800230e2125c0011711089e0008b7a83f7000469b41f7800233620e2c0011919066e0008c84832b000463a417b80022ff20aac001196505360008d3481bf000460440bb874e154449188530eb2231c0d886b5029902e67e292e4802f07d405d40038006596411a92412b1e38f40fe83af04de1fdc042828705a20ad447189d30702005c332825f0cc602e406e822b12b6515c06f8b8b05b2443a06fc00128ae00a406f910f1d8e2a0a06fc1190116011405dcfc3207240d40ec9044817300040fe83af0006596411a958f010a0a1c471801704be198c1148029064a08ac03e86670c4a0e041b487f705a20ad44e992411c7a193c06280b90176037c60581551d8e564a0aac399023205ec09d814304721b0c6a140df800200a406f81fb17a22f4c5e786ff07361114a4f40df87321bfc6d040bb870238f40628d0517d6328ca96889c81732e2c16d8b4b16922d0c5a986ff0a9a14b405c403f82ce413a00bce3d002e037cac78003010a0a1c06b803f0042099c10f80190176515c9528a07151500fe71e958f0006021414383af056a005c00c802101be07f401f40bb856a07f41d78221007f38840af9330802f000c13381e52b1e021414382b51c7a07f400b82210cd6088c99880ff0329005e000800304ce07941d79659046a563c042828711c60e043fb82d1056a274c9208e3d03fa090c13782f10176565444f8e21266208b42038155002e065407980290cfe4a9437d870d033614cc2b9803e83370ebc0019659046a563c042828711c60e043fb865d0cfe1c3437d8267254a07f4aca868f056a4cc42038e21113e0b444e992411c7a27ac121826f05e216c424d856d007f00fcac981c4807f00fc27284df1a7500fe215803f053e11bc68f403f8f021dfc93780eb0336456c828803f22a1066e0fb85e7239502ee000800304ce07941d79659046a563c042828711c60e043fb82d1056a274c32e92411c7a07f410f80290336089c33f870d049603fc0ca80e504720f8c05d8a9c844f089c06e824b08a1089e336822701b64eec95291331fb6432c7c1889b0f664402113c00100520654978812f209e42040b38f8283370004014821f0df622fc33f9457254a113c0ca82390d121a3c361824b25e204bc113849b09de066a113c5710a66066e16781f503a506560aa9246810b191cad040039c7a023c042818b071a0b5c0f3800281772a0c05d9593147102ee4778a408137023c0779574810b563c05d825d070e0e041b48e3d011e02740fe819b2aea08ac11386690cd60c94a2b8a83010a0b6451691c9145e11145184085800200a404281950e9a1ea4012809b1d8d06560ca8a6e83370004ac780bb04ba0e1c1c083691c7a027406281fd01ba03c407780290456089c334832528ae066c17182e50aa2385c0558ec70e960652172cc0b010b0e6c37f808485c70b6c5a98b4716922d2c37f844523910b6e70b82d98dfe2eb20cdcd05171614c40cd874b243224ec5f540bb9c7a023cac78235075e0b5c13281e7009a) (ReplayFast.packedGroup 6 0x4ec03f821301ba521c03f854306ce16bc0f0839b0766488429f8d89027607cc217842b09ae2224a8083e71082213c37b864f1bde0a540b1834d263507ce11383c3063a54041528841109e1e4c37b83010c9e07ca113c9d9068e0d5a109c22704260d0c1c282e5023e0bda109c531023a0e6c6f3836b042610ba08ec2fb023a0f02113c227049610fc08f83ca874b016c45f83a4859f009407b804f09e20b3a1d2c07f1b12521c02d810928ca0e94b09810d0d9647721d2c70d09ba04348ca40b7816e009219dc2cf00490cae1f2802485f3025c4ae42c58936225c39d42a38666163a02ec39b0b4a1e9c427832d0aa223bc463805d0f55084e19586ff07360dc425489891b421fc41f582a32839017609d86b509322a72012c213004a345c29a8a8b089e1c14a7e8213004a345c38283bd17ea0b1467683ed1a26017468887f3195223bc58d405d88aa34242938213004a345c3828a8b089e0ef45fa855103120b1467683ed2232342c20e86b30fa21d844298860804b009462183bd17ea0b146768d0907360cec02e40259a160b146768213077a2fd41f6888118fe0094a668d16804b0b1467683ed15160ef45fa821329922e44012823524a60d241c395830749009642987590f525454463893b28ba009432780c505f24a141d78cd0877b2a2c1628ced07da0e6c109948718fe342440c8d1706e209ac62194c91722342c2a686591d2650744298db3064a23cc65443a58f4e187c65442c59516084c227870b07e62fd42a882c5075233441de855312e253f440b8b1b1a2214dc68b88ad17210b161f98bf50312084c385801518fe0e9493c95690eca0af45c88c431a2e32a41628d0887e7084c385844f075a0844aae82570e7e0af45c88d171a12310c2998ca92a0a34421f6c2130b8a0fcc10985c5299a310c1f68c7f003a342a1f6c2130b8a0fb41f9cbf510322a2a1f6c2130b8a533462185350df60fb43a587d91516113c6848b6717222fcc21695210d2a344408994cb29fa149c26a923b1a250fb6545921928ba171410980ab279e154c40b40ab8aa202aa19dc6ff064a540413583f310823344a958c7e85c7074c014429d919e0a740b941218a1615f2000c00105c60d0c09083ec8003000419d8226884b0e6c02e44058842187428c43fd87f21f141fb43bd8d9611b401943a180b61c32169c0c905a50da608a888102990d2e0bd8e9309390c0e32c814c85471a0c30a86bd11c9097629b8833034a3c5403381be83bf4a7c26541cb8aa21eaa080c1e104ba040c36c84dd117e072c08085ad03c6091c065837d11d20ef20e5c1e104ba072c12386b503ea1b6445f84dd03be07d41d080cb0a621ad41de94df0f4e213c37a854d05a218cc24441df884a077c0fb41cb83c207d436c870d117e137412e82bb22fa032c1cd83bd1d861e9c3d481cb243a091c0e192290d061edc2df839b05b606cc4c486bd09cd097608186d90d3631e401484b309da1c3408686cb117e47ea0fac37106f609720f0c36d0185077e2a683ea8363213c74980c68307025c242406380c64b5a09fc35b27d104764ec842481af0c0c20140b984f60ff2016c5890b4616547d040278d5626bc6244015889e005200bd29325290056014801507560f3c05294ad03060d3415e83d1297e49e4a8b948704de0edc0f080d7002e03fc060802d268e013405c821b253e0a44331811d2906009c5ef856920e23d7c28e9074804f1b2c6f68569216600cc2e18027023204fa08ec11d1bda1abc2b290b304de177409fc1df0ece1dac3c18405054641b439c8f6c823b07d422640b981fe078406b80c1009a1574a2f844a802f0eac1e883cf069a02940f08015295a060c1a59279290e01f410f822501120864077813f0522515c00b948302c2534200bc3ab079e0d34148858109aa00a41a583d1064a0af4a8b826f076e1abc277951b02764dfc2f4801711ae0a1c2da80b9023a046408d81b117a904765d1811d16f902e682982a306d21e0495180b886d309347e341998bba309a00ac199014a0eac0c183cf069a0d2c1e8948707ee520c0b094d1027e00520ccc089009e007a0c1c183075649e415e8133091652d20c1c3ab24f20af4099853310e60eac1e7834d07a2060c00ac28f043200520c1d4b5075649e415e813329060f3c1a6834b014a1b2c988811306d20f44a8b84d50ad60c94225945f050e184c33f85d7045600a403e86cb0066060c01387450e9a0664919852f1a51112e2258290889b15a46f69041089a40f2306c133090a5212304c59b151917d6429921d08de54040d945e786ee08a636f852d08dd0296a38833503fa179c90783ab07924efc9c2834d0d9a542c06b85f70cd208a405281f113d24e1a2f7c53500b5179e19a85e6824f07fc06d812687e3540429483f08bd326b4ac6815e8bcf0ebc983834b03fa0c6a093c3af024d17262e481de8bbb046408e8ba28bb7028c52845c7823633ba2e2c6ff1a2d16de78a93fe8b6718446fa45b1a76a15f20bfc17f150516be195832d085d16b61cd83a5032916ae45f870d09c653da19dc11b06750db602d810280bb0db437f805d077d081e45f820689a3047426845a786663c2a0b3d0a71f72059c83445a38b12165420a8fa28b2b106420b91ca8b23046c73545899f3e470420d91c28b0f447c7be816f20f50bb61c382ec87f7))))) (q (q (q (ReplayFast.packedGroup 6 0xacc54044898912483c2e3801f0c5a14cc17b81f302091226907801f0c5a00a429982f70ae212240f991248b8f483c679862d0a66007c1958a80874b44940128f82868f44642068f8283bf0e946794105a202446495f835f225a10247c1401f820a18b4299801f0ae21134879862d003e15c408291030c5a007c2b985710a661134082910f0c5e483c014854d05ee10347b98153207e077c8848429074a171c2eb41df803e041431685710a661134317815305ee077c199943a83bf169c97441538c5a14cc2a682f709fe140410e93430666088c0a984d30b9a2142082c62d0a66007c2b8844d0ae6483c014854d05ee0ab425b84b906660c7ca10834906aa041407f80fd013a023c5da8d4703c61a54132862503be4204878816d1f0504161aa8349089a085410e93ed2c6e4d0c34a8021068e03ec082809d04ca189408381df83be34149d0899b0749077e7e686ff1715041e880912d0816446200fc62d0a66007c1fa944706be58742cb80f705de18aa00fc62d003e1f0c225401f8c5a00a4299854d09fe1404264833302ca007c083948d03bd007e264862d005214cc2a681650262012c00f44c98c5a14cc2a682f709fe140422292c502a6132431593430b9a50ea236d3ed0692087495a444da88e0d7c07f444b889615d4236844c8c5713fc280862a8c5b18b417b920f0e1918b6199862c8c5f440c883840b21e518b69f882f7019a163a2a6c53b0a6e0bdc907849109e60ab4316854d0e1a22fc8db462d8712358496695e8855f124427982ae8c574c642644629881e4752125c52d0496031c20e849c8c4f14bc5b3947f0939000635780010266419a30fc3ab046a0e046da461da2da458c207916a8c2f0d249c44615ad0259d409a420b8592082a307c27503c117be19c858e87bf0f7c58a45e9875e08d493345dda046400425090208baf2e1c1958b848b8b148c9b745c3a83e170633582928b5f0acc2d745bfa5ea4d2a2dac669052516c67dc840f1f3916be1958f968b4b103c7b845a3a5560d2494245959fde3fb42078fe68b1f1c3445f90f08b17086c11087848787444c20990f4857f0afc1e14589809e4c5217cc53308b252f417c851a8acf013c05b4565843605c22b1c08f261e263c073456181d2039c037967c8a9b042c195846e8a8b019417f8774889b43e4226911a8a874f4450480fc8a8322fc38682808a3b158c8c242778eb2486447987a704ed14667b790e902de41ba281c41b1525139e4e681850d5e412a272c5511159137e11981b289bb2a4c52986331541135e5508a93146a2a6ca828a52888f111c0fb44c58c6611ba259c6330365127605186330869126e1659284893315f4336857a89130acc67e44498892441a236c46d0816103c888446da1ee0fcc87a444d8652444a225d1252202103c8964449a20a103c87944458a022754a3e88b0885b012421683f6885f473c8cf8329238d10b62998df2882346e419491f08243140c090402588220092209c4130049103e207802488371114012440d881a0092205c40b0049105e20b80248833137c012441588360092204c41900490fce20a802487db153c2b043b5a88e1502059c0b307690f9e1b6961287cb205c02d43cb885a016a1e4c8fb06d90f0e2a2836c877b206402d403b8a6200ea1dcc0970acd0e9637f8d28870b4f44b2e81ce852f006c14b432988120092093c15b024d0ace2728024853f49c440886e884eb091c0a4855103860b7c0a3424fa3b6473c84c84cf09422a72075c24f0b8609d414f87810efe206c075858a84b7425c8e584a123ad033e2a985b0810302044488a9c810314dca478c7b019e1bec00a82f10d9615441088161073e05040c48113070a096c1598c811836321c20e8329025a322c04084550fcd0ca61cf814103123194152888306521e542249082856705040c48e4718a2526465a83290565096e2a88c8f1a624d6412d438583121afc62c8c8f1a62096c3ac8441293232fa067c2f10d9608440b081410e16005485486bf191e033c698436b8d9610dc8014367832614f203cc60100f2154c9404357816e0d1ea2b867c868b2a0c1968a6c86870224043802a82e701a477e883d02bd05c60b2802882d705ac0b88172863b374c0124177812e03ea0b5c17713fa05ac0b78f5686031704012410982120092076c021003603b217dd4cd00b5073e0e7802482e305a40b8816d1eb5065e29783b9032d0bde2f7853502050b9608c839f02821544b3242cf87664a4c00b82a905de498213fc4371539092632f86112ab5089e79882271fba093c7f84227849a09448a54213892213cc357813309c6000483341f395421bfc5414109a30654cc8bf40dd82fe287a016c02d004901fea43805b00fe0424052810d0d9607cc06e84ed09220cdc41884e323ed037608480a50492084406e807f1b12084c113823b1c9e0b0a113d487021202946c4807f0492084406e80fd28ca0d1433582cf1b8a0b0a109d4870212029403f80dd0766488427f85091b12393c13f84f11be507cea438109014a01fc06e86cb021a0ecc9108d8907920d341a284c509e2474404882da8213521c1d28108823f19ac08eca07004904260848d89027601fca4381e1023a0d0c1c282e505ee1bfc08f411da90e078403f81f3278a04720f9d48700b622fca4381e107660374910853f1b12) (ReplayFast.packedGroup 6 0xb64079c41d28f1036e056844f0e4203c406d836681e31ac470d40db8162113c22180db013e045206dc44f0e6e07da058c44f08dd02b6227846f089e0534227800d0366113c0f0852d088618cca8088490f825364195810a814f0ad416882d70946027e1d380ac80bf113c00681b2806f4d3c01b4017802e0294227805b117e13cc24880cd055e0ccc2d54017802e027c02f80f5014a09bc227805b117e1c340668fdb225a43842c781d9043e42f202fc0170162003407b964908ae017c161804f023a027e335953080bf365400bc0f3075e0294006844f00b6005c1ad828b0512017c04f8fe105de08ac19182a910b6165c23c81f10972098202fc44f01e203cc02d86710cea22fc7ed90cb1f06438489b913300be029a00bc0db075e005c04f866b121d027e07981fd013e08aa058c53b016203c42b781a281631b3429d818b00fe113c1a68363047608f4210818101ea03c405881a5035a0494104866b024e0d1c2ac8485091e0cea0c0c34d2b85049e09389e926da01ea0aac14d1102549408a410da5ae0522076c54f0282060496c40d3846a26c414740ad883a034a01bd2a506750036006866d0cce113c056838104c622dc9f283cf005200dc16540ad889e003433380ad048e0334327805b117e030c065814d06fa23b2056c05b016a573c750820681230a4c10a85a2801b113c048800d00b61c3445f910e813f4a9408e4091801a113c04f8091066e016c05a967509e61abc2718491239d02462278029001a027c19a8337015a045430780ed1e7a043436584f1012245d48fa8279204903b61c093e50cea19cc22780f301e2035413392a503ca0cec12a84f0815b113c014807f0c1d027e04f83d10ce619d475080f50919027e227802907020f44339924f27f651d41d68037816a183a006c44f00b64d3c01b809f001a08b4a0f8293022a0a041e888be80473a4c0aa400d801a0c9404f934f089e016c2378023070e37640f183330ce2507cb2e942504ce361c0f087b12642027405a852d09b6091c45f964703a1008e006809f006e4d3c121844f00b602b40008003022a07042f9954b0cee22fc2a092a503ca097c1ae802300e603b43bb81a10426119c7c190cb0c7244020e0d34f05de1502056c339001b027c01b844f07020cd49f283370052078413a8381089e02d463d81a12cea13cc00680f71fc210c204fc037089e03cc07a809f0702160c1e8409f81ae4d3c02d8541022900de227805b0ce600dc07a82670596087c927870c806f4d3c37d86751bb208b411581e5013e4d3c227833507c200a40f0811503820a041e380f7016a02b413a8255006d070622781e100520e0407880731412070433993e504ea03b430a402380463ee20e0c38104d2182c11b825501d9027e22783a0804747f48bc91d91d364d3c8ae400182065504011805b117e000404f80cd048e01fc0e2811501960dbc18181c0838b091c1e081c5029a0dbc0f64023866a01fc08a83b1249e0f4437d802307b9023617a8f8c804717d41984001811a008c26c86d92a820002046c4d9241e550436c88bf0e1a14e42c640238762040c046843301aa13b40eb88b9029e008a276c2112a82136436c86af117e1c34271853909da47e226cc103077a030a22ac4d908aa15240a189c30eb61c8c25346299e1206ca000c4e309da14e400044b3896611ba217c4f328ae10ba2b3c56701fd0f5e54b83d7005218c40a0862d152610743148a6108360fb2318c211148118b63148a848c5728ac547462987aa040a1d2c3a52389051629b8555028906b629d931b035917b610e82908bc34ef488445d7a39a18a48ce45c79f5200948d145458bda1a0c2a244b189620ffa2bac6fb0aea21fa20fc40d1ef50e968ce840d1f4906a63178577089102062278b370a6e06a4680870b0e7e0e0c1e78c050752020467241a983521bec20f844f166e14dc63d8c591a86171c4788835074a349404e8d5905d2323a2e3c41f0a6e31ec2e341a9883e14dc63d81a918f2249c2e3cc591a86109469241a98352107c59b853718f6171c62c8d3b1a62350c6fd801d0dfe32fc1ec8c8e8b8f113c48b8c048353113c48b8c050a6e113c2bf853f083e2cdc63d8d4318b20dec37f81a919c910be226842e82b3056424785a58b2e24f400c9294878744747bd8415004a449c87d85e12211054e0a983c31ee2102c7bc43c388120f0a2a6d041208a10247aa44c99ede439c20690e289133e448c0840d231911b684f840d21210f0e87c840d07850e9629b81d6868f52849e1946524990bae7d4840d2345074e0518c3a82a70f0c7ba4105a3e610248f340d981b246dc8f3840d1f6d036606c91ab082e3e7206cc329004a3eba00fc62d003e122429982f701b215cc2b881050666074c1af862f0446054c17585cd08d9074e19984b7097201b49b5808b2842011c1a493ec820b074c1a3810483a70edc0f940d98c5a14cc318862d003e12241db82f701b207cc225415b9ef216947bb40d98c5a03642ba801f09120edc17b84c903e60e9488040d98c5a160437d844b099218b4299801f0b02153401486fb0896056c0e983410cde03620adc62d0a66007c2c0854d0df6112c0ad85c7253e18aa2e3c581005205941a092db00a219bc4d786ab04ce2932244c01f0c5a00a429985c7241e12242b985d70c630cccb0e45d7a1ee)) (q (ReplayFast.packedGroup 6 0x21b407940f58002000c07a8553020601142a389590995040e000838d29a503d6000838d007214dc6c28f2e81e72a740b086cb0a39033621b82ab2111000e00180cba99a0002046c0f3011902d607980f4814b0f54000400b8dfe0dc40e54001814a02d437d800b293202940008149038607840a380cb048e0b9416d40cb814a002c05a86fb02060784237852d028e0ddc0e180cb002e0b6c066867f0c4a043407e80870e421344085410d82060db4a2f810d01de59d427186af085d0436263822a819b029400580b50df6040c1e881e108de49e406580170cc6089411087b101fa03fc0d994570b8a18cc1d240cb816a1bec05281e10206005c000867d001605240e18189074e0b6c0a0843d028e0a94172824724f2386c1aa83d1022a089411080fd07b603140d995b30eb206ba05ac001029202940f080b50196000413a82da819702d4052800b03c2040c00b80cb028e179c420921d2432213c066893b12f6251406281388197040c05a81e10196573c25940cb86da049205ac0a50016078408180170196091c63c826d021a02d40d984c506f6002c09383f10dbd049e90e94070199043663c8103000249a4b4080fb018a353c35a84f30861032e05280cb03c103363ac893b019a3aec16d40cd8002111a065c00b02aa18a423740a58196483c06583a90206029408a80cd0df6051c93c824703c20b6c44e874b029a4864000810c819b00040658149020602941b440cb819600040a483b7019a15441db81e106e20db445f870d0736040c00b83bf283a1ea4327921d0cf6189411441018be60f32061c41b21cd02ce2e9882480170db445f800105b6032c0a480c303f2070a000c00b1dde0db4066858f064a002c1f3817b0442040c00081e1024e091c298837d001604041b688bf00fe16b405980cb077e591c3d482511caa06ca059c127048e0db445f80b282f7049c123836d117e040c03f85ad002e078433f86251b42032a093c00b0002040c34d826c8167040c03f85ad03c21edc6d0884103620652031c08900c5002e081800103c2049c10882470a620df40c3801700fe045413681c300163cf40a885ff016600a40a384df2b31049e000836d09c217ba092c4e30d5e1244279912081ef08bc115833903fa080c993406183fa11d4030408d811a3d9a07acf5f1b9a1462079c07d0a3205b41d140f1a58e12d2070d1e92352103c8f140df86223a2a06dc415004a46ea063c5b11f6d02c617591c880bf1c1402f40a7814e0df454980290162040c3858a930a5e064c5208a77075a095c15e81dd14da046426b819d29061d2c0708a9c8163040c38580230aa229dc45682df1d762a6c53687590ebe25c43a68859153a1b2c5b393eb0562294c327867b0cfa19042d940a784fa040a04fd09d09424772031c04f01fd00ee20c82b3153a154ca4193091465008e04f803b00c6008c2c98017017e3f5c385844301620f3c1a680a72d0a0a42058c09f0076018c0118593002e02fc7eb84430756029e053862a804700ec03180290e16005c29b8383291e0f5c6f5883f079e044cad783250726520c0118a9c8077005c03194cd0e1622dc0588381107e071c19b803a81631c2c0d583d507ae03a40509483139a1abc1f79014813f018c04e80b1013e0e043858583107d02c604e809f0162018ca34803b1d4219c424640b18702018c38581ab002e529492486670c3d00ee03194cd00521c2c00b8443116e02c401d8a2e8163154405880c708e228c453482df1531031e5138a6305be2952058ca7508e2295a056ca930886029e5308471152d027e0318017013a51a40ee4063802e114202fc53505e5016e1af882e80772a3c5338a5b00c62a52011c4192b91005e227800d00b622fc00b800d0df6113c01d8023029a070c00083a927e200a493c8147048e018c0a440238076017c00b800d089e110c014814d04660dec37d865908de14b420e8023029214f41d68187093a0af43dd948b028d00ee221844f001a005c02f803b013e11ba01dc6fb022a386c123862708dd008e0a083ec802f113c1ee400d889e078402f844f0046003400b80c706ea109c0ca4017801a113c08a826b016100362278023001a005c0f081f500fe02b402d8443014e00ec1ba842b064200a201dc44f002e0784056800d088600ec0fb82d901ea18cca80843f0f4a036a01dc44f002e0784221800d00b602b4011807f014e037c12381b32a0200ec42487c10495037e227800d0366113c05681e10c66540442487c1029a036e29d844f03c214b4221841d086a02749c581a70ade0d241a680f7052a199c2f040a783ea0e641c8839d01be0b5c0bd852d048e18cca80841d18f2211c424884d072e1e3c3e08729064e0a9421a838b013a0934acb938a8047113c01180a700fe0522053c44f001a06cc011844f0162110c0f0950110921f04420884f0a5a0d2c06d84fc804702c4227802303c214b4056800d088606ac0c4839f01e659d43908c790aa202740788029014e05041bd86332a02210442492190f8206d421a843b083a0a94122819a81e702c4227800d0886091c0d981e10a5a540442487c101b7127404fc41d0299008e058844f00b6003422180db048e03d4052800101be0e9c053802303f6027c24b4023aa022104907884f022a096401140df8a5e037c16b80f302f503d629781e103ee) (q (ReplayFast.packedGroup 6 0x316465f8ce50eb206242204081821a0f4419281f1029600a400a816709aa0a2c0408c05119a34c46a18ba70eb21d342e5889d013a32fc07f93f100fa03b4672428b83e2059c08681770a860a2c014814320e50a2e0f88167021a05dc014854305161b2c13d8be30d7e426a145d471021b07c41458cfb03e20a2c2a1810d22050a2e1458543221d0a2e145806304c10a2e2a1862f2206504487990e5081a08947b942618a460fe20bbd47102c1059e0aa814b0292060427740c180fa0b042048166811f0bec17b80ff01fa023c0bb80c1285a11fc24580b700e60b12060c177030e03fc07e808f05f654840609649252e159a0bbc0ff01fa023c22680b7051613bc0bb82608517023c17d804b0182062c277826185ee1b4c03985e3286105de2c2802882331174277400d8232003409281270c4a1bec02c866f005e0a2c1308187096a4ab405b817725c60a96008952e84c319bc145800d024e18bc00684ef0c4a00bc0ca81250df6016413091fe85170464200800c823300a414586fb001a049c092866f02320a943178625005e01640bb9430854b0034093866f02320a9414541838356060c27542a58a8618ba145c1190cca05ec337800d032a049409386fb0c5e0ad4145933511c20a4c530428b80b21894017862f030e50c43128059269e0a2c470829305490ad637d8059001a049c09281950cde18940178119056a18bc03982b9253250c215cc66f023200340938a090c5d0ad6070862e85573d947b1840b1ed10a2e30c952f13ce09f60c78011101d0466312802f02f619bc0068195024a049c37d8059285a4a9495685d52772358c15581ab030e121c23d80290a361864326854d01420bb451a811914d9098623d801104f905de4f381772a5d03860c681af037a01cc50483b3276650c2006c00d057219cc337817b056a00ec036828b1e2a4dac2018f0d2bbe038475989cc801b0ae437d866f001a00ec13085428573358c15ac6730cde0ad2012c02502b50ade45782e2856b00b40e7828b255908060ad8025082a104c1004025a236009487c42af9ee6105488242ab80c647fa152cb71192e1644645428f833606046c0428b834a218c1c242618336098409c40d181a20a1c15c4289a0b2103c82f402784ce009a114c5cf0451095622c825481c3038420883f3081646ca13ed52f0a3509e637d826084eb099c137c9af14a506a60cd84808217042c882403b8352052a000c03b0001017e02f800084db15d40004145828a0002134d2730001098e9f180008103020400041a983520002130c44b0001097e24c800084bb111400042599162000212bc42d0001095695d8000849b0be4000424b8ac20002123c81f000101e603c800082e705cc000405d80ba0002122c2c70001090ea6d800082430484000423d9c160002067c0cf000108ee1fe8000846f1834000423584ba000200ac015000108cea7e800084632294000422987f6000210ac55b0001084e1188000817702ec0004117822e0002104c27d0001081e45580008407095c0004201915200020fdc807000107e648b800083ef255400041f5926a00020f8c971000107b63cc800083cf1ab400041e59b2200020f1d361000107862ce800083b3124c00041d79b5600020e8c5930001072ea478000838f59f400041c5949600020e1c3c50001070639f8000837f519c00041b5907600020d9d483000106c6a648000835f4f4c00041ad907e00020d5c8330001069e9e08000834b4cf400041a1837e00020ced3170001066e2a98000832b15b400041938ad600020c3c4e900010606299800082f71c1400041558aaa00020a6c70b0001052e2c08000829315fc00041478afa000209cc57b000104d62bc8000824f15dc00041258ae6000208ac5710001044629b8000821b106c679410ba2060ca48794103a2060fcc88340f58d7e33a2079c0010a26141428683650a2e02d42ba857c816b000402c801706b215dc36983cf03e501d628d848500e900e600080590df61672001c001000614dc4d481fd03fe02d42a980f325be16a436a80f5007213a40c781348073000400181ff03fa00e405a80f325be03d4945845f269e22c207ac0010daa16a42a9838d0a6e59a40c7891e81e7000405a800303fe07f44d4838d007214dc07981a50002154c945810c81e7000405a94cd000607fc4d4838d09d2040c357958d123e04d4b3440b580024814000800301e600e40fe94c902c200a40ff89a9014a0e3448f80f502160ce405a410b83fe022a07ac001299a03d4081c2010592361c10b81e700020a1c13885770cf103d623182b70d2651bc08840f383fa1b2a001c0290002029406580f301ea000c43683390206042c11680390a3227eca5582930cd2462a085c001045a53241c686fb021619ac338829324921b9c05a410d8a8e133207ac00101ea532401480cb0006029401c810d0002058454e833910da15dc15581f32115043600094c90006029419c886d01ea15dc06584e90d5e27340f99192821708d470a81f3091103d600180a5067221b4079838d046a385426440f3800226a407994c9071a08d429b967b01160a4c14781a500020d4c00d89a90006029409a84e908fe122c19c86cb0d26052a079c00101ea00e4a64838d0a6e069ca028293094a000c052810b1b0e087c079410b800213d4332858081e7) (ReplayFast.packedGroup 6 0x84c0f4805708ae02fc08e86712419010e01780172b7e004c01880ad005213bc457829d019204f419c8c7903d20ac402b80bf05924832017c0172b7e004401880ad005200bc0c98115008622bc30486cb0a4a0ebc16984050d1e04da021c115032600a425684bb053a149409b8421259216a42d086210d920ebc1888298805f005cadf8013006202b4014802f008605ac9a38317080e014e2e0833a8087005cadf800f002600c4056804306264d1a021c3290a2212f422f833b0cd619c4153829301be367a017c031056d004e009818b006202b400b82e5040e22ec1fc80030b3200bc021848300a6066c0ad805b258e06fa02dc3510692005c08881b90316097c28d89e50529014e0188013002e2a740298029083200bc17291ff007a02b445d8003254a108c5294053805210644318017015a22ec001802f00860b949e581110372062c4fb819f28da03cc997808d060a042a021c2e5047606ac04c82e2805f081c00b80b5032650b423d82d8802700c4021862523fe4ab40178011002654bc0c44013802e56fc029800f002602b401482e302ca22bc0ae937706261a5c0cd823d019e051c28281a88087005c9528043285609d2021c0ad002e00c49528029125a08bc115817903fa07fcaf8805b024e3184a1683390cee57d4021405b855e446c0ba8f78808702b400b833905fa07740e84031808600c4093811500b6199c056801706fe01a40ff861724e2035c035c1f3221d01a602d8667002e022c4b480470b6e09ba02dc04300620454056801706fe035c149806b26d625a40d1809103ba3f42021c017015a19ac10e4031815a005c1bf80d7005200c4024835d07f2022c54e85d90c1207fc0348419049e00cc8b591550bba096c2df85d0806302b400b837f01ae00a40188a9d0832010c04581ff00d213d402d85e9263a56dc10f826680b71b2c19880b92129010e014801700622a7420c80ad06fe035c0218047115e099c33384f52a62086436580dd0a3900c6056801706fe035c30e80c900b6022c4b480130b2a00c40fe8e3d14a613d412885d680b7005c147819b01ae03240ff806909ea0a4c30b825d09f2133c32e866d0516141c37183e30d5e016a056c017015a29021b0c1271f0502b600b80ac86bb0d7c147c187051d0d6e277803a865b0cb47634359802e08ca1a7c017002900c60cd8030864f005c37d814a864701e494080770645099e13383268697218c9e88024866347448d0840f23ad0cbe1af844882171b2c21b810b23a10cae0a6867c854f0a1c15380d085f30be44c543298336132c38984cc864f0f4c529408586be3584a2383f5255a00f41938263010a1372193d2ad06be00f40bd83b509b90c666cf894709810c0e025856285e70e9c4e68aa10fe228d2165c2f322050afe165910283cf1b2c2fb86c70d220c6206ac0ff01f606ac0df808901aa0d240f34269857e09a217dc111029a08ca17cc45b0d12091217ac5e50c0e4bd403242f39ee6102488342ed91a218ba175cf9d081246ea05ec9f9017a06aa10ec21d06fe0a4a16fd09305be4232172c04f00a606aa16fc40b212d03d605c80f520fa1b6c84042db80e2039215cc2b920b90aae155846d0826102484740a7946a029c55042d98302062c9c589f90a36013c96341038206472216bc15502910b16162916885970b2c8794279802e09e2168c23904850b2e2068f72858f005c0888148858b458c2068f88807b00f488442c39486029c5114227844e294a0edc1150326146c0c4885d0b360fd201ec03d03b63dec209912683b700f40ed841f2229076e33a81da85030a040078019026e108431092c71b3627e446f892a850304446cd41db807a39240ed83c3002e59740d994250be60bbc0d7929f0032066c9a78115095604dc33584211526170c2d485990656297c14f8c030502008c0f941dbacba06cc0cd849f284a4a7c9a7803d029605246348111226252347bd840d22ae428483082ff0a41056607e8a92807b00f40ac8e4921f606a6161886282b33cb477485cf0bd500f672481db1f3635c401e8fbb0bb235841fc8011001e218c2f181a8807b35c4724803d2262130c2fe94a102b24a54007823a807b1a0c6b88e49254a3e144af8467007a3d74431819b02b1076e87d81db10c600a425c942d0ad1076e87d84150052218c0cd8f251c92076c0acc15925990b0e0cd895f0302116428d85a507f2004400785e28573417c2059058854b0a948ff4279832a0052085cfa7082a475a081d1d908123ea201dc10b04f24f4401d80170206042c13c93d122090a2e98e8a8905150ad64d38cfa85174c742fd831e8077042c9e6803a84f7005c0a6814a84f3042c01d835f002e0692132d1d31f52105c8e4410b8076005c03180ff020209949e5802c82030604a23403b8202005c01d814b04f20992080c0170202042a132c0170272066c2a141898302064c23d8136821f12bc087817282f34d3c201822a81a74d3c069417582f205d40b78415230e417ca87909682b7066c0c08459026d036e952822a804b056c0128413082a43da063c0c701b647cc20991b682ef1454289847d08c9059e197833a826f09b428d8147016b0d4405a40ed83160d3c1b0813704ca5922040c5c723a500560f8810d01021d941d487f305f6059c0bb8029002a150c076827b20e503b64668c8f180a)))) (q (q (ReplayFast.packedGroup 6 0x77400940318022000c0aa81f7000200a400b866b0ce219d40a3850103024afc018954100860964067815702a217c42e686c90d22011c0db805b0b3e0c0404d8223044a4dac2db85ed2bda015a02dc4690601011e0aa814703024afc01481a1060231ac0458047044a4dac2db82a100af26bc43681992075010e0019425283e06ba018c029002e000454e84192cba004400181550cea19c40fb80310086026c1118266808707cc7d44031836a0ec40504011800605540c68017016a04540088137006206ec087840103b6010c08e4031822a000c0c68011016a000400b805100d2199c018846927be47fc02b94310239015e034801700020044028866700624f7c8ff846914120472018c003024e04540aa818d026e00c402d80b5002e37bc77d8057096a058c0fe890f00c20c4c1a6860300be01aa034c115000605540c68011026e0144018805b024e02d433b80691df609c42cf828d096a05dc0f54069824e0044028867728ae04540018155031a04dc00b846927be01a423d811c80d30fdc08e4051822a000c0aa818d026e02d400b80438cd619c401881550c22184c02185b30c4608fc535403188be00c2021c155031a3bec06884b50063116c277402f90da3dba008c115024e00040018155002e00bc0dd81a1080200443338019a4e201aa008c017000600040938115005e00c40aa81bb080219dc152952f00220064045811c8063005c0008003036a0ec406e8355034205540dd8115024e19c493881f306c231ac11292e304463a5c6cb8a52805f14440aa809713ca27aca9785a90b4219dc177802f01ce372c234806f06920ec493886c903e6134c13f8fc0805f279431085a10b3216a404b952f13d60ecc1dc890f0bda086c06e86c91f1e3e440f9827f030e0a7a000c00302aa005c0a683d103860eb41e7834d06a20004010809713d6372ca978023aa3e086c33b400195260eb40a683cf06a20d3415e8203017e55740e183d102aa06340148147024214040c08237030a008c9ef82cf0002095c1128831139a0a248e740019eb63d0c159800080472a4c014967b07ee3d6c7a185af0003176c000402180060eb40e38155031a045425a8209130d004e7a68f4b1a92103c7a481a91e8d000e05680030046029400b94930585000e0018021002600c418040218006004c01880ad004a4d3c2e140038042005c05a8193008601a4001848524be00ba001c069002e000c02181150326049c05a8021015a13bc0998a05026256fc0284069802e000c0218021002600c40569299005e0d04034811d0bc60044b294069802e0232028c0c908ae09a4035402f802e010c0938021002600c405681b3091601ec54e932f023a19ac3389531007a098c365802e8007010c08a8193024e02d401080ad0052005c0c581b9000606cc09681cd090a2a7499780970d9a1b2c19c886d0199000e0218115004202b400b8051009601a496380930b76000a034c0ad0062004c02184ef00e6062c08a819300d204da028c04309de02b400b81150372062c0c980b50042004c0df925d06920e24ad786af01ca020c09b807508be014404886670529024614a866b0bbe0a1a041c017008600840df83892b5e03941a48405015901ce0c58115032602d494a81c50b42178c4e5827c8087049c01080ad0036003c021934f00e613d403d84ef125604c4255809080f706cc1544043824e008401880ad002e010c0418019022a005c03d8511084254bc2d485990122000c6f5834905a502460c5800f003604540c98017025a0a04407407b8316003c00d8019022a064c05a8017026e121403a84ef101e12d422f8ddd00f607bc10682870415010e0098031023e003c00d8115032602d401080ad008602440c58137090a01d4277880f095a117c4fb81ef0492082a048c1270042005c041d48d052e443c029c7f303e5010e00c801705b6064c0938021006202b4a97803d00860ebc1dc4043884216842d4952f0a22491c36484d3153a13bc2458263005f03d40194021802600c40568029002e010c0c981150042020c017829d0a4a04dc02980191b364b24a978091023a08842c5826e81234d3c039829280a7010c0c98083022a00c4014802f0a4a04dc05680172532115c00b80430326020c08a8031005200bc292813725320a740298013015a0474046c66b0ce20a4c10b808c805f020c00b8021008604540c9802f002600c40568401023a19ac33881912be204dc94c8293042e4f54046c49b04dd020e0568511008602d428a80310026020c27781c500d312b422f811d0ce2092403440838a22045405a845b00ae0474338861100d3184c068405b88c2046202bc5150a2250c41544053802e00840178013006202b498a80bf08ae047433586710b1500860218115032602d40178031015a00a400b818b13f202f40d181b904260064010809313ee146c029829d0d9a0ce2029c4af02bd010e05680310026010c02980170322015c07292f1265a02541d78291061e05c202bc043015a00c4009805303220a4c22b85650675014e335865f0fa60cea021c03105c500be018802f05c600bc00b95bf001e004c01880ad005205949bb845700a500be00b95bf001e00440568193022a010c0179347095e0ebc2028083026d00be01780172b7e00c40568029053a04f400b95bf001e004c01880ad0672) (q (ReplayFast.packedGroup 6 0xa14021903d081a4102021c13305de3d6201bc00103be1bec01281f1050a0cac05b81cf06ae17e494e81c305560f44018c1df00520cd45fd814119ad009637d8001004a13bc0a5402faa3a077a012c6fb069e2a4a011c4010595008604f91d280334f4418e401387de1772001c00300022cac0098cfb00322e7c0e582fb03f20f441c1814b079e044c6988bff064a13541c995c88033000c0008019002a2a5a00cc021003234aa010c01319f60df41bc8d3902fa314200cc01319f606b419280030002052c26a801917fe2cac9188141066a336a00cc01319f6000c00083ad2aba070410182bd1a7206046958d1b18a2541465a40139656000c000839b002634e454b83bd17fe006469581f10fe60f2c6988cb5173e598c2978d1a8033004c69c8a97077a2ffc0658c5107362cac0108b9f24fa1d2c90c8ebb19b602ac643829b0032028c68d4021877a2ffc17b8b2b000600045f995211a361a5411981130a4e304c6984019802634e454b83bd17fe0e6c1db8b2b00060b3493e84550aae0c9415a874b1a6232d490c8269040a517436294e280272a5c1b88b2b0dfe000c0008019173e07e45ff832119b606c400a90e118a234ac14d833f0026321a00cc6ff076e2cac0018001152e00640868d2a80072a5c595814d19f60e6c37d817b1a72000c5cf84a9196a000400c8d2b004a31440118bff04ee0082011c181033a061c1518022804b1bec0bd8d3900062e7c7848d1a804734c44488cda80431dcc05d8d30803333ec1cd84a9196a0dc493b89890e961d3415a884f0f520a8c7178c510536321c03f837317fd000e37d817b1a722cac0a68cfb06e2000c5ff832119b62a5c0d88c511a365404212826b10820c94a958c8680270f6465a400380021bec0bd8d39029a33ec54b81b101aa01fc6288d1b013a0ba46434001804a000403e8019023a0064001802307620084009800100fa4a94630942d2bea0fa200cc023002e004c0108349004a0454093867100310096009811500ae000c0aa801708020382011c003036a00bc6d180130006008c0aa81bd0802015c000807d031a0092017c0230026000c0aa81bd080206d40938057000201f40c6867713d600960ed811c8047004c0018155037a10047bf81b5004204540938029002e19ac338805113ca025c2d485990c42039c148890f043605fc011829f006d008e00b8013030e0282010c013024e015c001801707a2070c1d68021079e27ac4f28097069a1864011824a8027000c0098eef002e000c000801300ae01f401880430ce6011419d92a5004a011ca238055044d009602280170006000402b8013005e00c4021867300fa00a454e84190049011600b80030002015c0098031008601f40c681a90401010e0aa81f700fa051c02181f3018d010e0c0818d254a06a40808055255a089a018c017000600040aa81f700fa19d4021814703e6060495f80808027000c0aa81f700ae00bc0c680170026051c09082370302139a009c003000201f40a68012805f000403e8003042200bc01881e3002719d4009804b067100c60178003042200a400b8127068a00c4108811102aa07940d78bf1036a045c20093f707622fcc19c803783e6462a018c02f000608440148017068a049c02b8031028a2004200806a806308440888155019607d412381f301c20ce48c5402f800604440aa801718f2084c0918129101e00bc277898f008a388c0d7814506aa0c0c038804e805f0e2400182130252048c0888155002e078c01b86731bb6264c46f40018006055400b800102220844008802f03c6097c33a8013009200c4025c01302aa0ec4aa081bd28ca0c3c06d833a809308440888117042606e44878338805f012400b80030002004410881110096045c4fc81a3042606e4991804d01ee19ac487802e8097005c0018001002208440258129025613bcaa0802e8097012400b80030002004402b8211022205540c6804b01c23bec0de81452b3a0d541d88769123e01c4027833910da3e2a027c003002e004446f86711bb1012e088806f0dce060c4114049802e000c0008011042204440aa81e5035e2fc40da81170762012c01b804509de04b4017c339005d011602b8111031a005c05780f0806f000c0da83b1002e079408b80110422078c33a801300630ce445d82dd02cd004e11780370459004611a8045123659ec0d74001802200c4000834b0052005c0008a9d083200c4008800302aa004c0c081470ce6009402780490891013e0aa967b011606ec00d8172804b000c0aa801706764a9413385892b0e366c02781fb02c606ea009c02908320cbc7bb400180ae00c40088003031a005c009934f0352016c02f800106920d340d082910049017e02b800302aa063400b81af1df64b2c7f0846927be0934266963305c50006009805b0006063402b81a9006200440aa81f7002e12fc0ab92950b4200044f281b704da19dc78680d3004b11a401240018026000c0ab9295097e063402b81a92a8200c4008815503ee000400b805f03020a3c12a81d908f22194b02822e80bf000c0da8353252a063402b81a9269e00c4008815503ee000400b95df004a152c34082a10671016e001815528ae58f49dd405786a203ca009c003006200440c6801708920d740098047800655040aa818d0302056c0f694bd0a2e0c62009c3b5288e) (ReplayFast.packedGroup 6 0x3a9c00b4013800a05540748019051a003c00980208033001400c800f033605542af831f004300140cd827f00660066002819b001e1b2c0aa855f01d200841d7813f00320a42010c00503361b2c0aa81fd01d10066002815501d2066c36583af051a079a00bc00503fa0ebc0cd81552a4e0c6c2af8314802700140cd81552a62243c2af813e801f001400b84d50026003c192819b153a006400dc00502aa290200cc005143e050c0184017800a0554009832503362a74000814b0df605ec0148a83002e2902009c19b001e13bc000801312820e12009c19b09de0064180802d05ca585a007c001001e004c0cd8019844a0062009c00f033606540c993d1044a18bc6b1867e801f001427f800f032a064c00980250006140c8814013800a004c011800f032a00d40c9801b03e60b2c15f821b090e0b4200dc193032a066c03c965d047200ec121848702a5004e0028023001e065401a80530671003e000800f00260014016807903362a740aa8a0900361064019900f07de0d1c21b401b805a066c1ff8a0902961bec0aa8003019200ba007c0130046066c287850d0a1613fc28486cb0c120c441868309000200b402285fd05aa006c007939300520914199812f0a1a00844e996a28043000c2c3802108723ffc807816f1e9d0086888907502de3dd2009c001000a008c0cd8a9d002636ec107819b002636ec18085bd05f1004e0cd8013000652840a5866913b9004e002802303362a740aa803d0672086c30883c907fe00ec01085b5002500f6002819b153a008c002819b02aa184409e83ff0025008e0cd8155115e058418583070626008c01e803f27960c02020c15507dd00fe0c993cb057d00f60cd85f3064500ee00281f2804700ec0c98022807700ec0aa819b115e53540cd81550a1209149978077000200b201dc19b02aa13fc284849500860cea01bc2e504510036006803c806300145418a352d2e2a6a017cacb11022bba013c0051481005eafd89ba802b07540e44005805e001437d8059007604940438089004e005400b8543079a12ac789851b006e0d0c04b8030806f005c01d802f000a009c1e685a10a861bec02c8125002a063a017c02f002e054c0138017283e03f2018c09301f5009e01780170c5e00fc337802f002e00c41118027006200fc3348017006d00fe0028030806f03bc4ee8002806300bc00b82be805f00ec01b8015002e00bc023835f1ac61bec092847b0cf2016404382530062146a017d2a5006e005401d8017005e1bec092800d00b2018c22680ff01fa19e41fc847b13d603b428d402fa54a00dc00b82850b8a098433e818101f21574146804101c5005601d819b04f20d6a002c02f008e00fc0028225002e00540618002808f011c1a7801705da19fa023c087002e4eec33e402f85ee0d64017403f802e052c01a910f097200ba01ac0010052011c01a803f2102443c083806d044a4dac8788169209d011e01a910f00da4eec00b92c50cf900fe01a803f002e00bc0f8835e807f00d4460910e806b00040249081006a1814081803f00963ebc2058f9d0c0a040c02384ef093e12dc7e0934f252a3e1c9ab85451f7d012e8408413081246ac63491ef009602a48f6404b8812011c277849f269e15148ac404783e20ffa01fc0350c0a040c02490810c0217f40258413081246ac8ac91ef007e011c8f6404b8c0a040c2fe86011f5e3e1c7e0840b1f3a00fc7df80478b720bd201fc59708d500d601a8fb9007e17cc7d4403f806a3ea417780351f7200fc3318fbd1f5e01347a8403f806a3ee47d78fa9008e3e7401e84290cf6515c0ac4035809200fc8f5803526b60b040144035805201240588c6923de59740f8934f22b24a7c8d58035210205b41608065091224ac3b8822105764a8c2e490b4807f0124840804b007e02c42f984b1081a3bdc001841b269e4a7cb2e8c6905de454c00d849f03e212ac8df901f05fe10e48de8663007a459c29080eb20b6451ca46892b0eda044419e95590b6500fe01f8028809b10e4001403fa10201249ad803e8097103402482eb005250b406040498002099406c80470092012c8f584171f71012e20a83f31f5d012613280d9008e04147db4047a57e07c40594045a6da4a0a00fc4b901c1005637d8017002a007c1ad4041802e0b5a00fc19b07ca001419286fb07a201040cd82c707be0c9c26a801f171633f4682838f0a56046c433874f0fba11cc23b84fb0d2a0b8436d82ad032e351c0e9401f864a1bec1e883df0082005c196801f0465010619286fb07a2005c0228041077a011c0028003071e106c87a4041864a1bec1e8886d007600a4022819b058e005c02486d305ee09a42d086110cfa023c0c785f926863cbc02082b880931bec0cd82c7064a0f440238b8b199633f45f584e51a09011e37f861a808b005c142404380ee4cba020c16905bd00de309800100c60fe2018c031275203ea018c001001a4f344f58678805f0d3c1ad4025a94231a40cd8134800b077c00086fb004a066c17d81f1005e00c4033809b000a0a1401481ad044a0cdc0f08215046e0cac0209457057100c6017800103be1bec01281f1050a0bec01483b703862a4c13d81ad044a0cdc10c813300820ae425c8031206640ac7fd9403205900be000815903be00a4000802505f61bec0f8802f066e010409980370c22))) (q (ReplayFast.packedGroup 4 0x44002839b143e2a6c51a82730d6a006a008c005001a003c104954103e62a7400b8001034e08c426a8029153623f4536400d800600141cd800f2a822a742a4820903e60ec40da80c5037a053c09d8f7f031a005c000818103ae052426a8039143e0064a7986b5003628d4123801109ba003200dc0050a62379c53683330546216c95a8a530506298200cc003000a06044298855109e1d3490e87470e46129c22984f70a363ab404b86950056006451a9233048200240898a6d0b4e294a00cc2e5112d005e002800f1541004e00180050002004c0a681490222003c0534013800a0bc40508003000a2a0c0078aa106e20e5450f82f101ba00040d28a9b002628d4088814902721bec01c8965064229b452083890426004400f81bf0252263c5308017010a02da00bc003000a000408880390272007c0088149006e19a433781090a3e0b14711829b0f62294a009c005034a2a6c54181f31311003e001800105ee05ec0a44003800a066c54e8003041200140cd84371261000e0028a1f000a000c00d8013074e003c0cd8a9d02aa050c3b9875f10b2005c0b086cb01ba10dc8444003800a010400280030026006c1d3800f03362a7449d875f10b200a40a18a830032005c5308881003a07cc0658a52803300140cd815502c20daa00bc53f2a62) (q (ReplayFast.packedGroup 3 0x4c53b800504122a0c0028a1f000a003c00b8209001a07cc1b880010022009c0018345153628d41ec886707762982001c0050aa20dc4abe83eb00160bcc3d486b502760ccc156800710ee28d2000c003000a00341048011002e00040c081d7030e052454e86fb002a287c002839b146a2904254877314da4864151800914a500560028a82802300141048a830006001400b800d000204440a486fb06e2287c5208011153614a419f8a6d06660f641c482ad14c206fc480809d1d5a1a546a382e7002a294a008c00518f20174536400d800a08245418003000a003c104954103e60ec40da80c5037a04ec54e8017001a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h35 h60 h63 h76 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7059 u35 35),(R u1 Z3 1)⟩,⟨(R u84 Z969 84),(R (R Z4699 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5293,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4040 u8 8) u60 60) u124 124),(R (R Z7306 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨Z1167,(R Z4852 u8 8),Z1167,Z1167⟩,⟨Z2170,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2170,Z2170⟩,⟨Z2893,Z6396,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R Z4218 u102 102),(R (R Z7452 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z4993 u76 76) u102 102),Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3274 63),(R Z6578 u35 35),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4458 u60 60) u124 124),Z7696,(R Z590 u16 16)⟩,⟨(R u93 Z1528 93),Z5133,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2486 u80 80),Z6038,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3546,(R (R Z6791 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R Z7138 u35 35),(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),(R (R Z4749 u8 8) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5434 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z265,(R (R Z4084 u76 76) u100 100),Z7372,Z265⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4901 u8 8) u60 60) u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2199,Z5603,Z2199,Z2199⟩,⟨Z2979,Z6438,Z2979,Z2979⟩⟩,⟨⟨Z478,Z4316,(R (R Z7471 u16 16) u80 80),Z478⟩,⟨Z1411,(R (R Z5023 u76 76) u102 102),Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z5800 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3331,Z6620,Z3331,Z3331⟩⟩,⟨⟨(R Z718 u80 80),(R Z4524 u103 103),(R Z7739 u35 35),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5173,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),Z6078,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R Z6849 u35 35),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7194 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1091,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1091,Z1091⟩,⟨Z2001,(R Z5467 u100 100),Z2001,Z2001⟩,⟨(R u120 Z2764 120),(R (R Z6321 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4130,(R (R Z7412 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1311,(R Z4925 u76 76),Z1311,Z1311⟩,⟨Z2231,Z5641,Z2231,Z2231⟩,⟨(R Z3023 u60 60),(R Z6488 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z518,(R (R Z4358 u60 60) u124 124),(R (R Z7503 u35 35) u88 88),Z518⟩,⟨(R u29 Z1474 29),Z5059,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z6696,Z3427,Z3427⟩⟩,⟨⟨Z776,(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z7769 u35 35),Z776⟩,⟨(R Z1630 u16 16),Z5222,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6122 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z6883,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3979 u8 8),Z7267,(R u1 Z99 1)⟩,⟨Z1140,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z5511 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6358,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z343,Z4162,(R (R (R Z7433 u16 16) u80 80) u88 88),Z343⟩,⟨Z1349,(R Z4966 u76 76),Z1349,Z1349⟩,⟨Z2253,(R (R Z5690 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z3183 u61 61),Z6541,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4409 u60 60) u124 124),(R Z7636 u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z5100,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),Z5990,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z6768,Z3467,Z3467⟩⟩,⟨⟨Z908,(R Z4623 u103 103),Z7798,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5253,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z6174 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3715,Z6952,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R (R Z7071 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z979,(R (R Z4724 u60 60) u124 124),Z979,Z979⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6246 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4055 u76 76),Z7351,(R u84 Z179 84)⟩,⟨Z1186,(R (R Z4861 u8 8) u100 100),Z1186,Z1186⟩,⟨Z2177,(R Z5564 u103 103),Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6410,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4226,(R (R (R Z7456 u16 16) u35 35) u80 80),(R u65 Z440 65)⟩,⟨Z1390,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2318 109),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3306,(R Z6586 u35 35),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R Z7703 u35 35),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5143,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z6048,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3561,(R (R Z6820 u35 35) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R (R Z7173 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4755 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨Z2743,(R (R Z6300 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4091 u76 76) u103 103),Z7397,(R Z273 u8 8)⟩,⟨(R u29 Z1261 29),(R Z4909 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2212,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2212,Z2212⟩,⟨Z2991,(R Z6456 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z502,Z4326,(R (R Z7475 u16 16) u80 80),Z502⟩,⟨Z1416,(R (R Z5030 u76 76) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2335 45),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,Z6640,Z3339,Z3339⟩⟩,⟨⟨Z722,(R (R Z4542 u60 60) u124 124),Z7745,Z722⟩,⟨(R u93 Z1580 93),Z5181,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z6086,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z6855 u35 35),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R (R Z7198 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1099,(R Z4801 u8 8),Z1099,Z1099⟩,⟨Z2035,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2035,Z2035⟩,⟨(R u120 Z2775 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z315,Z4137,(R (R Z7421 u16 16) u80 80),Z315⟩,⟨Z1321,(R Z4931 u76 76),Z1321,Z1321⟩,⟨Z2236,Z5658,Z2236,Z2236⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6500 u35 35),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4364,(R Z7533 u35 35),Z531⟩,⟨(R u93 Z1484 93),(R Z5064 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5956,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3439,(R Z6722 u35 35),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4595 u102 102),(R Z7775 u35 35),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5232 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6136 u35 35),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,(R (R Z6932 u16 16) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u8 8),Z7282,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z4830 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2146,(R Z5524 u103 103),Z2146,Z2146⟩,⟨(R u120 Z2871 120),(R Z6368 u35 35),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4179 u60 60) u124 124),(R (R Z7437 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1356,(R (R Z4971 u76 76) u103 103),Z1356,Z1356⟩,⟨Z2269,(R (R Z5705 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3205,Z6552,Z3205,Z3205⟩⟩,⟨⟨Z568,Z4428,(R (R Z7652 u35 35) u88 88),Z568⟩,⟨Z1500,(R Z5106 u102 102),Z1500,Z1500⟩,⟨(R Z2461 u16 16),Z6000,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3493,Z6773,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z923 84),(R Z4643 u103 103),Z7805,(R u84 Z923 84)⟩,⟨Z1730,Z5263,Z1730,Z1730⟩,⟨(R u49 Z2586 49),(R Z6188 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3722,Z6994,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7077 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z988,(R (R Z4738 u8 8) u76 76),Z988,Z988⟩,⟨Z1833,(R Z5421 u100 100),Z1833,Z1833⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6260 u35 35),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4065 u76 76),Z7356,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z4869 u8 8) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,Z5575,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6420,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R (R Z4242 u60 60) u124 124),(R (R Z7461 u16 16) u80 80),Z455⟩,⟨Z1395,(R Z5006 u76 76),Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z6596 u35 35),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4501 u60 60) u124 124),Z7717,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2502 49),Z6062,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3569,Z6838,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,Z7181,(R u1 Z37 1)⟩,⟨Z1042,(R (R Z4760 u8 8) u103 103),Z1042,Z1042⟩,⟨Z1945,Z5447,Z1945,Z1945⟩,⟨Z2753,(R (R Z6308 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z284,(R Z4104 u76 76),(R (R Z7401 u16 16) u80 80),Z284⟩,⟨(R u93 Z1287 93),(R (R Z4913 u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,(R Z5623 u102 102),Z2220,Z2220⟩,⟨(R Z2996 u124 124),(R Z6468 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4332 u100 100),(R (R Z7481 u16 16) u80 80),(R Z507 u76 76)⟩,⟨Z1440,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3355,Z6660,Z3355,Z3355⟩⟩,⟨⟨(R Z747 u16 16),Z4547,Z7750,(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5209,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6094,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,Z6863,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7220,(R u65 Z69 65)⟩,⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u63 Z2801 63),(R (R Z6340 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z321 u8 8),Z4143,(R (R (R (R Z7425 u16 16) u35 35) u80 80) u88 88),(R Z321 u8 8)⟩,⟨Z1328,(R Z4953 u76 76),Z1328,Z1328⟩,⟨Z2240,(R (R (R Z5669 u60 60) u100 100) u124 124),Z2240,Z2240⟩,⟨(R Z3051 u127 127),Z6518,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z551,Z4373,Z7590,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5970 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3455,Z6747,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4609 u60 60) u102 102) u124 124),(R Z7780 u35 35),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5238 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3697,(R (R (R Z6937 u16 16) u35 35) u80 80),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4010 u8 8) u100 100),(R (R Z7297 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4839 u8 8) u100 100),Z1149,Z1149⟩,⟨Z2157,Z5530,Z2157,Z2157⟩,⟨(R u120 Z2878 120),Z6380,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z383,Z4194,(R (R Z7443 u16 16) u80 80),Z383⟩,⟨Z1360,(R Z4977 u76 76),Z1360,Z1360⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5720 u102 102),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3209,Z6560,Z3209,Z3209⟩⟩,⟨⟨Z575,(R Z4434 u102 102),(R Z7668 u88 88),Z575⟩,⟨(R u29 Z1504 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2472,Z6012,Z2472,Z2472⟩,⟨Z3500,(R (R Z6783 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z934,(R (R Z4663 u60 60) u124 124),Z7820,Z934⟩,⟨Z1736,(R Z5270 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R Z6198 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3737,(R Z7004 u35 35),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R (R Z7081 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z4742 u8 8) u76 76) u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,Z5426,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6278,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4077 u76 76),(R Z7367 u35 35),(R u65 Z239 65)⟩,⟨Z1200,(R (R Z4881 u8 8) u103 103),Z1200,Z1200⟩,⟨Z2186,(R Z5590 u103 103),Z2186,Z2186⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨Z471,Z4247,(R (R Z7467 u16 16) u80 80),Z471⟩,⟨Z1407,(R (R Z5014 u76 76) u100 100),Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R (R Z5791 u102 102) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z6608,Z3323,Z3323⟩⟩,⟨⟨(R Z694 u16 16),(R Z4514 u100 100),(R Z7734 u35 35),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5163 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,Z6842,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4771 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z5459,Z1987,Z1987⟩,⟨(R Z2757 u56 56),(R (R (R Z6314 u16 16) u35 35) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z294,(R (R (R Z4112 u60 60) u76 76) u124 124),(R (R Z7408 u16 16) u80 80),Z294⟩,⟨Z1304,(R Z4919 u76 76),Z1304,Z1304⟩,⟨Z2224,Z5633,Z2224,Z2224⟩,⟨(R u63 Z3012 63),(R Z6478 u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4338 u103 103),(R (R Z7487 u16 16) u80 80),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5045 u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2361 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩,⟨⟨(R Z771 u80 80),(R Z4567 u100 100),Z7756,(R Z771 u80 80)⟩,⟨Z1624,(R Z5214 u103 103),Z1624,Z1624⟩,⟨(R u49 Z2524 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,Z6873,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7248 u35 35),Z88⟩,⟨Z1120,(R (R Z4816 u8 8) u100 100),Z1120,Z1120⟩,⟨(R u109 Z2110 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z2807 63),Z6350,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z331,(R Z4154 u102 102),(R (R (R Z7429 u16 16) u80 80) u88 88),Z331⟩,⟨Z1345,(R Z4960 u76 76),Z1345,Z1345⟩,⟨Z2246,(R Z5682 u103 103),Z2246,Z2246⟩,⟨Z3158,(R Z6534 u35 35),Z3158,Z3158⟩⟩,⟨⟨Z557,(R Z4386 u102 102),Z7611,Z557⟩,⟨(R u93 Z1492 93),(R Z5094 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5978,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3462,(R Z6755 u35 35),Z3462,Z3462⟩⟩,⟨⟨(R Z904 u20 20),(R Z4614 u102 102),(R Z7786 u35 35),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5244 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6158,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,(R (R Z6944 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4023 u8 8),(R (R Z7302 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1158,(R Z4847 u8 8),Z1158,Z1158⟩,⟨Z2162,(R (R Z5542 u100 100) u102 102),Z2162,Z2162⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6388,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4207,(R (R Z7447 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1370,(R Z4985 u76 76),Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R Z5727 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6570 u35 35),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z585,(R Z4439 u103 103),(R Z7677 u88 88),Z585⟩,⟨(R u29 Z1508 29),(R Z5119 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2482,Z6022,Z2482,Z2482⟩,⟨Z3531,(R (R Z6787 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4682 u60 60) u124 124),Z7831,(R Z959 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5280 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2613 113),Z6210,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3758,Z7020,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7066,(R u1 Z7 1)⟩,⟨(R u84 Z970 84),(R (R Z4700 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5295 u60 60) u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2626,(R (R Z6236 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4042 u8 8),(R Z7341 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1169,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1169,Z1169⟩,⟨Z2171,(R Z5557 u102 102),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z6402 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4219 u102 102),(R (R (R Z7453 u16 16) u35 35) u80 80),(R u1 Z415 1)⟩,⟨Z1383,(R (R Z4994 u76 76) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3280,(R Z6580 u35 35),Z3280,Z3280⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4459 u60 60) u124 124),(R Z7697 u35 35),(R Z591 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2487 u80 80),(R (R Z6042 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3547,(R (R Z6792 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7143 u35 35),(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),(R Z4751 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1928,Z5436,Z1928,Z1928⟩,⟨Z2731,(R (R Z6294 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z267,(R (R Z4086 u76 76) u102 102),Z7376,Z267⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4904 u76 76),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2205,(R (R Z5605 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2982,Z6442,Z2982,Z2982⟩⟩,⟨⟨Z491,Z4318,(R (R Z7472 u16 16) u80 80),Z491⟩,⟨Z1412,(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2332 45),(R Z5802 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z6624,Z3333,Z3333⟩⟩,⟨⟨(R Z719 u80 80),Z4526,(R Z7740 u35 35),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R Z6850 u35 35),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R Z7195 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1095,(R Z4782 u8 8),Z1095,Z1095⟩,⟨Z2030,(R (R (R Z5470 u60 60) u100 100) u124 124),Z2030,Z2030⟩,⟨Z2769,(R (R Z6322 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u102 102),Z4133,(R (R Z7416 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1315,(R Z4926 u76 76),Z1315,Z1315⟩,⟨Z2232,(R (R Z5644 u60 60) u124 124),Z2232,Z2232⟩,⟨Z3041,(R Z6489 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z519,(R (R Z4359 u60 60) u124 124),(R Z7505 u88 88),Z519⟩,⟨(R u29 Z1475 29),Z5060,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3430,Z6714,Z3430,Z3430⟩⟩,⟨⟨Z830,(R Z4584 u100 100),(R Z7770 u35 35),Z830⟩,⟨(R Z1631 u16 16),(R Z5226 u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2529 49),Z6126,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,(R (R Z6902 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3983 u8 8),Z7271,(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z4824 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),Z5516,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2867 120),Z6360,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z347,Z4167,(R (R Z7434 u16 16) u80 80),Z347⟩,⟨Z1353,(R Z4967 u76 76),Z1353,Z1353⟩,⟨Z2255,Z5693,Z2255,Z2255⟩,⟨Z3195,Z6542,Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4410 u60 60) u124 124),(R (R Z7643 u35 35) u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5102,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2458 u16 16),(R Z5994 u35 35),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3488,Z6769,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z920 84),(R Z4627 u103 103),Z7800,(R u84 Z920 84)⟩,⟨Z1712,(R (R Z5255 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R (R Z6973 u35 35) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3771,(R (R Z7072 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z980,(R (R Z4733 u8 8) u76 76),Z980,Z980⟩,⟨Z1830,(R (R Z5310 u60 60) u124 124),Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),Z6252,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4062 u76 76),Z7352,(R (R Z189 u76 76) u100 100)⟩,⟨Z1190,(R (R (R (R Z4865 u8 8) u60 60) u100 100) u124 124),Z1190,Z1190⟩,⟨Z2178,(R (R Z5569 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u113 Z2927 113),(R Z6414 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4227,(R (R (R Z7457 u16 16) u35 35) u80 80),(R u65 Z441 65)⟩,⟨Z1392,(R Z5000 u76 76),Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3310 120),(R Z6588 u35 35),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4476 u100 100),(R Z7704 u35 35),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6050,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3563,(R Z6830 u35 35),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,Z7175,(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4756 u8 8),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1937,Z5443,Z1937,Z1937⟩,⟨Z2744,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2744,Z2744⟩⟩,⟨⟨Z275,(R Z4094 u76 76),(R (R Z7398 u16 16) u80 80),Z275⟩,⟨Z1278,(R Z4910 u76 76),Z1278,Z1278⟩,⟨Z2217,(R Z5618 u102 102),Z2217,Z2217⟩,⟨(R Z2993 u124 124),(R (R Z6458 u35 35) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z503,Z4327,(R (R Z7477 u16 16) u80 80),Z503⟩,⟨Z1419,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6648,Z3351,Z3351⟩⟩,⟨⟨Z724,(R (R Z4543 u60 60) u124 124),Z7747,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6088,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z6856,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R (R Z7199 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z4803 u8 8) u100 100),Z1105,Z1105⟩,⟨Z2041,(R Z5479 u102 102),Z2041,Z2041⟩,⟨Z2778,(R (R Z6332 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z317,Z4138,(R (R Z7422 u16 16) u80 80),Z317⟩,⟨Z1322,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1322,Z1322⟩,⟨Z2237,(R (R Z5660 u60 60) u124 124),Z2237,Z2237⟩,⟨(R (R Z3048 u124 124) u127 127),Z6502,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z536,Z4369,(R Z7534 u35 35),Z536⟩,⟨(R u93 Z1485 93),(R Z5065 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4596 u102 102),(R Z7776 u35 35),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5233,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6138,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3684,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3997 u8 8),(R (R Z7293 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1146,(R Z4831 u8 8),Z1146,Z1146⟩,⟨Z2150,Z5525,Z2150,Z2150⟩,⟨(R u120 Z2872 120),Z6374,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4180 u60 60) u124 124),(R (R Z7438 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1357,(R Z4972 u76 76),Z1357,Z1357⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5712 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3206,Z6554,Z3206,Z3206⟩⟩,⟨⟨Z569,(R Z4430 u100 100),(R (R Z7653 u35 35) u88 88),Z569⟩,⟨(R u29 Z1501 29),(R Z5107 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2466,Z6002,Z2466,Z2466⟩,⟨Z3495,(R (R Z6779 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z925 84),(R Z4644 u103 103),Z7807,(R u84 Z925 84)⟩,⟨Z1733,(R (R Z5265 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2588 49),Z6190,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3724,Z6995,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R (R Z7078 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z4739 u8 8) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,(R Z5422 u102 102),Z1834,Z1834⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6262,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4067 u76 76),(R Z7362 u35 35),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2183,(R (R Z5578 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2942,Z6422,Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4243 u60 60) u124 124),(R (R Z7462 u16 16) u80 80),Z459⟩,⟨Z1396,(R Z5007 u76 76),Z1396,Z1396⟩,⟨(R u109 Z2323 109),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z6598 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z671,(R (R Z4502 u60 60) u124 124),Z7731,Z671⟩,⟨Z1553,(R (R Z5157 u102 102) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2503 49),Z6064,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3572,(R Z6839 u35 35),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7182,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z4761 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨Z2754,(R (R Z6309 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z285,(R (R (R Z4109 u60 60) u76 76) u124 124),(R (R (R Z7402 u16 16) u35 35) u80 80),Z285⟩,⟨(R u93 Z1292 93),(R Z4915 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2221,(R Z5627 u103 103),Z2221,Z2221⟩,⟨(R Z2998 u124 124),(R Z6470 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4334 u102 102),(R (R Z7482 u16 16) u80 80),(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),(R Z5040 u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2356 109),(R Z5826 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,Z6668,Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4554 u100 100) u102 102),Z7751,(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6098,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,Z6864,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R (R Z7229 u35 35) u88 88),(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1114,Z1114⟩,⟨Z2083,(R Z5486 u103 103),Z2083,Z2083⟩,⟨(R u63 Z2802 63),(R (R Z6344 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4147,(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z323 u8 8)⟩,⟨Z1330,(R Z4955 u76 76),Z1330,Z1330⟩,⟨Z2241,(R Z5673 u102 102),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6520,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z554,Z4378,Z7596,Z554⟩,⟨(R u93 Z1489 93),Z5071,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,Z6748,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z7781 u35 35),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5239 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3703,(R (R Z6938 u16 16) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4011 u8 8) u100 100),(R (R (R Z7298 u16 16) u35 35) u80 80),(R u65 Z127 65)⟩,⟨Z1152,(R (R Z4840 u8 8) u102 102),Z1152,Z1152⟩,⟨Z2158,Z5536,Z2158,Z2158⟩,⟨(R u120 Z2880 120),Z6382,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z386,Z4195,(R (R (R Z7444 u16 16) u35 35) u80 80),Z386⟩,⟨Z1364,(R Z4979 u76 76),Z1364,Z1364⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3216 63),Z6562,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z579,(R Z4435 u102 102),(R Z7670 u88 88),Z579⟩,⟨(R u29 Z1505 29),Z5113,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z6014,Z2473,Z2473⟩,⟨Z3505,(R (R (R Z6784 u16 16) u35 35) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z936,Z4666,Z7822,Z936⟩,⟨Z1737,(R Z5271 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2604 113),(R Z6200 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3739,Z7009,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,Z7106,(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R (R Z4743 u8 8) u76 76) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1838,(R (R Z5428 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z6280,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4078 u76 76),(R Z7368 u35 35),Z244⟩,⟨Z1203,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1203,Z1203⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨(R Z2968 u60 60),Z6430,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z472,Z4248,(R (R Z7468 u16 16) u80 80),Z472⟩,⟨Z1408,(R (R (R (R Z5018 u60 60) u76 76) u100 100) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2328 109),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6612,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u16 16),(R Z4518 u102 102),(R Z7735 u35 35),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5166 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,Z6843,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7191 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z4772 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1993,(R (R Z5461 u60 60) u124 124),Z1993,Z1993⟩,⟨(R Z2758 u56 56),(R (R (R Z6316 u16 16) u35 35) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4114 u76 76),(R (R Z7409 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1307,(R Z4922 u76 76),Z1307,Z1307⟩,⟨Z2225,(R (R Z5635 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u63 Z3016 63),(R Z6482 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z512,(R Z4340 u103 103),(R (R Z7488 u16 16) u80 80),Z512⟩,⟨(R u29 Z1468 29),(R (R (R Z5048 u60 60) u76 76) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩,⟨⟨(R Z772 u80 80),(R Z4568 u100 100),Z7758,(R Z772 u80 80)⟩,⟨(R Z1627 u16 16),Z5217,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,Z6875,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7256,(R u1 Z89 1)⟩,⟨Z1131,(R (R Z4817 u8 8) u102 102),Z1131,Z1131⟩,⟨(R u109 Z2115 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u56 56),Z6352,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z332,(R Z4155 u102 102),(R (R (R Z7430 u16 16) u80 80) u88 88),Z332⟩,⟨Z1346,(R Z4961 u76 76),Z1346,Z1346⟩,⟨Z2247,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2247,Z2247⟩,⟨Z3169,(R Z6536 u35 35),Z3169,Z3169⟩⟩,⟨⟨Z558,(R Z4388 u102 102),Z7615,Z558⟩,⟨(R u93 Z1493 93),Z5096,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩,⟨Z3463,Z6757,Z3463,Z3463⟩⟩,⟨⟨(R Z905 u20 20),(R Z4615 u102 102),(R Z7794 u35 35),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5245,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6162,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R (R Z6945 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,(R Z4030 u8 8),(R (R Z7303 u16 16) u80 80),Z139⟩,⟨Z1160,(R (R Z4849 u8 8) u100 100),Z1160,Z1160⟩,⟨Z2164,(R (R Z5543 u100 100) u103 103),Z2164,Z2164⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6390,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4210,(R (R Z7448 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1376,(R Z4986 u76 76),Z1376,Z1376⟩,⟨(R u45 Z2306 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3264,(R Z6572 u35 35),Z3264,Z3264⟩⟩,⟨⟨(R Z586 u16 16),Z4442,(R Z7684 u88 88),(R Z586 u16 16)⟩,⟨(R u29 Z1509 29),Z5122,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2483 u80 80),Z6030,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3536,(R (R Z6788 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4683 u60 60) u124 124),Z7832,(R Z960 u20 20)⟩,⟨(R Z1762 u100 100),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),Z6218,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3759,Z7037,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R (R Z7069 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u84 Z971 84),(R (R Z4722 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1815 u100 100),(R (R Z5300 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2628,Z6238,Z2628,Z2628⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4043 u8 8),(R Z7344 u35 35),(R (R Z167 u8 8) u20 20)⟩,⟨Z1170,(R (R (R Z4859 u8 8) u100 100) u102 102),Z1170,Z1170⟩,⟨Z2175,(R Z5561 u103 103),Z2175,Z2175⟩,⟨(R u49 Z2901 49),(R Z6404 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4220 u102 102),(R (R (R Z7454 u16 16) u35 35) u80 80),(R u1 Z421 1)⟩,⟨Z1388,(R Z4996 u76 76),Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3304 120),(R Z6582 u35 35),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z618,(R (R Z4460 u60 60) u124 124),(R Z7698 u35 35),Z618⟩,⟨(R u93 Z1530 93),(R Z5139 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3550,Z6801,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7156,(R u65 Z30 65)⟩,⟨(R u84 Z1035 84),(R Z4753 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨Z2734,(R (R Z6296 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4087 u76 76) u102 102),Z7381,(R Z268 u8 8)⟩,⟨(R u29 Z1255 29),(R Z4907 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u35 35),(R (R Z5608 u100 100) u102 102),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2989,(R Z6452 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z492,Z4319,(R (R Z7473 u16 16) u80 80),Z492⟩,⟨Z1413,(R (R Z5027 u76 76) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,Z6636,Z3335,Z3335⟩⟩,⟨⟨(R Z720 u80 80),Z4527,Z7741,(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5178,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),Z6082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z6851 u35 35),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7196 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1096,(R Z4799 u8 8),Z1096,Z1096⟩,⟨Z2031,(R (R Z5473 u102 102) u103 103),Z2031,Z2031⟩,⟨(R u120 Z2771 120),(R (R Z6326 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z300,Z4134,(R (R Z7418 u16 16) u80 80),Z300⟩,⟨Z1316,(R (R Z4928 u76 76) u102 102),Z1316,Z1316⟩,⟨Z2233,(R (R Z5650 u60 60) u124 124),Z2233,Z2233⟩,⟨Z3045,Z6494,Z3045,Z3045⟩⟩,⟨⟨Z522,(R (R Z4360 u60 60) u124 124),(R Z7522 u35 35),Z522⟩,⟨(R u29 Z1477 29),Z5062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5866 u60 60) u124 124),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3433,(R (R Z6716 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4591 u102 102) u103 103),(R Z7771 u35 35),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1632 u16 16),Z5228,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3679,Z6907,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3990 u8 8),Z7274,(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R (R Z4828 u8 8) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,(R (R Z5518 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u120 Z2868 120),Z6362,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4170,(R (R (R Z7435 u16 16) u35 35) u80 80),(R Z348 u103 103)⟩,⟨Z1354,(R Z4968 u76 76),Z1354,Z1354⟩,⟨Z2257,(R (R Z5695 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3196,Z6544,Z3196,Z3196⟩⟩,⟨⟨(R Z563 u76 76),Z4422,(R Z7645 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),Z5103,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2459 u16 16),(R Z5996 u35 35),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3489,Z6771,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7801,(R u84 Z921 84)⟩,⟨Z1723,Z5256,Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6180,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3718,(R Z6975 u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R (R Z7073 u16 16) u35 35) u80 80),(R u1 Z18 1)⟩,⟨Z981,(R (R Z4734 u8 8) u76 76),Z981,Z981⟩,⟨Z1831,Z5418,Z1831,Z1831⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6254,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4063 u76 76),(R Z7353 u35 35),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4866 u8 8) u100 100),Z1193,Z1193⟩,⟨Z2179,Z5572,Z2179,Z2179⟩,⟨(R u113 Z2928 113),(R Z6416 u35 35),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4231,(R (R (R Z7459 u16 16) u35 35) u80 80),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5003 u76 76) u102 102),Z1393,Z1393⟩,⟨(R u109 Z2320 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6590 u35 35),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4486,Z7711,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5148 u100 100) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R Z6054 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,Z6832,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7176 u88 88),Z35⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4758 u8 8) u100 100),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1940,(R Z5444 u100 100),Z1940,Z1940⟩,⟨Z2751,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z276,(R Z4095 u76 76),(R (R (R Z7399 u16 16) u80 80) u88 88),Z276⟩,⟨(R u93 Z1281 93),(R (R Z4911 u76 76) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,(R Z5620 u102 102),Z2218,Z2218⟩,⟨(R Z2994 u124 124),(R Z6462 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z504,Z4328,(R (R Z7478 u16 16) u80 80),Z504⟩,⟨Z1425,(R (R Z5034 u76 76) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2337 45),(R Z5821 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4544 u60 60) u124 124),Z7748,(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z6090,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,Z6857,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R (R Z7200 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z4804 u8 8) u102 102),Z1107,Z1107⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5482 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2785 u102 102),(R (R Z6334 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z318,Z4139,(R (R (R Z7423 u16 16) u80 80) u88 88),Z318⟩,⟨Z1323,(R Z4935 u76 76),Z1323,Z1323⟩,⟨Z2238,Z5661,Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z6508,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z538,Z4370,Z7547,Z538⟩,⟨(R u93 Z1486 93),Z5067,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5962,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3452,Z6725,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4602 u102 102),(R Z7777 u35 35),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5236,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6140,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3688,(R (R Z6935 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4006 u8 8),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,Z5527,Z2151,Z2151⟩,⟨(R u120 Z2874 120),Z6376,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4183,(R (R Z7439 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1358,(R Z4973 u76 76),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3207,Z6556,Z3207,Z3207⟩⟩,⟨⟨Z573,(R Z4432 u100 100),(R (R Z7654 u35 35) u88 88),Z573⟩,⟨(R u29 Z1502 29),Z5109,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z6004,Z2467,Z2467⟩,⟨Z3496,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z926,Z4654,Z7816,Z926⟩,⟨Z1734,Z5266,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z6192,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3733,(R Z7002 u35 35),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R (R Z7079 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),(R (R Z4740 u8 8) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1835,(R Z5423 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6270,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4070 u76 76),(R Z7363 u35 35),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z4874 u8 8) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2184,Z5579,Z2184,Z2184⟩,⟨Z2946,Z6424,Z2946,Z2946⟩⟩,⟨⟨Z460,(R (R Z4244 u60 60) u124 124),(R (R Z7463 u16 16) u80 80),Z460⟩,⟨Z1400,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2324 109),(R (R (R Z5780 u60 60) u100 100) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,Z6602,Z3320,Z3320⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4503 u60 60) u124 124),Z7732,(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5158 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6066 u35 35),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,Z6840,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R (R Z7188 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z5451 u60 60) u124 124),Z1948,Z1948⟩,⟨(R Z2755 u56 56),(R (R Z6310 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z287,(R (R (R Z4110 u60 60) u76 76) u124 124),(R (R Z7403 u16 16) u80 80),Z287⟩,⟨(R u93 Z1293 93),(R Z4916 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2222,Z2222⟩,⟨Z2999,(R Z6472 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),(R Z4336 u102 102),(R (R Z7484 u16 16) u80 80),(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5042 u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2358 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,Z6674,Z3359,Z3359⟩⟩,⟨⟨Z750,(R (R Z4555 u100 100) u102 102),Z7752,Z750⟩,⟨(R Z1604 u127 127),Z5211,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2522,Z6106,Z2522,Z2522⟩,⟨Z3635,Z6865,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7231 u88 88),(R u65 Z71 65)⟩,⟨Z1116,(R Z4813 u8 8),Z1116,Z1116⟩,⟨(R u45 Z2084 45),(R (R Z5491 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2804 63),(R (R Z6346 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z328,(R Z4151 u100 100),(R (R (R Z7427 u16 16) u80 80) u88 88),Z328⟩,⟨Z1335,(R (R Z4957 u76 76) u102 102),Z1335,Z1335⟩,⟨Z2242,(R Z5675 u102 102),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6524,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R Z4382 u100 100),(R Z7598 u35 35),Z555⟩,⟨(R u93 Z1490 93),Z5088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z5974,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R (R Z6749 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z883,(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z7782 u35 35),Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6154,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3704,(R (R Z6941 u16 16) u80 80),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4012 u8 8) u100 100),(R (R Z7299 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z4841 u8 8) u103 103),Z1154,Z1154⟩,⟨Z2159,Z5537,Z2159,Z2159⟩,⟨(R u120 Z2883 120),Z6384,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z392,Z4196,(R (R Z7445 u16 16) u80 80),Z392⟩,⟨Z1368,(R (R Z4981 u76 76) u100 100),Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z5723 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R Z3234 u61 61) 63),Z6565,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z580,(R Z4436 u102 102),(R Z7671 u88 88),Z580⟩,⟨(R u29 Z1506 29),(R Z5117 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6016,Z2475,Z2475⟩,⟨Z3506,(R (R Z6785 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z957 u20 20),Z4667,Z7828,(R Z957 u20 20)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2605 113),Z6202,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3741,Z7016,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7117 u88 88),(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),(R (R Z4744 u8 8) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z1873 45),Z5429,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6282,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,(R Z4079 u76 76),(R Z7369 u35 35),Z247⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z4891 u8 8) u60 60) u124 124),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2188,(R (R Z5595 u60 60) u124 124),Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z6432,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z475,Z4313,(R (R Z7469 u16 16) u80 80),Z475⟩,⟨Z1409,(R (R (R Z5021 u76 76) u102 102) u103 103),Z1409,Z1409⟩,⟨Z2329,(R Z5797 u102 102),Z2329,Z2329⟩,⟨Z3327,Z6614,Z3327,Z3327⟩⟩,⟨⟨Z696,(R Z4519 u102 102),(R Z7736 u35 35),Z696⟩,⟨(R u29 Z1564 29),(R Z5167 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6074,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,Z6847,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7192 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R (R Z4774 u8 8) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u35 35),(R (R Z5464 u100 100) u102 102),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2760 u56 56),(R (R Z6318 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4123,(R (R Z7410 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1309,(R Z4923 u76 76),Z1309,Z1309⟩,⟨Z2229,Z5638,Z2229,Z2229⟩,⟨(R u63 Z3017 63),(R Z6484 u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z513,Z4342,Z7497,Z513⟩,⟨(R u29 Z1471 29),(R (R (R Z5054 u60 60) u76 76) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,Z6692,Z3385,Z3385⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4578 u60 60) u100 100) u124 124),Z7765,(R Z773 u80 80)⟩,⟨Z1628,(R (R Z5219 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,Z6880,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3963 u60 60) u124 124),(R Z7257 u35 35),(R u1 Z90 1)⟩,⟨Z1138,(R (R Z4818 u8 8) u103 103),Z1138,Z1138⟩,⟨(R u109 Z2116 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2817 120),(R Z6354 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z334,(R Z4156 u102 102),(R (R (R Z7431 u16 16) u80 80) u88 88),Z334⟩,⟨Z1347,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1347,Z1347⟩,⟨Z2249,(R Z5685 u103 103),Z2249,Z2249⟩,⟨(R Z3181 u61 61),Z6538,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z559 u76 76),Z4395,Z7622,(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z5097,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2452,(R Z5984 u88 88),Z2452,Z2452⟩,⟨Z3464,Z6759,Z3464,Z3464⟩⟩,⟨⟨(R Z906 u20 20),(R Z4616 u102 102),(R Z7796 u35 35),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6170,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R Z6950 u35 35),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7304 u16 16) u80 80),Z141⟩,⟨Z1164,(R (R Z4850 u8 8) u102 102),Z1164,Z1164⟩,⟨Z2165,(R Z5546 u100 100),Z2165,Z2165⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6392,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4212,(R (R Z7450 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1378,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1378,Z1378⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5735 u60 60) u124 124),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 Z3267 63),(R Z6574 u35 35),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u16 16),Z4445,(R Z7687 u88 88),(R Z587 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),Z6034,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3542,(R (R Z6789 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4684 u60 60) u124 124),Z7839,(R u84 Z967 84)⟩,⟨(R Z1763 u102 102),(R Z5287 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2615 113),Z6220,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3760,(R (R Z7038 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z11 1)⟩,⟨(R u84 Z972 84),(R (R Z4723 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1817 u103 103),(R (R Z5304 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6242,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4050 u76 76),Z7346,(R u84 Z173 84)⟩,⟨Z1172,(R (R (R Z4860 u8 8) u100 100) u103 103),Z1172,Z1172⟩,⟨Z2176,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨(R u49 Z2907 49),Z6408,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4223 u103 103),(R (R (R Z7455 u16 16) u35 35) u80 80),(R u65 Z434 65)⟩,⟨Z1389,(R Z4997 u76 76),Z1389,Z1389⟩,⟨(R u109 Z2317 109),(R (R Z5754 u100 100) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3305 120),(R Z6584 u35 35),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,(R Z7699 u35 35),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5141,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6046,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3559,Z6817,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,Z7169,(R u65 Z31 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4754 u8 8),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1934,(R (R Z5440 u60 60) u124 124),Z1934,Z1934⟩,⟨Z2742,(R (R Z6298 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4088 u76 76) u102 102),Z7387,(R Z270 u8 8)⟩,⟨(R u29 Z1260 29),(R Z4908 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2211 u35 35),(R Z5610 u100 100),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2990,(R Z6454 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z495,Z4320,(R (R Z7474 u16 16) u80 80),Z495⟩,⟨Z1414,(R (R Z5029 u76 76) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z6638,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u80 80),Z4534,Z7742,(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5180 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),Z6084,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R Z6854 u35 35),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R (R Z7197 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1098,(R Z4800 u8 8),Z1098,Z1098⟩,⟨Z2032,(R Z5476 u102 102),Z2032,Z2032⟩,⟨(R u120 Z2773 120),(R (R Z6328 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z314,Z4136,(R (R Z7419 u16 16) u80 80),Z314⟩,⟨Z1317,(R (R Z4929 u76 76) u103 103),Z1317,Z1317⟩,⟨Z2235,(R Z5654 u102 102),Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6498 u35 35),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z524,Z4362,Z7530,Z524⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5063 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z5954,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,Z6721,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4594 u102 102),(R Z7773 u35 35),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z5230,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R Z6134 u35 35),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3680,(R Z6908 u35 35),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3991 u8 8),Z7275,(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z4829 u8 8) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,Z5519,Z2136,Z2136⟩,⟨(R u120 Z2869 120),(R Z6366 u35 35),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4178 u60 60) u124 124),(R (R Z7436 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1355,(R (R Z4970 u76 76) u102 102),Z1355,Z1355⟩,⟨Z2260,(R (R Z5699 u60 60) u124 124),Z2260,Z2260⟩,⟨Z3202,Z6546,Z3202,Z3202⟩⟩,⟨⟨Z567,Z4426,(R Z7651 u88 88),Z567⟩,⟨(R u93 Z1499 93),(R Z5105 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2460 u16 16),Z5998,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3491,Z6772,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7802,(R u84 Z922 84)⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3719,(R Z6992 u35 35),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R (R Z7075 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z982,(R (R Z4736 u8 8) u76 76),Z982,Z982⟩,⟨Z1832,Z5419,Z1832,Z1832⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6258 u35 35),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4064 u76 76),Z7354,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4868 u8 8) u102 102) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2180,(R (R Z5574 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6418,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4235,(R (R (R Z7460 u16 16) u35 35) u80 80),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5004 u76 76) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2321 109),(R Z5769 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z6592 u35 35),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4487,Z7716,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5150 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2500 49),Z6058,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3566,Z6837,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,Z7177,(R u1 Z36 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4759 u8 8) u102 102),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1943,(R Z5446 u103 103),Z1943,Z1943⟩,⟨Z2752,(R (R Z6306 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z281,(R Z4100 u76 76),(R (R Z7400 u16 16) u80 80),Z281⟩,⟨(R u93 Z1286 93),(R (R Z4912 u76 76) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2219,Z2219⟩,⟨(R Z2995 u124 124),(R Z6464 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4330 u100 100),(R (R Z7480 u16 16) u80 80),(R Z506 u76 76)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5037 u76 76),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2338 45),(R Z5823 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3353,Z6658,Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),Z4546,Z7749,(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6092,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z6862,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7201 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z4805 u8 8) u103 103),Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z5483 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2787,(R (R Z6336 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z320,Z4140,(R (R (R Z7424 u16 16) u80 80) u88 88),Z320⟩,⟨Z1327,(R Z4952 u76 76),Z1327,Z1327⟩,⟨Z2239,(R Z5666 u100 100),Z2239,Z2239⟩,⟨(R (R Z3050 u124 124) u127 127),Z6512,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4371,(R Z7577 u88 88),Z550⟩,⟨(R u93 Z1487 93),Z5068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z5966,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,(R (R Z6733 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4604 u102 102),(R Z7779 u35 35),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5237 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6142,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3691,(R (R Z6936 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4007 u8 8),(R (R Z7296 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1148,(R Z4836 u8 8),Z1148,Z1148⟩,⟨Z2156,(R (R Z5529 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u120 Z2877 120),Z6378,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z380,Z4184,(R (R Z7442 u16 16) u80 80),Z380⟩,⟨Z1359,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1359,Z1359⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5718 u102 102),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3208,Z6558,Z3208,Z3208⟩⟩,⟨⟨Z574,(R Z4433 u102 102),(R (R Z7655 u35 35) u88 88),Z574⟩,⟨(R u29 Z1503 29),Z5110,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6008,Z2469,Z2469⟩,⟨Z3498,(R (R Z6782 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z927,(R (R Z4662 u60 60) u124 124),Z7817,Z927⟩,⟨Z1735,(R (R Z5269 u100 100) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6194,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,(R Z7003 u35 35),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7080 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z4741 u8 8) u76 76) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1836,Z5425,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6272,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4074 u76 76),(R Z7364 u35 35),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2185,(R (R Z5584 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2956,Z6426,Z2956,Z2956⟩⟩,⟨⟨Z465,Z4246,(R (R Z7466 u16 16) u80 80),Z465⟩,⟨Z1406,(R Z5010 u76 76),Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,Z6604,Z3321,Z3321⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4504 u60 60) u124 124),(R Z7733 u35 35),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6068 u35 35),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z6841,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,(R (R Z7189 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z4769 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5452,Z1949,Z1949⟩,⟨(R Z2756 u56 56),(R (R Z6312 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z290,(R (R (R Z4111 u60 60) u76 76) u124 124),(R (R Z7406 u16 16) u80 80),Z290⟩,⟨(R u93 Z1299 93),(R (R (R Z4918 u60 60) u76 76) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,(R Z5630 u103 103),Z2223,Z2223⟩,⟨(R u63 Z3011 63),(R Z6474 u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z510,(R Z4337 u103 103),(R (R Z7485 u16 16) u80 80),Z510⟩,⟨(R u84 Z1450 84),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2359 109),(R Z5830 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z6676,Z3373,Z3373⟩⟩,⟨⟨Z767,(R (R Z4556 u100 100) u102 102),Z7753,Z767⟩,⟨Z1606,(R Z5212 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6108,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,Z6868,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7241,Z87⟩,⟨Z1119,(R Z4814 u8 8),Z1119,Z1119⟩,⟨Z2107,Z5494,Z2107,Z2107⟩,⟨(R u63 Z2805 63),(R (R Z6348 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z329,(R Z4152 u100 100),(R (R (R Z7428 u16 16) u80 80) u88 88),Z329⟩,⟨Z1343,(R (R Z4958 u76 76) u103 103),Z1343,Z1343⟩,⟨Z2243,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R Z4384 u100 100),Z7607,Z556⟩,⟨(R u93 Z1491 93),(R Z5093 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z5976,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z6753,Z3460,Z3460⟩⟩,⟨⟨Z900,(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z7785 u35 35),Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3706,(R (R Z6942 u16 16) u80 80),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4013 u8 8) u102 102),(R (R Z7300 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1155,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1155,Z1155⟩,⟨Z2160,(R (R Z5539 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6386,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4203,(R (R Z7446 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,(R (R Z4983 u76 76) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R Z5726 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 (R Z3235 u61 61) 63),Z6566,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z581,(R Z4438 u103 103),(R Z7672 u88 88),Z581⟩,⟨(R u29 Z1507 29),(R Z5118 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,Z6018,Z2478,Z2478⟩,⟨Z3527,(R (R Z6786 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z958 u20 20),Z4676,Z7830,(R Z958 u20 20)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5275 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2612 113),Z6206,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,Z7017,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,Z7136,(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),(R (R (R (R Z4748 u8 8) u60 60) u76 76) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1917 109),Z5431,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6288,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z256,(R Z4080 u76 76),Z7371,Z256⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4895 u8 8) u60 60) u124 124),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2189,Z5596,Z2189,Z2189⟩,⟨Z2978,Z6434,Z2978,Z2978⟩⟩,⟨⟨Z476,Z4314,(R (R Z7470 u16 16) u80 80),Z476⟩,⟨Z1410,(R (R Z5022 u76 76) u102 102),Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z6616,Z3328,Z3328⟩⟩,⟨⟨Z714,(R Z4520 u102 102),(R Z7738 u35 35),Z714⟩,⟨(R u29 Z1565 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6076,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,(R Z6848 u35 35),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R (R Z7193 u16 16) u35 35) u80 80),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),(R (R Z4775 u8 8) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1999 u35 35),(R (R Z5465 u100 100) u103 103),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u120 Z2762 120),(R (R Z6320 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4124,(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z297 u102 102)⟩,⟨Z1310,(R Z4924 u76 76),Z1310,Z1310⟩,⟨Z2230,(R (R Z5640 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u63 Z3018 63),(R Z6486 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z517,Z4350,Z7500,Z517⟩,⟨(R u29 Z1473 29),Z5058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z5850 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3422,Z6694,Z3422,Z3422⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4579 u60 60) u100 100) u124 124),Z7768,(R Z774 u80 80)⟩,⟨(R Z1629 u16 16),Z5220,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2527 49),Z6118,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3674,Z6882,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3975 u8 8) u76 76),(R Z7259 u35 35),(R u1 Z91 1)⟩,⟨Z1139,(R Z4819 u8 8),Z1139,Z1139⟩,⟨(R u109 Z2121 109),Z5509,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2820 120),(R Z6356 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z340,(R Z4159 u103 103),(R (R (R Z7432 u16 16) u80 80) u88 88),Z340⟩,⟨Z1348,(R Z4964 u76 76),Z1348,Z1348⟩,⟨Z2251,Z5688,Z2251,Z2251⟩,⟨(R Z3182 u61 61),Z6540,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z560 u76 76),Z4402,Z7629,(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2456,Z5986,Z2456,Z2456⟩,⟨Z3465,(R (R Z6764 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z907 u20 20),(R Z4622 u103 103),Z7797,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R (R Z6173 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3713,Z6951,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z1165,(R (R Z4851 u8 8) u103 103),Z1165,Z1165⟩,⟨Z2166,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2166,Z2166⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6394,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4216 u100 100),(R (R Z7451 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1380,(R Z4989 u76 76),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z5738,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3268 63),(R Z6576 u35 35),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4449,(R Z7688 u35 35),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5129 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),Z6036,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3545,(R (R Z6790 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4698 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),Z6224,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3761,(R (R Z7053 u16 16) u80 80),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
