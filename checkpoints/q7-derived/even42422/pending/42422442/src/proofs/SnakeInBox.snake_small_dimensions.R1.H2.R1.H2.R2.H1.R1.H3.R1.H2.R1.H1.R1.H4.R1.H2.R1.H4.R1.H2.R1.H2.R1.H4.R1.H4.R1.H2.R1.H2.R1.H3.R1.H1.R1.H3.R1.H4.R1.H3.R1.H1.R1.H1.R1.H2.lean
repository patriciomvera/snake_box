import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s18073 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 6715425586424339398702) (lf 548869) (lf 548869)) (node (lf 1482805) (lf 108863463030854) (lf 1482805) (lf 1482805)) (lf 778315) (lf 3318163)) (node (node (lf 109960357789828) (lf 100063880413238) (lf 109960357789828) (lf 109960357789828)) (lf 499755) (lf 7449927751) (lf 98960543318068)) (node (node (lf 5973155861) (lf 114361021562888) (lf 5973155861) (lf 5973155861)) (lf 127007083520135) (lf 13724936101522781798452) (lf 4295294992)) (node (node (lf 3154485291) (lf 9076861015148939018260) (lf 3154485291) (lf 3154485291)) (lf 14027423944) (lf 3408145) (lf 918833285130780712))) (node (node (node (lf 872488965) (lf 95663954591790) (lf 872488965) (lf 872488965)) (node (lf 134702591025301) (lf 1062963873617641528) (lf 134702591025301) (lf 134702591025301)) (lf 1810645) (lf 3375473)) (node (node (lf 13758472331) (lf 116556554731584) (lf 13758472331) (lf 13758472331)) (lf 8389107765) (lf 1908841) (lf 107214598307894)) (node (node (lf 1237135) (lf 1062963870396416008) (lf 1237135) (lf 1237135)) (lf 114912455614661) (lf 2023639) (lf 95662746484752)) (node (node (lf 11068532865973856010252) (lf 882802294994272292) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 102762974726248130400632900) (lf 3375405) (lf 112156629106728))) (node (node (node (lf 13221666949) (lf 7527091336166825705524) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 129756331606104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990885) (lf 3219847)) (node (node (lf 149534722342920) (lf 963882476886474828) (lf 149534722342920) (lf 149534722342920)) (lf 581699) (lf 8389500973) (lf 963880284506996808)) (node (node (lf 810742502000967812) (lf 936849886958518284) (lf 810742502000967812) (lf 810742502000967812)) (lf 5302231115) (lf 135256306679992) (lf 112155286831120)) (node (node (lf 1433647) (lf 1098992669294493732) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3440961) (lf 6715425585324827770924))) (node (node (node (lf 13355786375) (lf 963869282746941492) (lf 13355786375) (lf 13355786375)) (lf 1107986125593821334) (lf 6778560549) (lf 13087014928)) (node (node (lf 954862087049461892) (lf 101166881374235) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377215173) (lf 131407344877742) (lf 8322138179)) (node (node (lf 1035927981061849222) (lf 7305793436785970806798) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130306155323589) (lf 3449251) (lf 6443089936)) (node (node (lf 1071953480082866318) (lf 114360350081062) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 53332287348821) (lf 3391821) (lf 94563235004460)))) (node (node (node (node (lf 1106053) (lf 810743596881182766) (lf 1106053) (lf 1106053)) (node (lf 93089501971846011145191444) (lf 129756332163180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 104576584825608356753915930) (lf 3473761)) (node (node (lf 9597722763) (lf 109959484866624) (lf 9597722763) (lf 9597722763)) (lf 516123) (lf 6912794663) (lf 963869282075697204)) (node (node (lf 1261056277933637652) (lf 1107982274484158472) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1646665) (lf 16443547861) (lf 810742494416699408)) (node (node (lf 11611234443) (lf 891809493309505558) (lf 11611234443) (lf 11611234443)) (lf 5839167571) (lf 3424537) (lf 100059853537320))) (node (node (node (lf 1409392645) (lf 7822338317239982850094) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 891820484265033796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054863) (lf 3482023)) (node (node (lf 13758734477) (lf 918844281589432392) (lf 13758734477) (lf 13758734477)) (lf 1548461) (lf 15638257865) (lf 5235040320)) (node (node (lf 1351843) (lf 1062924286098604040) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 16577880279) (lf 98960341893136)) (node (node (lf 103915728511141) (lf 1044931881579905060) (lf 103915728511141) (lf 103915728511141)) (lf 134704470319301) (lf 3359023) (lf 116556554731560))) (node (node (node (lf 1006706695) (lf 98961281515572) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957927) (lf 1108015264664830060) (lf 101717107957927) (lf 101717107957927)) (lf 1892547) (lf 3473789)) (node (node (lf 12013707411) (lf 116554675683406) (lf 12013707411) (lf 12013707411)) (lf 1630403) (lf 130307497500845) (lf 112155421147203)) (node (node (lf 8412526040113556504708) (lf 1098992667683880972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15772246155) (lf 14020088513050675216444) (lf 6442975248)) (node (node (lf 11142328850567594852366) (lf 828759099599945766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 65426781003847) (lf 3547567) (lf 7822230229749414133804))) (node (node (node (lf 11208417415) (lf 100060793143350) (lf 11208417415) (lf 11208417415)) (lf 3825655861) (lf 16443613413) (lf 4496818216)) (node (node (lf 14429642899) (lf 13959364635) (lf 14429642899) (lf 14429642899)) (lf 117111747289221) (lf 24696963176) (lf 116561319559252)) (node (node (lf 57727112241189) (lf 9076861011850404134926) (lf 57727112241189) (lf 57727112241189)) (lf 8117504253868195217548) (lf 3383707) (lf 117654187327504)) (node (node (lf 11879694508) (lf 882806693846089784) (lf 11879694508) (lf 11879694508)) (lf 6510288983) (lf 3359055) (lf 94566322012204)))) (node (node (node (node (lf 1597573) (lf 7527091332868290822190) (lf 1597573) (lf 1597573)) (node (lf 101716973740181) (lf 129754184122456) (lf 101716973740181) (lf 101716973740181)) (lf 14765670602) (lf 3162467)) (node (node (lf 909820592747806859) (lf 112156629106752) (lf 909820592747806859) (lf 909820592747806859)) (lf 1548467) (lf 15638257831) (lf 98964368547892)) (node (node (lf 221195) (lf 936856483759947784) (lf 221195) (lf 221195)) (lf 57730333745223) (lf 2023543) (lf 94563234840592)) (node (node (lf 8633859947400709554314) (lf 1107982275423682582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16309215443) (lf 3195173) (lf 112155286831144))) (node (node (node (lf 4630814725) (lf 963865983540903982) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 1044949475913433156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 193520556818524) (lf 3195253)) (node (node (lf 81605370723237347941498886) (lf 954873080487510088) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1441187619047702584) (lf 16040960235) (lf 6442975267)) (node (node (lf 1351717) (lf 6789068428839538032652) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 16577896633) (lf 98962489376784)) (node (node (lf 103915460010125) (lf 936849888569131044) (lf 103915460010125) (lf 103915460010125)) (lf 134705007206549) (lf 3424565) (lf 6641611587432091074604))) (node (node (node (lf 2617368583) (lf 900818887963639860) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669463) (lf 9076897092324469669996) (lf 135802102669463) (lf 135802102669463)) (lf 1876069) (lf 117660831105059)) (node (node (lf 945853788350218387) (lf 8322285646) (lf 945853788350218387) (lf 945853788350218387)) (lf 46734412161093) (lf 130307430383788) (lf 112163273048140)) (node (node (lf 88859811084653856798556166) (lf 936830095883141134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12249124504285601153092) (lf 2015470) (lf 109957605818384)) (node (node (lf 97318524477583) (lf 96768164036646) (lf 97318524477583) (lf 97318524477583)) (lf 103367511432038939215151174) (lf 3342661) (lf 819749694476828716))) (node (node (node (lf 1140924421) (lf 7896125297933001785398) (lf 1140924421) (lf 1140924421)) (lf 35737953542185) (lf 16443547813) (lf 10939760680)) (node (node (lf 963870385950048390) (lf 792716006916276232) (lf 963870385950048390) (lf 963870385950048390)) (lf 8412670172895966150788) (lf 16443662515) (lf 117660831187030)) (node (node (lf 31338833158153) (lf 792724803814735892) (lf 31338833158153) (lf 31338833158153)) (lf 8707854109071898083468) (lf 3293449) (lf 819749693805658152)) (node (node (lf 1466419) (lf 1044936280431722552) (lf 1466419) (lf 1466419)) (lf 5973385289) (lf 3391829) (lf 918828888426643500)))) (node (node (node (node (lf 1597575) (lf 918829986595995694) (lf 1597575) (lf 1597575)) (node (lf 103916265447589) (lf 7305793459875714990136) (lf 103916265447589) (lf 103916265447589)) (lf 8389402717) (lf 3211625)) (node (node (lf 9887652990688889487364) (lf 6443089984) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 4362575925) (lf 16577781959) (lf 918834384642531382)) (node (node (lf 1548429) (lf 8560181037701221892104) (lf 1548429) (lf 1548429)) (lf 48933166948361) (lf 2023667) (lf 94566321848336)) (node (node (lf 11068316684945203691532) (lf 792724804888477732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 64327135158341) (lf 3211559) (lf 8322023464))) (node (node (node (lf 13221568645) (lf 963865984212058158) (lf 13221568645) (lf 13221568645)) (node (lf 30239992635415) (lf 1044949476047650886) (lf 30239992635415) (lf 30239992635415)) (lf 942183) (lf 3277175)) (node (node (lf 11745222791) (lf 112156629123148) (lf 11745222791) (lf 11745222791)) (lf 175926223028280) (lf 15772246187) (lf 8322048064)) (node (node (lf 88255274414894044026257412) (lf 792724803277864972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1044945627757707400) (lf 2007273) (lf 100060793061392)) (node (node (lf 8707655931444491223180) (lf 114360215863332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1098999269653364884) (lf 3391803) (lf 7822203208151649861676))) (node (node (node (lf 4765048839) (lf 963869282075787316) (lf 4765048839) (lf 4765048839)) (lf 828762948696850582) (lf 7047258149) (lf 5235040272)) (node (node (lf 14295408787) (lf 117656066457686) (lf 14295408787) (lf 14295408787)) (lf 97926681115943859833552900) (lf 7449927759) (lf 117653516173379)) (node (node (lf 127005875364007) (lf 114361021612046) (lf 127005875364007) (lf 127005875364007)) (lf 130306155323595) (lf 3219847) (lf 112156629106704)) (node (node (lf 131403384971407) (lf 1107982276497424422) (lf 131403384971407) (lf 131403384971407)) (lf 135804116066455) (lf 3260743) (lf 819749696624312364))) (node (node (node (lf 79791760605864921497911300) (lf 100063880265782) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416639157) (lf 7449944167) (lf 94564442988588)) (node (node (lf 3825393673) (lf 792724803009429512) (lf 3825393673) (lf 3825393673)) (lf 98531217785703672605851654) (lf 2007157) (lf 10939760736)) (node (node (lf 10920724715757726105608) (lf 1062946279015677972) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12322920480632667160590) (lf 3326221) (lf 819750793317302312)) (node (node (lf 16308936883) (lf 1107986675215024184) (lf 16308936883) (lf 16308936883)) (lf 761939) (lf 3539287) (lf 94566322126892))))) (node (node (node (node (node (lf 548871) (lf 810743594733699118) (lf 548871) (lf 548871)) (node (lf 64324987412517) (lf 1107994371796418630) (lf 64324987412517) (lf 64324987412517)) (lf 778267) (lf 3375457)) (node (node (lf 13422895238) (lf 109956397858880) (lf 13422895238) (lf 13422895238)) (lf 499739) (lf 7449927719) (lf 900818886352986164)) (node (node (lf 5973155849) (lf 96766150770696) (lf 5973155849) (lf 5973155849)) (lf 1035945575462789314) (lf 13724904574675183108148) (lf 117653515862032)) (node (node (lf 3154468875) (lf 792723704437309462) (lf 3154468875) (lf 3154468875)) (lf 1712332) (lf 3457297) (lf 963869282075574312))) (node (node (node (lf 1409359877) (lf 95665833639982) (lf 1409359877) (lf 1409359877)) (node (lf 103915996881045) (lf 1107999869891428408) (lf 103915996881045) (lf 103915996881045)) (lf 1810637) (lf 3408241)) (node (node (lf 112711552835723) (lf 117654187327552) (lf 112711552835723) (lf 112711552835723)) (lf 8389107757) (lf 7047274537) (lf 100063880175670)) (node (node (lf 1228942) (lf 1098992667415445512) (lf 1228942) (lf 1228942)) (lf 128106595147973) (lf 2023607) (lf 963865983540641808)) (node (node (lf 97318390292645) (lf 891809494249029668) (lf 97318390292645) (lf 97318390292645)) (lf 102762089264516544363790356) (lf 3391789) (lf 112158508154920))) (node (node (node (lf 13221798021) (lf 819754094670823476) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 130855843250264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1876163) (lf 3391869)) (node (node (lf 149534722326536) (lf 963882478765523020) (lf 149534722326536) (lf 149534722326536)) (lf 614467) (lf 7315497005) (lf 109957605818435)) (node (node (lf 1026919682631049378) (lf 7305793435686459179020) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5302214667) (lf 1024123) (lf 5235015696)) (node (node (lf 61026049777679) (lf 1107999868549251108) (lf 61026049777679) (lf 61026049777679)) (lf 65426915254343) (lf 3473729) (lf 810742495222071340))) (node (node (node (lf 10134610055) (lf 963869284625989684) (lf 10134610055) (lf 10134610055)) (lf 1515577) (lf 15906709733) (lf 98966985670696)) (node (node (lf 1237015) (lf 101166881923128) (lf 1237015) (lf 1237015)) (lf 117111478853765) (lf 7449976937) (lf 963886874261880899)) (node (node (lf 8486322024707295297670) (lf 936856484162600974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 130306960662733) (lf 3482023) (lf 8322138128)) (node (node (lf 1071953480082833550) (lf 1044949473900167206) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 48934106603593) (lf 3457357) (lf 954857684640202796)))) (node (node (node (node (lf 1138821) (lf 810743598760230958) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337380) (lf 130855843790958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1810643) (lf 3490145)) (node (node (lf 11476770955) (lf 112155421147200) (lf 11476770955) (lf 11476770955)) (lf 1007679) (lf 16040927463) (lf 98966986031156)) (node (node (lf 1261056277933637640) (lf 936849886690082824) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 48933166964805) (lf 16443547829) (lf 819749693805658128)) (node (node (lf 15772000427) (lf 114361021677590) (lf 15772000427) (lf 15772000427)) (lf 14430150867) (lf 3473689) (lf 918834384642424872))) (node (node (node (lf 4630618117) (lf 7896125293534955274286) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 8560181070686570725444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1585320401457348696) (lf 3506545)) (node (node (lf 918828891447050372) (lf 963880277192065096) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362592311) (lf 15638241481) (lf 116553870237760)) (node (node (lf 1368227) (lf 1098953083654438920) (lf 1368227) (lf 1368227)) (lf 128106595147913) (lf 16577781975) (lf 918833285130780688)) (node (node (lf 97318390243469) (lf 1062946280089419812) (lf 97318390243469) (lf 97318390243469)) (lf 117112149942421) (lf 3408175) (lf 117654187327528))) (node (node (node (lf 1543577607) (lf 963869282075672628) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957911) (lf 1108015258624950360) (lf 101717107957911) (lf 101717107957911)) (lf 1990891) (lf 3506557)) (node (node (lf 14161191059) (lf 116556554731598) (lf 14161191059) (lf 14161191059)) (lf 1663171) (lf 130307833233612) (lf 963882476215304259)) (node (node (lf 1368103) (lf 1107999866938638348) (lf 1368103) (lf 1368103)) (lf 1053954476615417994) (lf 14020088513050138345532) (lf 8322023440)) (node (node (lf 11142328850567594819598) (lf 882802295128490022) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 47834326425623) (lf 3178821) (lf 7896017206044386557996))) (node (node (node (lf 13355901063) (lf 100062001102902) (lf 13355901063) (lf 13355901063)) (lf 35737953558569) (lf 15906676933) (lf 10939383848)) (node (node (lf 12282159239) (lf 792711608869699592) (lf 12282159239) (lf 12282159239)) (lf 7822338331541218279556) (lf 24696946792) (lf 116556554731587)) (node (node (lf 31338833174537) (lf 792716007721582612) (lf 31338833174537) (lf 31338833174537)) (lf 8707800064226900869260) (lf 3178761) (lf 117656066375696)) (node (node (lf 11879694508) (lf 891813893100847160) (lf 11879694508) (lf 11879694508)) (lf 5973401673) (lf 3457359) (lf 900814489917128748)))) (node (node (node (node (lf 1138823) (lf 7896026214343152943150) (lf 1138823) (lf 1138823)) (node (lf 134702591025331) (lf 135251742343256) (lf 134702591025331) (lf 134702591025331)) (lf 1810525) (lf 3195235)) (node (node (lf 1155085) (lf 112158508154944) (lf 1155085) (lf 1155085)) (lf 1548459) (lf 16577847527) (lf 100066497396790)) (node (node (lf 1220749) (lf 882780299661443080) (lf 1220749) (lf 1220749)) (lf 48933166964745) (lf 1684411689229664342) (lf 954857684640038928)) (node (node (lf 1417261) (lf 7305793441184017317910) (lf 1417261) (lf 1417261)) (lf 14430134419) (lf 3309861) (lf 5235015720))) (node (node (node (lf 9463472261) (lf 95665833754670) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 1044942872669519940) (lf 1499191) (lf 1499191)) (lf 193520556818520) (lf 3309941)) (node (node (lf 9961593105863934074886) (lf 963880279742267464) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1441187619047702584) (lf 15906726091) (lf 10939531328)) (node (node (lf 29140078370853) (lf 936830095748923404) (lf 29140078370853) (lf 29140078370853)) (lf 128107132035209) (lf 2023657) (lf 98964368424976)) (node (node (lf 130303739076749) (lf 828752497295687716) (lf 130303739076749) (lf 130303739076749)) (lf 134704470204565) (lf 3359031) (lf 6715398563727063498796))) (node (node (node (lf 4764852231) (lf 7896125296833490157620) (lf 4764852231) (lf 4764852231)) (lf 100617327796375) (lf 7315726437) (lf 98960543219728)) (node (node (lf 1220629) (lf 963886874932985940) (lf 1220629) (lf 1220629)) (lf 97926681115943860034904130) (lf 1957999) (lf 112158508154947)) (node (node (lf 88859811120682653817520134) (lf 792723703900438542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12249052438445024641036) (lf 3162371) (lf 109959484866576)) (node (node (lf 131403519221927) (lf 1044931881714122790) (lf 131403519221927) (lf 131403519221927)) (lf 103366625961301253300994070) (lf 3162439) (lf 7527091331768779194412))) (node (node (node (lf 2751602697) (lf 918834385984782390) (lf 2751602697) (lf 2751602697)) (lf 4362543157) (lf 15369543845) (lf 94562496806956)) (node (node (lf 1543675913) (lf 792723703497785352) (lf 1543675913) (lf 1543675913)) (lf 1630279) (lf 16577880243) (lf 117656066375747)) (node (node (lf 57728185999397) (lf 828759098391986196) (lf 57728185999397) (lf 57728185999397)) (lf 61028197523471) (lf 3326217) (lf 94562295316520)) (node (node (lf 3691421747) (lf 1062950678941237304) (lf 3691421747) (lf 3691421747)) (lf 6510288969) (lf 3424597) (lf 918828890305691692)))) (node (node (node (node (lf 1204363) (lf 95662746632238) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 936856486981173304) (lf 103916265447573) (lf 103916265447573)) (lf 8389369941) (lf 3309929)) (node (node (lf 9887797105876965343236) (lf 8322138176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 4362575917) (lf 16577781927) (lf 100060793167926)) (node (node (lf 1810573) (lf 8707754990291166740488) (lf 1810573) (lf 1810573)) (lf 57729259970569) (lf 16577880279) (lf 810743593928343568)) (node (node (lf 11068532865973856059428) (lf 936839992964333604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 64327403610181) (lf 3309863) (lf 963880277192015912))) (node (node (node (lf 11074117765) (lf 963865986091106350) (lf 11074117765) (lf 11074117765)) (node (lf 65424633258023) (lf 1044943972181147718) (lf 65424633258023) (lf 65424633258023)) (lf 106994141370981130044981282) (lf 3342711)) (node (node (lf 95667109314694) (lf 112158508171340) (lf 95667109314694) (lf 95667109314694)) (lf 175926223011896) (lf 1071986469458493610) (lf 918844288233209928)) (node (node (lf 99517413499013) (lf 828759097855115276) (lf 99517413499013) (lf 99517413499013)) (lf 1044949476249747592) (lf 2007225) (lf 100062001020944)) (node (node (lf 8707709976289488486540) (lf 1044949473765949476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098995421161226388) (lf 3350935) (lf 7895990184446622285868))) (node (node (node (lf 9597689991) (lf 98962489589812) (lf 9597689991) (lf 9597689991)) (lf 1107986675685277862) (lf 7852630117) (lf 117653516083216)) (node (node (lf 12147925125) (lf 96766150270984) (lf 12147925125) (lf 12147925125)) (lf 117111747322053) (lf 7449731119) (lf 117660831105102)) (node (node (lf 819750800901554310) (lf 96766553423886) (lf 819750800901554310) (lf 819750800901554310)) (lf 114912724082829) (lf 3318163) (lf 112158508154896)) (node (node (lf 131403384938639) (lf 936849888703348774) (lf 131403384938639) (lf 131403384938639)) (lf 135254360342726) (lf 3293511) (lf 819749698503360556))) (node (node (node (lf 9195012228) (lf 954863183003811894) (lf 9195012228) (lf 9195012228)) (lf 12416630964) (lf 7986815079) (lf 107213927219244)) (node (node (lf 5972877321) (lf 936839991085285384) (lf 5972877321) (lf 5972877321)) (lf 98531217821732469624815622) (lf 68727329415221) (lf 8322285635)) (node (node (lf 10920940896786378440712) (lf 936849887495389204) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 12322920488879339945998) (lf 3211535) (lf 95661806960680)) (node (node (lf 12282388627) (lf 114362364067908) (lf 12282388627) (lf 12282388627)) (lf 761931) (lf 3277145) (lf 954857685445673004))))) (node (node (node (node (node (lf 548875) (lf 7527082325669036064814) (lf 548875) (lf 548875)) (node (lf 64325255864341) (lf 13960085592) (lf 64325255864341) (lf 64325255864341)) (lf 680011) (lf 3408225)) (node (node (lf 13422895236) (lf 954873077803057216) (lf 13422895236) (lf 13422895236)) (lf 516147) (lf 7986798663) (lf 918833285130903604)) (node (node (lf 1261038683465875464) (lf 1044931879700856840) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 1035937878814244998) (lf 16443662549) (lf 6442778640)) (node (node (lf 7181033515) (lf 936838892513165334) (lf 7181033515) (lf 7181033515)) (lf 1712328) (lf 3490065) (lf 98962489376808))) (node (node (node (lf 2483101701) (lf 900815589428756526) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 9076861034940148318264) (lf 134702322458773) (lf 134702322458773)) (lf 6510338135) (lf 3441009)) (node (node (lf 11610988677) (lf 117656066375744) (lf 11610988677) (lf 11610988677)) (lf 12685058221) (lf 7047028777) (lf 109955995164736)) (node (node (lf 303139) (lf 1107999866670202888) (lf 303139) (lf 303139)) (lf 110514274869385) (lf 16577781943) (lf 95663954444304)) (node (node (lf 97318390292621) (lf 114361021792292) (lf 97318390292621) (lf 97318390292621)) (lf 102762974726248130400632852) (lf 3457325) (lf 963886874261880872))) (node (node (node (lf 7231862348606289805445) (lf 819754096549871668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93696104703966975552176150) (lf 134154378182744) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1925351) (lf 3416479)) (node (node (lf 1543675923) (lf 112158508318796) (lf 1543675923) (lf 1543675923)) (lf 680003) (lf 68726792233005) (lf 109959484866627)) (node (node (lf 1026915284114751620) (lf 936856484028383244) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15772262603) (lf 14020088513050675347548) (lf 116553870213136)) (node (node (lf 11142328850567594852390) (lf 1044925280483475492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 48934106488855) (lf 3506497) (lf 7527082324569524437036))) (node (node (node (lf 11208351879) (lf 98964368785460) (lf 11208351879) (lf 11208351879)) (lf 35737953558581) (lf 15638241477) (lf 98960543219752)) (node (node (lf 5838921751) (lf 107758045659163) (lf 5838921751) (lf 5838921751)) (lf 125907571875973) (lf 202317522370664) (lf 963886881576763476)) (node (node (lf 31338833174565) (lf 114358739468302) (lf 31338833174565) (lf 31338833174565)) (lf 130306960629957) (lf 3514795) (lf 116554675683344)) (node (node (lf 1071952929991475342) (lf 1044926379995103270) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5973401685) (lf 3490125) (lf 963864884029161516)))) (node (node (node (node (lf 1204357) (lf 819750793988456494) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337364) (lf 134154378674292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810635) (lf 3514795)) (node (node (lf 13624254603) (lf 954875276826345536) (lf 13624254603) (lf 13624254603)) (lf 417835) (lf 16577798375) (lf 98962489499700)) (node (node (lf 1261056277933621256) (lf 828737104132898824) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 57729259987013) (lf 16443416757) (lf 94562295316496)) (node (node (lf 11745452171) (lf 96767090294806) (lf 11745452171) (lf 11745452171)) (lf 16309199059) (lf 3490073) (lf 100062001020968))) (node (node (node (lf 2483200005) (lf 918829987938271278) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 9076689904751377694788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401457348696) (lf 3539313)) (node (node (lf 1171471) (lf 109957605867592) (lf 1171471) (lf 1171471)) (lf 4362592303) (lf 128108541542600) (lf 117653516083264)) (node (node (lf 1400995) (lf 1107960283043397640) (lf 1400995) (lf 1400995)) (lf 128107132035269) (lf 16577650871) (lf 98961281417232)) (node (node (lf 130304007577765) (lf 1098975077108449316) (lf 130304007577765) (lf 130304007577765)) (lf 134705007206597) (lf 3522863) (lf 117656066375720))) (node (node (node (lf 2617319431) (lf 98962489475124) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 9076861061328427384936) (lf 101717107859607) (lf 101717107859607)) (lf 1925315) (lf 3539325)) (node (node (lf 12013723795) (lf 117654187327566) (lf 12013723795) (lf 12013723795)) (lf 1728707) (lf 130307833233580) (lf 963882483530252364)) (node (node (lf 30239724216359) (lf 9076861010750892507148) (lf 30239724216359) (lf 30239724216359)) (lf 1679437) (lf 114852565098911132447113276) (lf 918844280247222288)) (node (node (lf 97318524510375) (lf 891809494383247398) (lf 97318524510375) (lf 97318524510375)) (lf 65427317907527) (lf 3195205) (lf 810742497369554988))) (node (node (node (lf 13356032135) (lf 100063880151094) (lf 13356032135) (lf 13356032135)) (lf 4362543159) (lf 15906676901) (lf 10939531304)) (node (node (lf 14429642887) (lf 792714907404632072) (lf 14429642887) (lf 14429642887)) (lf 8412634141899923931268) (lf 1990771) (lf 117654187327523)) (node (node (lf 57728185999399) (lf 792723704303091732) (lf 57728185999399) (lf 57728185999399)) (lf 8707854109071898132620) (lf 3211529) (lf 8322285584)) (node (node (lf 1450158) (lf 114361558761528) (lf 1450158) (lf 1450158)) (lf 53332287332425) (lf 3490127) (lf 918828887218683948)))) (node (node (node (node (lf 1204359) (lf 819750796135940142) (lf 1204359) (lf 1204359)) (node (lf 99517816152213) (lf 1062977067220303976) (lf 99517816152213) (lf 99517816152213)) (lf 6510321749) (lf 3342691)) (node (node (lf 24740152582149) (lf 116553870327872) (lf 24740152582149) (lf 24740152582149)) (lf 1466539) (lf 16040911047) (lf 100060054945846)) (node (node (lf 1548437) (lf 936857583271591944) (lf 1548437) (lf 1548437)) (lf 57729259986953) (lf 1684411689229533238) (lf 963864884028997648)) (node (node (lf 59926403964965) (lf 114359276339222) (lf 59926403964965) (lf 59926403964965)) (lf 8929188018558074372242) (lf 3326245) (lf 117653516058664))) (node (node (node (lf 10000343173) (lf 954858784957300782) (lf 10000343173) (lf 10000343173)) (node (lf 31339772698647) (lf 9076861041537218084932) (lf 31339772698647) (lf 31339772698647)) (lf 193520556802136) (lf 3211639)) (node (node (lf 9961593105863866925062) (lf 109959485063240) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1441187619047702584) (lf 16040943819) (lf 6442999872)) (node (node (lf 88255274378863047984037892) (lf 792723703766220812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1044949476249747652) (lf 2023609) (lf 100059853537296)) (node (node (lf 6936768500368374268044) (lf 936856485638996004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1098999269653364932) (lf 3424567) (lf 783720897457799212))) (node (node (node (lf 2617434119) (lf 918833286473154612) (lf 2617434119) (lf 2617434119)) (lf 135801968418967) (lf 7852597349) (lf 100060054863888)) (node (node (lf 5704687637) (lf 963886876812034132) (lf 5704687637) (lf 5704687637)) (lf 97926681079912863791333380) (lf 7449960527) (lf 116553870327875)) (node (node (lf 88859811120685952352403462) (lf 936838891976294414) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12249124504285601153036) (lf 3187075) (lf 954875276826345488)) (node (node (lf 131403519221903) (lf 1062946280223637542) (lf 131403519221903) (lf 131403519221903)) (lf 103367511432038939215151126) (lf 3211591) (lf 819749695416352812))) (node (node (node (lf 4899086345) (lf 918834387863830582) (lf 4899086345) (lf 4899086345)) (lf 3825639465) (lf 9003074085041038983332) (lf 94563235029036)) (node (node (lf 3825393685) (lf 936838891573641224) (lf 3825393685) (lf 3825393685)) (lf 47834058006599) (lf 16309182643) (lf 117660831416406)) (node (node (lf 57727112224777) (lf 114361021661204) (lf 57727112224777) (lf 57727112224777)) (lf 12322920488879339946054) (lf 3195149) (lf 94564442800168)) (node (node (lf 12282405043) (lf 1071957878195994680) (lf 12282405043) (lf 12282405043)) (lf 12691792317210438565960) (lf 3359063) (lf 954857684640317484)))) (node (node (node (node (lf 7158066364012550996100) (lf 954858784151830574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 114361558040632) (lf 101716973625493) (lf 101716973625493)) (lf 8389369933) (lf 3342697)) (node (node (lf 9887797121270128132100) (lf 963886874261880896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8389140541) (lf 15503777959) (lf 954863182198366262)) (node (node (lf 1810621) (lf 114358336815112) (lf 1810621) (lf 1810621)) (lf 57730333745161) (lf 16577880247) (lf 819750793317302288)) (node (node (lf 11068532857727317475340) (lf 747687704002871332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48933972254741) (lf 3326247) (lf 109957605818408))) (node (node (node (lf 13221601413) (lf 95665833902126) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 9076861042636729712710) (lf 65424633159703) (lf 65424633159703)) (lf 1892581) (lf 3449251)) (node (node (lf 9346855575561) (lf 954875277631717452) (lf 9346855575561) (lf 9346855575561)) (lf 1597507) (lf 1941613) (lf 109956397858883)) (node (node (lf 125906229502117) (lf 114361021595660) (lf 125906229502117) (lf 125906229502117)) (lf 1044949476249731208) (lf 16443580601) (lf 100063880069136)) (node (node (lf 8707709974640019669132) (lf 1062963872275464228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002017000365523092) (lf 3375425) (lf 783720899605282860))) (node (node (node (lf 10134560903) (lf 98964368638004) (lf 10134560903) (lf 10134560903)) (lf 1107986675685277846) (lf 7315693637) (lf 6442737680)) (node (node (lf 14295408773) (lf 74772696489992) (lf 14295408773) (lf 14295408773)) (lf 125907840344261) (lf 16040943791) (lf 6443089987)) (node (node (lf 1035927981531652258) (lf 1044931880103510030) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 130305886871749) (lf 3350935) (lf 116553870327824)) (node (node (lf 792729753094504590) (lf 828753596807315494) (lf 792729753094504590) (lf 792729753094504590)) (lf 135254360342678) (lf 3342663) (lf 900814488306450476))) (node (node (node (lf 109960357789828) (lf 963870382258569270) (lf 109960357789828) (lf 109960357789828)) (lf 516157) (lf 7047274567) (lf 95662746656814)) (node (node (lf 5973155863) (lf 747672310840082440) (lf 5973155863) (lf 5973155863)) (lf 127008023060679) (lf 68727329300533) (lf 13087244384)) (node (node (lf 10920940896786378424328) (lf 114359142121492) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 12322920488879339913230) (lf 3244303) (lf 95663954444328)) (node (node (lf 16308953267) (lf 1062957276011003972) (lf 16308953267) (lf 16308953267)) (lf 761883) (lf 3359067) (lf 963864884700430380))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896017207143898185774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 127557308907624) (lf 64324987297813) (lf 64324987297813)) (lf 614427) (lf 3440993)) (node (node (lf 1006739467) (lf 109957605818432) (lf 1006739467) (lf 1006739467)) (lf 516139) (lf 7986798631) (lf 954862082686738484)) (node (node (lf 1261056275651919880) (lf 1062946278210371592) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 1035945575395639430) (lf 16443662517) (lf 783720896249823248)) (node (node (lf 11745468587) (lf 828759098526203926) (lf 11745468587) (lf 11745468587)) (lf 14027423944) (lf 3522833) (lf 98964368425000))) (node (node (node (lf 4630585349) (lf 918829986730311726) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 936857587298123844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338127) (lf 3457393)) (node (node (lf 13758472325) (lf 8322285632) (lf 13758472325) (lf 13758472325)) (lf 1548469) (lf 13282128667113555558440) (lf 112155286855744)) (node (node (lf 319523) (lf 1044909887320686600) (lf 319523) (lf 319523)) (lf 128107132035271) (lf 16577650871) (lf 95665833492496)) (node (node (lf 130304007577771) (lf 96768029818916) (lf 130304007577771) (lf 130304007577771)) (lf 102762974726246480931749908) (lf 3522861) (lf 116554675683368))) (node (node (node (lf 1105927) (lf 918833285130879028) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 135253889826904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990887) (lf 3441021)) (node (node (lf 10134659219) (lf 963886874261880910) (lf 10134659219) (lf 10134659219)) (lf 1614019) (lf 130307900154029) (lf 109964250021960)) (node (node (lf 1026919682161262724) (lf 114358605250572) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 13758980235) (lf 14020088513050675347516) (lf 117653516058640)) (node (node (lf 11142328842320922066958) (lf 9076861023945032040484) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 65426915254295) (lf 3522881) (lf 810742496161595436))) (node (node (node (lf 13355835527) (lf 918834384642506806) (lf 13355835527) (lf 13355835527)) (lf 31339772813353) (lf 15638241445) (lf 10939269160)) (node (node (lf 12282159251) (lf 107760394633284) (lf 12282159251) (lf 12282159251)) (lf 125908377247941) (lf 24696963180) (lf 116554675683395)) (node (node (lf 22542605918217) (lf 1098992667818098702) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898132676) (lf 3547567) (lf 116556554731536)) (node (node (lf 11879694508) (lf 9076861025044543668262) (lf 11879694508) (lf 11879694508)) (lf 53332287348809) (lf 3539277) (lf 94564442964012)))) (node (node (node (node (lf 1335429) (lf 7379517380278345973806) (lf 1335429) (lf 1335429)) (node (lf 101716973740197) (lf 135253890302070) (lf 101716973740197) (lf 101716973740197)) (lf 1728715) (lf 3539297)) (node (node (lf 11476787339) (lf 963882476215304256) (lf 11476787339) (lf 11476787339)) (lf 94905178124558540946620442) (lf 15638257863) (lf 107214464090164)) (node (node (lf 221203) (lf 7305793433487435923464) (lf 221203) (lf 221203)) (lf 40136939708425) (lf 1103514964915290292) (lf 918828887084204048)) (node (node (lf 15772016811) (lf 1062946279149895702) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 3178789) (lf 100063880069160))) (node (node (node (lf 4630683653) (lf 918829989817319470) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 114362363347012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401457348696) (lf 3178869)) (node (node (lf 43433863553039) (lf 954873078608461896) (lf 43433863553039) (lf 43433863553039)) (lf 4228309039) (lf 7315742795) (lf 117660831105088)) (node (node (lf 1466531) (lf 9076861008551869251592) (lf 1466531) (lf 1466531)) (lf 114912455598217) (lf 2023669) (lf 963869282075574288)) (node (node (lf 103915728511117) (lf 1107982276363206692) (lf 103915728511117) (lf 103915728511117)) (lf 121510330671253) (lf 3391797) (lf 8322285608))) (node (node (node (lf 4764803079) (lf 98964368523316) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 9076870070726705397868) (lf 135802102669479) (lf 135802102669479)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 14161436819) (lf 117656066375758) (lf 14161436819) (lf 14161436819)) (lf 1613893) (lf 130307833036972) (lf 112156629106755)) (node (node (lf 30239724199943) (lf 6789068429939049660430) (lf 30239724199943) (lf 30239724199943)) (lf 59928551661581) (lf 2023663) (lf 954873077803057168)) (node (node (lf 131403519221931) (lf 114361021808678) (lf 131403519221931) (lf 131403519221931)) (lf 65426780905495) (lf 3293509) (lf 810742499248603180))) (node (node (node (lf 1122313) (lf 900819987475267638) (lf 1122313) (lf 1122313)) (lf 3825655849) (lf 16443547845) (lf 13087014952)) (node (node (lf 14429905047) (lf 936830095480487944) (lf 14429905047) (lf 14429905047)) (lf 8412670170696942895236) (lf 7986913395) (lf 117654187327555)) (node (node (lf 57727112241161) (lf 936838892378947604) (lf 57727112241161) (lf 57727112241161)) (lf 8707854107422429315212) (lf 3227913) (lf 810742494416699432)) (node (node (lf 1450156) (lf 101166881636408) (lf 1450156) (lf 1450156)) (lf 6510288981) (lf 3539279) (lf 7896125292435443646508)))) (node (node (node (node (lf 1335431) (lf 819750798014988334) (lf 1335431) (lf 1335431)) (node (lf 134702322573461) (lf 1108015262517346412) (lf 134702322573461) (lf 134702322573461)) (lf 6510321741) (lf 3178857)) (node (node (lf 42334217707533) (lf 117653516173376) (lf 42334217707533) (lf 42334217707533)) (lf 12617924778) (lf 16040911015) (lf 900819985864613942)) (node (node (lf 1810581) (lf 891787498916200456) (lf 1810581) (lf 1810581)) (lf 57730333745221) (lf 1684411688424226870) (lf 94564442800144)) (node (node (lf 59926403915789) (lf 9076861016248450646038) (lf 59926403915789) (lf 59926403915789)) (lf 1744981) (lf 3162407) (lf 6442975272))) (node (node (node (lf 11074084997) (lf 954858786836348974) (lf 11074084997) (lf 11074084997)) (node (lf 65424767508519) (lf 114362497564742) (lf 65424767508519) (lf 65424767508519)) (lf 827459) (lf 3252619)) (node (node (lf 11745222795) (lf 963882476215320652) (lf 11745222795) (lf 11745222795)) (lf 175926223028284) (lf 16040943787) (lf 13087014976)) (node (node (lf 88255274414891845003001860) (lf 936838891842076684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 936859236700815496) (lf 16577798329) (lf 918834384642424848)) (node (node (lf 8707709976289488486564) (lf 936857585150640164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 990909030104334484) (lf 3359035) (lf 783720898397323308))) (node (node (node (lf 4764917767) (lf 918833288352202804) (lf 4764917767) (lf 4764917767)) (lf 135801968320663) (lf 7047258181) (lf 4496818192)) (node (node (lf 12147925139) (lf 116556554829908) (lf 12147925139) (lf 12147925139)) (lf 97926681115941660810297348) (lf 7449960495) (lf 116561319460942)) (node (node (lf 100617059360903) (lf 828759097989333006) (lf 100617059360903) (lf 100617059360903)) (lf 114912724082885) (lf 3195139) (lf 963882476215304208)) (node (node (lf 131403384971431) (lf 1098975077242667046) (lf 131403384971431) (lf 131403384971431)) (lf 118211661586583) (lf 3227975) (lf 7896026213243641315372))) (node (node (node (lf 4899282953) (lf 963870381587415094) (lf 4899282953) (lf 4899282953)) (lf 4362543145) (lf 1892455) (lf 94568939520044)) (node (node (lf 5972877333) (lf 738665111585325064) (lf 5972877333) (lf 5972877333)) (lf 56630151028807) (lf 1108019665060905138) (lf 8322285603)) (node (node (lf 57728185999369) (lf 96766956077076) (lf 57728185999369) (lf 57728185999369)) (lf 12322848423038629232654) (lf 3244301) (lf 94566321848360)) (node (node (lf 12148170899) (lf 1098979475960266808) (lf 12148170899) (lf 12148170899)) (lf 778333) (lf 3424599) (lf 963864884029276204)))) (node (node (node (node (lf 1089541) (lf 963865983540789294) (lf 1089541) (lf 1089541)) (node (lf 134702591025317) (lf 1044949475108126776) (lf 134702591025317) (lf 134702591025317)) (lf 14832804045) (lf 3285391)) (node (node (lf 11610988683) (lf 116554675683392) (lf 11610988683) (lf 11610988683)) (lf 4094074925) (lf 9076870068535266164902) (lf 100062001127478)) (node (node (lf 120958896734348) (lf 1044949471886901256) (lf 120958896734348) (lf 120958896734348)) (lf 12101460469257547055112) (lf 2023655) (lf 95661806960656)) (node (node (lf 11068532865973856059404) (lf 828759099465728036) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 64327135043605) (lf 3457321) (lf 109959484866600))) (node (node (node (lf 11074183301) (lf 819754092523339828) (lf 11074183301) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 127557308317784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1925349) (lf 3187075)) (node (node (lf 149534722342924) (lf 954875279510765644) (lf 149534722342924) (lf 149534722342924)) (lf 565315) (lf 8389501005) (lf 963880277192015939)) (node (node (lf 125906229436549) (lf 96766419206156) (lf 125906229436549) (lf 125906229436549)) (lf 1663051) (lf 1908921) (lf 109955995140112)) (node (node (lf 8707709976289488437388) (lf 1071971071530221604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269653250196) (lf 3408193) (lf 783720901484331052))) (node (node (node (lf 11208302727) (lf 954862083492184116) (lf 11208302727) (lf 11208302727)) (lf 1107986675685179542) (lf 7852564549) (lf 6442999824)) (node (node (lf 14295670933) (lf 74775045799944) (lf 14295670933) (lf 14295670933)) (lf 112713432342661) (lf 16040911023) (lf 13087014990)) (node (node (lf 1035923583015338118) (lf 936849887092736014) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 121510062301381) (lf 3416479) (lf 117653516173328)) (node (node (lf 1071953480082866342) (lf 936856485773213734) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 135254360244374) (lf 3457353) (lf 918828887084367916))) (node (node (node (lf 109960357789828) (lf 963870384137617462) (lf 109960357789828) (lf 109960357789828)) (lf 499763) (lf 7047274535) (lf 95663954616366)) (node (node (lf 5972860937) (lf 828759097586679816) (lf 5972860937) (lf 5972860937)) (lf 118210990497927) (lf 68727329169461) (lf 100059182333968)) (node (node (lf 1400875) (lf 1098992668220751892) (lf 1400875) (lf 1400875)) (lf 100949364644899552838074382) (lf 3375377) (lf 95665833492520)) (node (node (lf 8929043885775664726162) (lf 114362498285638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778323) (lf 3391835) (lf 94566322274348))))))
set_option maxRecDepth 524288 in
private def p18073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b418240638c8a17c2023c8f50f36266c02685170f36266c23f82ef0592011c4dc88f50bba25bc4dd898507ae26f44da857100c526f628b8ac10ae3186c300857102422be44aa479b85de2bfc4dc8b0d11e90be615f845715f50bbe02383c1137223d428b84a1136e0cec160847d009e0bec2ed86010c362d1c07f89c112de2bb45608451136a0b1c02082ee80c7010428b84a71606114422a89bd13820ecc1788a9b1641011e4dc88f50a2e2bfc59b8047138611ec03180c705f201ac2fa8a9f133608cc093804d02a616742dd861d15490be628b8047138626e425089b706760f0c3cd406391ea2c2c4dc4047966e2bfc47a82510bba25bc54f804700d601a403189b71336255417c8af88bbb26e407f88f4875f032c20843ab875e0eaa16bc2bf05ad15ce09381528927049c23f8b2485f3049c28b847d058215cc2b885bb0c02177430e859b05f205440e08b03137a136c4df849316252be6089893715f22d3605e807882c701a4095825702c52d2e0e881d312aa12044df4b0d8bea2c32552cac1094e26d422a89c104422a922fac12b0be9012e026804b0256266a025c04d0096266c4c285f5849a17d25a4c06715092d1e22a8aec962f126c58b4b4589661042541c06d15050bbe1d982ee9687122c2564b3f967e26d25a0c45f073e140a59fc03900f916de32785b7051d2cde4c289bb963223d228bc9bb0a2e14fc59b41cf839e0a5a59ec2a7052d02c61b980b109012cde4d88aff00ba2cdc4c24aff93622bfc47a448189020dcc56e4b3b8896138259cc12b0be92cc6293825e8a2f145c47a89bb0a7e0efe59889b087770eec20583be966f03f44dc4b3581ee2cba599c2c705dd2cc64dc8101165f25bc181c03500f502c605883030bad2cb621f84e09657103c1ed4b29806601ea593c29303b92c9611a81528437086c1088296955f07445574b23838202ea590c35d08212c7e28c844e963b013c24245178a2e26ea58dc12b02c1156e2ad85ce8a2f26e40818516963303ec4dc4b17849e058258ac2bf004e0b5a589c4b109c1145e29f89b08a2b063c14b44398a2e10e428a4b11804e2c02587c49107592c3607d8984890b0b0424283c305f506be0e98aae82ab049c0f681c102aa08f429a89c2834b06bc0d28296961703fc4b74b0994fa1752583c6010b360554582c1c103d92c0e22984a696030afc22f839b05ad2bfe08189b895fb0e2c1ee4afb873a0b5a308c2c70c212be60128021126d2bde24283cf05f52bd63008570860718dc2be423185920c0a116c231052208b22fac06d0be9184e21d85130c26190431a4af395e6213c15187c295e70a7414c829b0f9d02ae019807b002602aa268c12900760502267c4d1087e133a578c543083a025c55e84c5033e2bbe32485a58c5216922d3c5c90b4d2bb623e84a6829311cc0a443ab87561042575ca43147e138c5204ae9818e0382573c0df04552b965048a0b09c6281a0b1c49b02c518f605d8189011206f22dac63d0b692b8e1c684f68c6319043184ae1825a062400e4adf802e113a56ec2c105f12b6e160805905f52b660fa829695af04ac24b844e95ab165c2b54ad3892e017c0af4ad18b2e185a1d0c3a1159f191c2f9c63d0be5296e2a18a5a959b049453d81388c870ab4159455f8c86157c302842e95970a742a342d5857e0b522e9c63f0ba504d609281348a8f150c2a34ac980ba01f2563c5430542151a562c4e11587061c14b4ac188ae0c5c2534abf883e0b6c1b44aa7855a2a9a55ec2a3098a152a55dc29d0832109455cc431056e2ade305860d0b8910ae20a83ed08552ad620e84bf14b50216094803708e2087c0a34083810a0024041455980ba020a2abc0070ab2155a559c4b506950c1e03583068b13181c1ecc63d0b110c1e16483d909320c1a558c45902690eb6095824d02c10ea61d483ad08212abe095849102bd2ab60fe82969557107c1b64aa980820382553c29d056d2a960208aa387660382550c2a9052d2a7e06380f0953b0e2c2084a9b88d60d941784a999532129a2adc55b0c652a662c88618952f18042e745918c82164254ac3271527123c182459581920a5a2aec55d0b2907360e682968bf7187c2fd430585920c12548c495093a077a2a2c5430a892a3e24d8550951b126c0b04a8b8256058a2f4c5e90c9e180a544c0dd01b20072543c41f076d2a1616483068bef17dc2184a83859212741834a8189a612f427345778c6e15da53fc64f0bd129f632085cc8beb12740b045eb8c9e17d22b1c5630bd5168e32285a28bef296430245618ac217da53dc5cf0c02164a53cc5cd0c82186253bc4b1099916c62d8863d0c8d29d60c381de94e7139c313c5630c4d29c6096812f052d29be0c381ba94bf0aac52f45858c420aca2b2c5650b0929b62df85af8c8a16ba535c2cb059a1042534c38907a9299e260819e94cb07d4531c187054a0a5a52bc0d30211188652c85be8ad3150c15184c109ce188431185690abe17a4321854b07ee295a530c1ed0375203e15682ab101d297e0f982428c2311bc17745978c7e165a2e3c2b30acf159c2e345ad8ace16b22aac5550c2210ea2d4c64f0b5129761c583b894b7139c2a5862314b319143214a5787f60dea52ac43b0c2e18fc30842bb884e10c215cc2bb04fa0ae221ac4db09d110ce21a83f70865294e13682ab0571) (ReplayFast.packedGroup 6 0x5d44f38a25142e271c10c806d00d2019451e899712d203cc04384811302175410e85750282064c04c42198432177421e8147028a083c21b449d80da12742ee8219835208640a0455d952a2922176c32305d911de0a38145043210de0d18296810b00a44978085138e05d40b38171149a279c51283ad132e0736014892f035703ec5254085805224bc0e68a25010a279c0b781aa839b00a449781770357285c52681ab05f1021650b808503560514268843d087e083c2ee81cd0026064414b40858432021217cc467028906fe2e8855d026d00a60148a1683630e7416b4127806e1732042c1b1028101fe24884671636057c0a38a65028900b62398146805324dc5248a4b005a279c02f807f146a11dc4c08127129a00a40df8969086e293c0428a3d0902175453e839d05f20b5c526845109220ccc256407f80720cbc03f4127805a279c02f8b28818b11cc0a2408594920ca4041402d805a293431f808280a303dc525402d949611dc4c0802d02d2271c01b85cd01ee265a016c47f149624dc0df896900a211dc4c0802d138e00dc0428a2502a628d423981450356253404380290b9a265c0628126810b06fc4b48477130224dc01689c708fe01440428a5108aa129c30b85970c9d00b6016845912de1914092496f88fe2a624aac037028124de18480828c9f2c140a84477806a11dc2e6899688ef038c09181bf80b601ec23b89e7010606fc01b89c702d2293431fc333149111de02d81d10c6d084e01b807a837f016c5258477130206fc526821313ce193c51a802f073a17f40058037138e1184041805b06120cac16b863f1479193e01c833100fd19160c981ee837f06fc52584771302054c51a805b0bad11de02d8302837f11dc23f81bf13cd18fe31f85ca8c83006c070437188fe05bc0a8436b86d610341b8463f891201642cb8b2302a118360ed860c8aa710bc2a986048c73044c116418f831e113a1d9c3b305e1022e25b808b032118ce24a8a848c3f115c253461588be0b5a2ccc1f701a1155e30f899e8927103c1b4443780be1852093c127046a124c0b680b30b3210dc2ab461187661842314c347012115ee2ba857a8c3f26a40b689988c2b074c306c49702bd182e2a18ab48c030a8c57845ff8546299a2fec05b00f5095e0348256824b049455845ed8a862af22a6c5430a9904e60928138826f049409b42d3857e0b4a16cc2bf05b1176e1328a5e85f70b0417d4151824e05422a4c5430a91152e2a1854a8b930c5c2ed45878b92161a2f2c60d0c15178e30685ec8b7718342f2458d8c1a16322bcc5bb0af1178631485e28bbf18a42ef459f8c52167a2c1c6290b05154e3228552851f191414745cf8c8a1782204c64f081116ce32785b28b73187c31c45758c8215d2003c63f000d10ee30a843a881317f420445538bfe1022147c5b9051d001e2a9800684631254118448180a6120228bc05d16510efe1898b1c829304a40a442cb85962aca0c8c12d0321057e095815e82bb04ac0ae434b85960d2a0a3c129028d050e0948142828b04a40a2415b8256056a175c2c705d50bc616382f083ff04bc0ff4395859a0e520a0c12902810bb616382ec809701a402543ad80d22c3a109c065155d055614a825a808f011c4db815512de014c1d64047808e25bc02e82130bea0efa109c96f04260eb60908954842725bc18389c31336145c1d689a502da26c40238985064a26d44dc830900ba0144597851708ae176c1ce89bd0b9e08cc300827b0c66080449b8213138213bc28149bd8a2e11fc09385db160e173a1d6c517008e261419289b513720c244cd847f12de01741d68b2e930b020c0234153862e0eb2059c47f024e02cc0a941bf80be04ac0e8815e837306e414981be92df26e4023896f00be2cd44c2496f930a011c4cd805502aa018459a89b885f30c5c17c45db805e0be22cdc495060905560238517094205544c2805d010601ec01c83348ae300d42e641559372269428b89b708fa0b0418883c505f6176c300859b01fa26c40aa8570926f07b453181ee8b9b017403d45718a2e26dc023899b00be15c4184830d167d15c64cd85710b99058602f812b15a6125c0eb81608b9b011c4dd896e84af031c12b4571808e266c02f8517137a15c42ea86410b9a26e4594893700520be44da85d7807201ea2b8c0470ae2270c02f8517136e11f416082fb15ee0f044c2824d0bad26f64d88101137115c602f85708b3b16ec2ce449382da124a4ddc05f0605095e12b80f091eb00d4564479b868e0db20b0c16104920a5a31bc07b0be3002c05d45d7808e15f6078800d00f50eb60178ac114f20be2059cad1094d012e09582571519011e28b88f5008e05dc4d880b3009e012c4db40b38a2e23d4023816f133605dc4d880b30bea17c2059c51711ea011c0b7899b025605dc4d889a5136e0b0423e83150f360f0417d85d70c6e15f44dc80fb130a093403483ad02b6125c0e081d1137e25541b9807301651e6e28b88f5136e0c54023816f133604ac0bb89b1134a2cdc126806902c2056c24b81d1169626fc4aa85d706e618dc2be89a50a2e23d4023816f133601a40958177136209340ad81d112aa070407880cd0166073405e8119126d17c658c8984849f04ac127849b02b91776095816102be09240e6457182562c5a023c8f50a2e011c18e89b885df)) (q (ReplayFast.packedGroup 6 0x1536151854c94cf16145634a3d842e28f21d9c46f0765031602180c48293010c0a44a5f882e10c2528c0dd023d27060fa80df1381293e2b38aa6949b0a6c1584a4b81be14341dc444783ee111a524c26b057116b61f48432888f077c0f08089088d0bae15282eb04510d9602083ab0b590d7628f8b1e848f0d741b28410848b091c1428244947b03241244371809a0dc21d9c041076528d6018846105ad289602e8a9e8bef118401885f6942f006456f45f785aa29ec09a45778bee152a2b7c49509c1156e2ad8b408137026c2bb856e93cf01a4126815a938f125458949c38a420f6a4e0c279045526fe16382c9067126f623d84a68ba3174403c49b988d611a41da49b78a4e03bc1ee49b5855608fc2dac2b50b6a17024d8c4b508212696096812b03b9266e07480ed0039265e1c583b6930b105c2f9498180e6030a4b7c5870c1d0686053811e833b0684140819c92d30e141b5494d9462247c1878a38926f023420845ed894215022afc4170abe17b2497c1810c01191e032815a874b0e94323421f8392087c1bd464f883a152a322c4f300a118fe034815a828711b40a1461f8266066c146820a8c2b16a40e4454d898a10742a64611883a17b22f9c34106a90e962f983a482af055c12c460d854213fc2a445dd897a06f22ddc2f307b516c60fa822a8b5b11ac599456d8b0a15222b5c2b30abb18842a544f1881e0db224ec15106a10bbe15082ef0a91120e24b815c8903059c4e9447786820dea223c06500390bbe2d8820c85d70a540db422583e616da10fc5ad0bdd05462dd864a824b19242f08354810b12240a84051819207fa014c051005101fe14785ab039101b6033859a80930e7c30a403b80ca1832014c029125e01b44f380850076059c112803f138d00ee03f8029125e25a4024803b146a009c10f807915ea186c17781250c3e2932092c029125e25a4024807f007628d4013821f00f204942b68a7d05d50bbe092807f005224bc4b48049007628d4013821f00f215b453e806d13ce11fc52682eb805224bc013853d14962c04528412580da279c09282eb091211fc51e8a4d00d61572175c07f005224bc4b48049007628d4013821f00f215ac2cb806d13ce05445828a16859711fc5604125824a289210fc029125e25a405e821e80ff00a4497803b00fe28d2112c08500da279c014892f02ce05ac0b789c7144a120c526403b8076087e240894c80770214020806d13ce25a4014892f007629340b7847f043e1844528845514960c7424e421f80da279c014892f0076293423f896902de0c2410c856b0b2e01242b98af50c36089410f8a24846b111c59d422580da279c23f8029125e05bc0428041046a265c25380c708b211544e38a51044a2a8a10fc06d13ce00a449789690076293423f816f04322bd430d821f094d00ee01d832d149100ee2328b430075087e228845908aa271c5288043043d094e239863e849313c40ff41e982be299458d41cd807e11c4112814680db01b450b41af807a0baa0a0c47300860bc2046c08d059501b60a0806c834b12dc0c841418076074c24b8b2d0076074c24b815f00120574014892f028229340bb8175144a271c1248476828300a4497853f144a05c44e38145028e06a40d18ad880db00ec014892f00da29340d78069028104964cb802901f224ba036c03b092e25a4014892f00da0494184831505de28f2092c03b03a6125c014892f043225340e6899700d22a2c12981a503d501b601d81d3092e01b44e3815f02ba0024270843f096e05140a381a915b101b62b68591005224bc0128125032600ec0e981e88077014401d896880a30734090899680770144526806d138e11642ee8481129a293c23c803b005224bc24ec5d1043300840248b4c80db292c0e68997005224bc527803b0432279c02685dd09022534036864e843324dc0e68997005224bc0348a170c8a28d40218219093924de0e68997005224bc49b80490c9d24de0e689970bba00a44978481129a008401d8079017a193e09089688c8b2bd430d8a4f00a2293423c803b1581087e10f81468c7f010c59945dd80a22934014892f063a292a2e8caf50c36129a24ec103144902160428980890300a449781130901123e53e861915810bb623282ec8907119c21bc21d028d06ae0358a9280db120c01080bd00d902c61a284ba813307d412e4051805224bc29f805080db070c03c8ad502a100ee527803b00d901fe18c8a4a807700ec5268029125e01fc4f38167138e00fc2404085805210dc497407f805224bc0a08029125e0eb4028ca250206292a01dc009005224bc0b7817702ea279c5128a17138e010c01f803b146a26044a6831b00fe28f40278051132e09340ad81c103a225a404380bd016101fe014892f02ee28940b789e70bea03cc4cb406d949e00a44978085129a01fc03689c7013229340b78177062a279c5128a17093a28f204cc06d138e119c5258309005224bc1898a3d091e12b2036c029125e0c240ba8167149a279c04c8a3d00da2a4a04cc029125e0c4c525407f805224bc04c8a4d00fe271c0b3817113ce28941d681418356265a03fc029125e119c0a38141132e01fc4f3816b0ba2289203fc06900fd1746014892f043a12064c0843781fe292a0a0c029125e03e40798a25043a260204cc029125e01cc010816f02ee) (ReplayFast.packedGroup 6 0x1a86114822b007e0512311c1ef09420a7456384c109ca27cc3118a59156209dc57c4677853a13e428386770982151c25d864d089e159c3508b0d85560ada33bc6770cf6113a583c54f03ea096c0eb8b3c958f1dd413b807313da0ccc47f4a49802201ea4dec41b14b51636084858d0b8918e613687d889770a9c53844b389a606b414e84cf0706182c3f884c103de28221b1c4c10fe106b658681ad054a12cc26484c70cde154453885330a3e0d741638a6b06c60182259cb1f053a061c56382a50aa2299453885330a3e14641ae8a170d4226fc155806f056e07a42e181e50b060eae05680c0835b2c3425d81ad087a11ac231866f070601820d6cb0d0976132c22284b30cde061c2a88a650a5e14cc1c18061160e0eac11681ad160906ce15280df0842047c0d9822c8977061c15284bb027a06f428586388cdf14842a844bb961a061c1528a6514e219bc2a885330a3e148425d835c8cdf0a7435086d10cde193c3108a48897712ec20789bd160f0e0c0308b0705e12c8e0fb801c963f04f4255850b08e92c365868b1909922c7258cc42316312c760c382a5084602a453181bd042a047a58cc4dd09be29ac5874b0d89ba137c2a78b0c962f11a42318540961b134c5868b1709562c3a58bcb0f1623142c2a04b0f854a298c53881f9089d2c3614e860b0da12c2e211811e960f01840048039150a0cea2b2c5650b892c160ef8aff03c12ad61a2834703210ede55a83b6831f29c40c78296920f0ab44834b03815601c257fc0651635282e03980c0931f104c2a549078556205231ec1f9052d06de15281b6837329ac57041278c7a049c033833a82c31734091412780b618f201ec03d05e102ae05581b90fce13041538127099e1f9c15184c10a7614d4558889f08362a8452d412784f21e5c0f7886b00e614d429f8907005228542a8816113aa05a411e89ab024e263a0dcc0ab03720a9413c879710d601cc581882103da053429a8a0b084602a42a8811f0906036c57f88f896071e5c03986b30d6e098c531853b0a6a07e410888990aa212c426f844f099222441a08891083a12f426984b109ce132c311862508d6173c52c83d907760d442a2889f073e0e6c08641b9815609e43cb886b00e62c140f68821029a2c0c25f81b911212c163cb80730d15282e44c838309b624044e781611415018619e833500c22a12581c90713aa248602f815a8d17061c152868b14c622441c1820f097e24840de803315ff173403d8ad380b6048a055c0ab097a098c15c85c30c4e2b4a4c0c2a5097a152c20d841d082622f406f8981023d2bee4c082a5023e08445314981812602a44c087a09497062c27041b7836e083c14b40ab84c6292c0f7853b053a0ae42df8a5901560a9c5588af900e6108c15c85c107b2170c2c180c1018602b4049811f0246034c071810495f31e9c3ba8af7883613042a540ab8c9e1fc43d084c100e6152c4838413083602ac15388bd15e3037c08f4a4b84f20a7413182b90b7e170c52c8583149607b457681b9854a108c054811f043a06e2576c2b90b86167c2c18ad50f4221cc4168073029a05e409881b90126030a56ac2b90b7e2964564c29d0c9d292e327868b0af1202626f844e8af3061c15287a100e6030c04985788d17061c15280a90af3298c125c20f037901c61258865109a01c42bc8809097a213455385c30c4e2b5230ec0970be515e625e8865053a2bc442a85790a42148c430884305560adc2df85c114b20f642a58547083613e442f82db0776034c13680e5020a01cc3c2457990ca1a2c25e829d0c3a15e423184cd09ba1542345caf110aa12f414e868b0d1e131c264835d0c3a152c2a385790826106c27c84a910be113c16d838d076918763248627159115e62a384f90a8107362628a4a8307025c05f4071909a0a740e68809154e16fc52c864f10aa2bdc42681cd00e22022058c18b016101c614e8aa70b7e296432785c30c4e160c2de85a903260ab4184885b09b602bc21a84e7039202fc06081cb08a6060c039807108fe027425385790c390736426829d15e221540e687cd09822bb457bc4230f9a1304426829d0a96151c20d84f910be0b6c1dd83b5081e044c1b741cd95e221540c38423055202a414b81bd023e00fc0a381cd0192110423381ff0a461502578c29d097e193c576c6490c9a189c2b382b70556210c2918ac88497092c432458585561612125c263109a0ae42e1862704962b7e25e8ad295ab139c26d885a95a714d4564424b909a098c15c85c30c4e14d412587cd09822b262738aa189a61542125c84d049614d414e8263057216fc52c864f10aa17041ec85c30b3e09ec131878503da01cc21182a90152047c0dd81b901a60a54098810502f2038c0a582608497213413182b90b86160c0c3824b04f506ee15480a90375092e3c28073018202b4091824b15412b1e26e80b08c030a7430886010c9a0a1c55ec567056d2ad6207836695670a9406f80a9023d193e25f864e9563037c5524aaf89a6071223ac2dd08e92a9616d83ba954709dc15c4159889e14940ac825a95370a540de4a93854a061c531821503792a360dc81bd1517061c0f645258a3a14942274a4b812e067a4e0c50d138126f62108a4a859711544de41b182da0b2a017c02f0361021602c80848c1b106c3064a7b86322c42024c02f0091))) (q (q (ReplayFast.packedGroup 6 0x5720afc8f302d223e2055c3910a36141c27b403b807602ac0af80ab007607440e98123027b012c2a840ab8076061c12c81dd14ea07a40bd86b30d6e087415280b9151e02ac58784bb036e0c144438385027a118c23584b3036a00cc4a684a50f2d09660bd803b0f2e07a435b821d015601cc44384a5049e07545878123070a156448f84630d15093e29a855083d305ec01d84a310d612ec3cb86b30d6e01cc13781e909a62c3c439857902262a4c2c584bd14e507a625d818703ca154405c80b7096614bc06d893e82bf061c5478a6503d22bfc248406583ea096201dc06502be093c0ad824d007615420afc17b03da019441085550326080413c886b00e614040ae847502bd15560bd879685a30b44517450180e6057424dc05d15a5057e0a6815d13320c0c041807b12e20c2400f80391396118409c8593152e00bc4e8415d829a23e2032c1ed02f6155431b815d02be0194248c0690245057e0fa86b702be126c280825c82bb20843cb815d0c8e124433b88ea8aab05ec4ad886b03ea096435b855492b705ec41081ed12421e5a475c8eb12b6255a31bc05f0c6d256e0bb895c891b12342a8493f854a08b4115813b164524860a686f784de272231bc2a506062ca403d813b044e0a540da462f88422aca01dc03b02450e561ca84108afb085414b455581d6140607382a50a022b8414b4501854a04ec06d822680b7016c31b44a383ea148c12d421d82f6229a107c05d0af9078e49f8903017a256a0c2c309094d058e069810501c6058a0bdc1e3043a083c41e82ad0f5e09dc15c85bd0b8616a42cf81ed107a1ebc03986fb0dee080413c8b1f02f205ec251845902b614d429d89d90aa2275c27784d30a02071431781850aa9083e0f1821d0f5e09dc15c85c30c4e160c0c38073054a298c10780c301262b7c0de421d83c61ebc13b82b900e608740f186fd0df2299444082ab0b820f642e185830b7a16cc13b807314c612ec0f8857910e60304056812301c6090c2888b0f0aa115e606980db020a12cc5a0421d8f5e09dc0f688ff15da2c7c49089c883c7078c131821d053a0ae42df85c314b2160c32782a514c6084449b857915f612f44c741e3843a078c326856715ce0ae20f1c21d03c62b9e5328b3483c708040388083043a0a7415c85c107b22b9c03981e3070e242a0f1c2a514e22c740f184c9163215425a0c0e3024508761008071010607b410e82770f3a01d459fc3851201087610e8b3d84f22bb60fa85230aa2097412d849701d607a210ec2b90b820f642df8a59040201c404181ed053a150c4838b3d043a05fc573807311b60a3c29f853502b6241448488f9047612944374ae7854a2b9c3ce893708462acc03a80d30f4e26061f8810c843b07b415c85c30b0616fc52c829d043a2604576421d854a24dc054821d036929a61f28a688a4f149c077825c95e310845784b3d810623fc59dc07300ea1e7259bc26d05692cd613b826d0f192cce2df8aa6963f2c7c4404b2f853a15221d5c52d0aa106661d5819895370a9454d8226961f137c26e8b0e965b024c04b811f08462312592c5cf0be52a3e26f8a8f03bd120e535844f0966137c0f2415b8906056c2a844d7830a135c0e44b1f8f5e053441e4b1789a614442a84447852a111a585c40b081e0dba583c12f16452b9e32787a0958f0d3c50d4ab583160a5a525c2a5027a142c1144a178aca03024dfc4c10302066a49bc0a9161521ce09e850b045919de05788988c3b128427444bb83ee298a259c0b90ced064630881510321068606d81a088eb04ec03d43ab8262089a1adc06501750bae277804885bb046c05489368377035c06d801c835b0a9c5734191883a131430e4071835a2c0c03884b3037607ac2a8852f0a6612ec291815b053a241c15b85bf14b2193c439842305ba0a9c11480c50d420a5c21f846d03222ad4050836e85bb29ac28c851f0a4207dc175822d05ba104406f839485bb147c290834506ba0b7423a835900c10bae0fb8291018a08541dd8395082201841ad811e83771544297853303da06ea0b1c3ab0245056e0b1815b00ca048a0ddc5510a460a9414e8907056e16fc52c864f14e20a742918907056e16fc52c85190a3e057443981e305d606ec09d813d03160d7450b807b137d078e25e84c9098e078a2adc43d165912ce0388b03035a153c269829d149607ac5838907056e170c313855b0942139424184c10f7a1f6425987748ab70a7448382b70b7e29642ad85409497153c269829d160e241c15b85bf0b862964313864f162e128425484e5097a292a439c873105a12cc3d04a4b83da2b1c52581ba958f2b1c5764b17853a134c48382b70b7a29fc2df8a590a8213e4286854907f60fdc20d883511922c46057837a960f07d412e825b160b125c57cc06902bd2b1e13688728967053413589c8835b12cc0388b03035a15420f1c54b06ba104c53541ad8a46147c299852f0cde06b40f781e28cef02dc00e41e383c62c1414a8293045608a401f80c50ced078e05c81e3024519de542807b0671078e0f081e3052a0a4c12b822a8c470cec1b083388ab713e4286855a89ef07e427b455b8a8e1524260841b0ff512ce0388b0309ba06b42a784b3162e1332259c0711606153c25984ab162101262ad8048896701c4581854f0966137426f84d3035a2c1c33b86230a81) (ReplayFast.packedGroup 6 0x1e343c282650f2d095612a84f284a70aac129400b80160e3a279c0cd09e607fa323c1330f2d190615489368c73108415480a514a1187616f836e8bff0c0c01a801501c1083614c820c8bb7183446445b5853a152a28dc51b07220f6a2d5c00b0c81080e2d1828f0406066a1b1c363118a130c3ff4363897e0d8a129c26504a5145620f836f0a2a0db205dc01b002a02ea2b6c52115f9153629185508a2b0b6c1c2424384d2090a201c1c9043e16ac201828e844b0abc112450b89ea0e4c0ff450983e609944da44e589fe106c06a82ee899b0a84327446d86fe1b72233c2470769111e05784db06f50e3e00480ba871b0e3c1c681fe811f076404741c582960712202c467028d072e0fe850515c5071e0e58287038d09ae032840f157d099e1c2804684a716d42ed423b8a1214140b142398aa208b62a084d30c39077e15582b48087267c0a189f2805b010c01641d183a2210c138886a83a3099c135884c839b003400a807a835b142422741a5859a0b1c1da41999282242c05e895e831f0a6c0cd4183927607444ab416389ba20220acc29b033d055e4b28947017a247202fc22b007e08a201dc05f007607ba09fc18d014218a2083c3eb1145017e02f8279054e017c131803b027e1ffc44088a70a9a294c2e185c10b060f64083413f80be08040d2805f04022c0c0418b3e820f058c59680c280cb0b6c543405f820e00ec153805f03ea145403286f90dfa056409f406580be041c0fa82a7007604fc27c829702fe019433d81cd0b1501960fa813f00ca055a09fc06503ea01c4153822b01b6035c09f84430d41055e153851502b1019609589a50242019209fc01d031a0a5a038c0eb02ad017e083803b00e21ffc44088a7055609b452685bd0b8616cc2c1805f03e20a540c181dd0246052c071823e80bf01c44538881055600ec3ff826d149a17041ec85bf0b462384471829b0dfa1be41538107052e05fc0c6828f033224ec59680d301b6035c259801d12ae02f447f810500be08e44e44071820e00ec100818f025e0a540fc81f7035a077c11d8a8f00e208b426e86010b1604fa116c03b052a041c2a881e10a6608b41c284cf15c908ee01d8107035a077c14e829503e210143ec823b03ba052c5a089b483bf07dc0fc8295025e1f9c35b8a8f03be137409fc44f027e12cc09181dd00d22c6a0efc29503c208b40c8c191113106b60fc8295025e041c01d81ad03be2a3c2aa84dd0a16139422741ad842e1f9c35b84c1035a25e44f98101142106b610b812f054e133c234842302f629dc223811e831f0a9c083803b04021454266818f035a08ac11480db01ae045c089812908da01c45358253034212cc4b4838702b9063e01d8107054e13e40ef829702fe07342c5855509be142c283818e8aab14bc2a841df89f214340ef44cd90d61f9c26082a7099a15542b644cd8fce13041538515099a15b64f9826f0f2d133623484cc830700ec3ff8107015a060c116c1f7025e0d340bd858b096504fe06d813f04591396300858a847707dc097867b0966036c1168037047506460c888908477101411d88fe83bf1f9c20287d90ff60aac14e841b0ad904b6096812b03bd089e31384e4828b089c238814488db11b4266415983ea142c28381588b6f0e2c20f82db0769111622284cc8b4303ac073801c8af3125c58d4501883e2a720d2c54d16062cea047c08f034908ee039877482bb24044ac80bd1279041e083827902b9060e0c188c48343126c03e417b88460a9c0d0415d82b600ec15381e702ba1ffc41e87af163e2204039850111f20c0c5948b2d1271057601d810703ce056c13182010a862c0c041857902f60a7448382b10b7a16fc2d1815d03022cec47c88db0b6e14d429f8909120a08ec4df81690f19057604187d90eea2cec0ae417b82f621aa2bcc2630f7a20843be88250546241c15885c30c4e093c26984c1094a139227bc3031652047a0bdc17b0f2d101631c87e687e30a6c15b4107807613dc0f581070ffe229c0c082ad05360adc2de85a907e2148c251855102962aba1f8c15b110209b458f89c8820f0a9c08381b783ea148c25182970aa2125c25b84e0820f13dc083803b03d6130415181810a860a9c0ad83f115e215e40db80930a9617fc1fe85a10b462ccc20243f182b613dc083803b03d613041518201036e152c20d889f10f601c4553826d115e170c4e480750b06189c06081c309cd06de3268567154e06dc3cb410780760a9c10087e7053a01c455387eb0b7e170c2e0807514b2160c1ec80c30182193c04980ad0fe22bc409184230ff6038c08f83f101a6041a31bc3d9021113de01d87bd107a130415182a704022084038882500ea18dc27b85231382154441a84d3137918de01d87bd05460a9c2df85c314b2160c2a580c30836024c57888348b1729ac21186d08af314340d645598a1a10842ac4471844e11c41154199854e024c08981988ab3037c52e4555845211b4350454d80e61eba27bc907166e2052248c07302091236291825c880b07c40fa85b7055e21aa1eac42914fe17ac1bd840507a9120631082b688eb107c1b3446387b2041a0e6c2a30a9a2bbc0e6430581de048a12cc17313a50876245848c83d302bc05f415f82be26a4240890482bf057c0b78175133106e607580e70371074605e88fe836f2484435417b80e6)) (q (ReplayFast.packedGroup 6 0x106415d479f854a2b6238cc0ad0a091b3609581290d991c3e0d686ff8842123c52e4473967220d221bc473086d18861c589b68bdf003400480f08b430a8c310854a889b113449e45098846168203ec31900f90046006801085b309e416c40b1898e02c2101c29f0405094e14c825288270a6428443bd88321e6420c83bd0c1e159c15c8a5304e61e3c24b8786877b10643d184150f5219c420984330b5a0fcc3d6879f0ada0e2c076806508220d1c247421f855a0fdc1fd837b043e17bc1408abc84cb0ef4217420d84ca07cc10646fd8832157221dc4fd09f610ea37cc26305711bd615688e283ab15440ea81228d8309942c2c29d0b0a1522142c6c1050a1392378c419165d1ba620c842e8dcb106447146df87de171a36dc41909011b5e151893e8da30cbc1dd46cd933e23fc0b389c88567192432685a50ace056414382b28d8f07cc27246c18d6e183235dc07513011ade32685670615090e0f982428d5f24ec38784bf0e311a3e060896f0861078601d8750825b078409684b28d1710a417a837c8cc325bc060465187d210ba2b2c4250b8d14ae1c980e907b9004600d8015002114a62958529089d157614e855d056d08662b280c281370c8c2a04087810e02f404d8218892f09e429184a305b2154424b8af903ae0a9c56c45e18962125422745c7882a10ba2d0c2df014e0da2008c0110f79162e0088b068ac7004437c455780221bfa0ddc011037506b600881ac8a4b00442d041638022058a11dc011047512ce00884b286bb00441ae44af80221492256c0111335123e0088a88891b0044570446380222b5a227c011089d0076008801c874b106c1d2445f88be130425f87c488bf215c26187ce826b009409a42cb86e22b44165444388861e9c1f487a488870fbc1f287aa83f307e4221445d9482251c1a78a2e8887227c1f288a285ef09c415c401180220bda185c299061509662ab844302ca0962226c1971411112620d838901aa0e92221c9c902d227c218ac42708590af646d843280232534008844d08860c542658383057a1b0436386bb085712fc52043e785320f8e13981de879b10b42f08608877b2adc15a439f8ac618242164381815e11da18ac42314d50c3620f83bc861709cc15a42ef85de193414285c685ef1adc17b82990cc10bde33086b704e61adc15c85bf14b21bf4327858a85b307d424642c9853a2c32163c60514b2183215ec2c9058e1a3a00cc45d1401004600883090892110c16482c7003212b415e42cd8d16192a15ec31506260c7418c8a2a834b00c416c401985920b1c0d28019061a14e44934019834a0064164830b062e14e448c41a58032113422182c9057a0f04166830b07ce0f8c0d286d109961bf425f891a859b0b2448b82bd059a0bd417b81a50dad0bde1848381091d0b364958019073e0b1c164830d124e0af448b82f50a6624b41e783cd0dbe10ac2318606857b0064164887b122e24ac22f86cd059a1bc437283990db6109c17b86f1082a194416382c9061a249c46e88df057a14cc215892d0c06181435786f509de184c2048a59053a12bc2a542cd85920b341ed887b058e0b241868533124d1b36221887b058e0b241868927089a0b340d284cb12521ba4366487b8032113422182c9061621ec1f181a509961b3448d487b85920064185831712320b34374c53307b50f8e43d86f107c61ba2366c6cd097e1bd200cc309058e244c1c28018891f247416482c7145e0c3c51b401980320b24163891100fb0c2c48a40198632123a008c3090032004403e494d85920b344e141a5883e0692347c33700322922330c66100761a3a360c3e90d81123e16482c70626289a22eca13079e2632088c2a3098210642a5402b88ba00aa087c48f160100ae015894c800f043c0888006886f00fc21b495989de01224abc45706362c524a6c34f05a924fe25f85769277130c260875a894f0854028420588fe129a024c2050091124e20f8493077924e615184c10aed0b6623082d8926f0a945318ab509c124862448ada921327dc1cd89e891f7059447d490787de22c2482c40f081a0ed2481c41f07690b6656682d891f30a642608a6684970a9414a824a91d726e45a284ca91c70a74260855d07e1238615d88db89ce189c30448c98d1617121d2c60d09fe0e92462c5670571128e13c84a2917f14345584885854e270230fc29f0c3d15de20c857691030fcc1f7888490f70f9c1f686e488df11bc178467b87e619ea41ac04b07b50ee6207840d077120562198809956e0ae23d1c419082e1e8a3f8c2a715e10c5618a8a33061e28ea186c31512260c3448b4315862a0c6c51447d987de1d121cac419082a22820fcc3ef07d222720fbc1f703f20e523dec2a7160e08ac114812903750d9e21183668efb2b1c5104775946e28fc18a891c82eb1dd43be816902ea23f23bec8f702de26723bac9c5124e059c4f2416d82da27244e9817711f105b63ba890502da23fa3bac16f02d627c23a7c419082e224a37fc2a70df329c459182968c43188415c4481853a120459746b38832105c20a88be8d4309dc13686fe81e7263448180f312ed1a2e2f284328cf70fbc3a7467785360a7438c431f87e601d418f4505942e0ae2279c42507a113463da82a3104506b628281ac871f0e3c0914143818a050c268836a871f095414b41d183a2) (ReplayFast.packedGroup 6 0x29741c589b709f21a7c0f9858505920aac0ca426b800200ec346827305121bbc1f586c30df60a8416080df00021bec320806505b62a941358679081e11d427c8093097a0acc56542bf80020afc16186cf07420f341a940df8226000435a80010df6037c156867f074e0b0624e86ce81bf000406f868d04e6034c37d82c50d9e0e9c33f82c10dde0e2c4db865f0d3e2a9c2df85af041a13e42db86c300ea1b7405785048583000416286cf074e19fc06f868d04e61bec2108289057e0b041f586c305b60f4c4828345068e06b404083d1060228644c98531078e28b21e9c2db06de12f432f86dd09b602bc10f855c87a3000406f868d04e6037415f82c101020cc4035827b14310e9e00080dd01b20a2415f82c104b604fc04082ef0dde0fac36182db0246126c32f806b121e258405e894285df04a409142c580021bec25f80010df6107406f868d0d6e16d2147ca6d041900061448001051e0b12171c0a1014e0072162c3ef0dd50a3e000828908420fcc1f486c50de60e2c2b6852108221b8405a8551068e134c3698417051d0a2e4828368816b1084076812901020b8a001c4c10b41000614483e90832000432d85210aa2000c32c4005853a106417786f080030a241f4841900021ab429085510d52000e269828e80030a241f983ef07d2127400086e30d7e1b2c45f868904e60ae42e285e50f461b62000c28907e60fbc24e84190a42154426987ab051e00042df8a59165e13e41454001893a0a2455382b904c6040c00085810b0e29643168b2f09d213e42f64001800a000c00080c1018602d42bd809c851f0aec2f483d084170afc16284ff0c1a2b3c1d341958b7e0ff41d0828f0b5e2964320820b0a8e065433c439f82522bf21bfc2ab04c90a2e36486d50b6e1af2144c28b05121ae435a86ad0a4210642a884d306fe1aa2144c2890df61bcc29084330c0629fc2a884d307a21b82144c2890cbe196c290855109a6106432c837f884e0dfa144c49d073e0f4c20c829d0a860b1416184330c1e159c15b82890aa6109c36c43d38a4215441e988c909a62a9c219860314fe0f4433e43d38aa2134c20c829d0866180c302860f14fe29642b383d10b6a1b2425e84c10cea0adc15480a9055629bc34d80ef03a90e7e36786ef00761a3429084230aa20e7c373838b0ada0f6c4d8841101da12540d6834708c10f4616082c3084e0dd21c9c39301d2035c2cc43cd8126025c08f82a90cf10e8620c841d0d9d0e7e20d83a086ff0b04161839f06e90a2e1bf83d107a603940718425079a0a2c35586570d4e1ae42a18419057e0b1416082c3085e154c30485df063e1a9416d88e48517038c07283cd0516106437580e50d462214348846d84e62052145c42508da0afc160842f051618242ef84f3063e1954442865289e713cc4428699117e1a5a279c28b057e0b1416186850d060b6c27988e50aa513ce15f88e688db109434e828b0d0e109416282c1085e180c30785eb0ace13cc288846c879b109416282c1082e10bc301860f0bd6159c2798511079a1aac34e828b0d0e11b637c8098879b105c217860707b20f3423684170516024c3f8842f0c1e159c15c82770cc911b604987f10842195c34080970ce60aa408f80d3021a19a2145c29904e60b14161826505120a2c2a943cd857e0b0c20b83cc87a70f4421282c1058a0f4c2b086070b590f4635a86630d1a09cc15c85bd14fe17ac1e884290db90f4616282c105860f4c1e880e30a22048c2a880ad09a611b21e6c3cd06a50dfe1bf841b07420afc16285270746018c30285650b8f198c346452788360e842a182c505820b0c30a86810d1a0a7421285c70aa6180c30782890bd6159c29346158cc6109430a85c68cc700ec32f4615858a0b0416186030c1e17ac204856707a60a2414180e301ca03d415a82d90d290dfe16282c105861bec21285c70c0629fc2f583d307a2038c28881230aa202b4269837f0dc117861a2807a8a530f4458b83748a4f0f4c07a82b487430afc162860d09fe0e82292c29d09b6182a259c0e504a5127614e841d09390b8e1718996895f07d4293449d857e0b0c25f849d0c9d0436039827502190a0605782ad084e087c55c82bb0502185430144ad86f60fec21643ff89f2296437843af84b6048a1d2c03b0ed90d6e1ab83af155102261f7860d074a192c1ff85e50dbd00c60ed808906b5005e018801683c30784428416b82d624340b389b282d705940b588f6891f26740b889dc880b00fc2024485897e1ef2241c20705d5003e007870e88c3003c37f444f801e17821aec00f0a5106ee00781ba835b003c0d64331801e14920b1c00f02c508ee007823a84b7003c25941bf801e120a097c00f06b904ae00784ae8253003c2564081801e123a03dc00f089d0076007801c802f28d423081be801f0204331812902561e94007801700f614fc0af40818ce204ac097825b0cda1e9409586630252096429c8671001e005c36689ef133e27244fc808106620cac484830913d219ac51a805916121212338c7a50256198c094853304b119b6331827704de1a4a335c6630f4a04ac09489a3139a05944f540f781ee04044c3466781ee03fc47846638cce29c43368671054e198c13982b90b8a17943d1866a8f8b0aac47147bd883a15723d5c29d08321ea62608a5a8f4b07bc1548a708f47)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c0d2827504810bfe077809f0a560aa41ed8b2b0816047c09080a501b60bfa058c0ef013e1484295855105520e0c2118641079a05ec17f83d7092a02c420884e106b2080a17fc51b07da07fc20441278a4214ac2a882a9086e0f741ef81230722125417f8285023e0e841c18303031601041d7812683170cf425583d3089e058c0c58a6087430aa421b811f07ba0e441ef83fd00f60e8223cc923122224944ac88ee88eb242c05e8940809325444b3895f0092258a036c55100da048a235c4bf09cd0b463b3875b05a21d4a232c279095d11861f7876688b30c2c399443b8e8a1d2c3068728886f102c1ee44358e8a1d2c044872880f71324263807a874f0e9c00e4409956a0f4a203c419082a1d9a1fec64101ae05ec154806707fa123431e43fd82f6190405484230552019c0dd848d068e15f40de84c9098e01ec17e838506cb0da41b2836c85e31984219412785e20504232846b024d08ae2978535045502960768129091a024204fc09f01490fb6554803506710f4e25484ab00f5022606a808887a310dc0de40b1936202c21e6c0ed024204a41d3c48d0c510e8629583dd15522c2a052c0a502510e6600485f101c10a1604f828486ab224c446860d108d0d460a6823e85a30fb416842c38e6e1cac00ac2690d8d002600a800901c10ac62c4810c84a7025c12942a3857e0772142c0a50039094e26183548497048c09f8330833f0a6c20b80970986092c52f840106aa179c2b385a7033d092e14d86050c1e168c2b3819f833e0a1c1f8419f812e130c0cf424180e6242a10fc07304ea042a0d4c187054a18f44398163058501fe203807e8347068c0d482968407061c32080a9055207dc0de84410c7a00fc0a341f7855202a43208297094e06f20e3c24b126d0006000843a800f000400341c183120cc20dfc4bf06a9060619f836c82b301d4061413785462bda04ec4db015e15a2008c2150022027400081c1114600ec430827311b20a7437682850572234c2de85bf0b8616cc2d78a590c4e193c46088cd026e1ff42608acb09d6139c27d84fd09a6135426c85510c2610ec291859d10fa0aac0f982430482038c1b88719024504de15481870c7202a4320829701a603640f8820904b604c41c781bd1502154204ec011042a20e400088d911460a74156803b10c209cc15885c30c4e16f42d486ed119a136c057843509ce087c28281c709ae114c240807500e611fc10284fb14a901c614e82ad056216fc2a188e30982060447c83fd040500461298071042a004404ac41911c6000c3d5811109820a1c13b82730c92192c2d286270bca05640c784eb0866025422c813708f20fcc54c401184a601c404e829d083207dc0df87f70fde109c3d18ab90c0a183c1558a590ace1f5c37882b909f209cc00887ca837f07dc14e8419037e0d443d1860f0ace0ae413b82730f050d461548187052e07dc20c829d037e0d4432080c901a621641398089102a0ae446383f30b8618e4455862704b60f341c7855086a322dc1d08852837f29940df8871116e0aac2138ab883ef0a7420c893f097e182c213855d09a60aac2a8852310ed027610a809d0f760e7c3fb409d842a02741a8842301520e640fb8831100e0e863d18273101107de10a8419055a0e7c0fb84810dfa216427c84bd04e6145440a840f07e60ed416d88aa873302741a88423053a10640bd862f03ee20c42138ab90556204c3cf81b905b107de1cf8aa7118e07dc2e2435190560e7c45b434384da20520fbc5e507de10ca04ec29d083212fc52d855d09a60ab415585510a46204a038c253112e109c04e835d0fca0aa40c387a30c0618142d785cf14b20a5c0f881f710960a842bb893f097a223c0548641037a034c3ca813100e107de21384190a8606fc44784bf127e0d044c2854506a20a0c04984090fe20e6444e41bf8976061c154863d0f3e0a5c0548641084618bc0bd84a703ee096c0de8347068a048c264856300d206fa038c275041100460bd82a703ea09e42d88071002206ec12d813e813b085444b8427103e02bc3d186030c1229fc2c1835d03d20304010807509b60d4c23b837b06fa24841a185d50aea0272129c8a5119e109c1d08215114a233c1cf883b084e0fec20a841711aa230c1d385bd0b86171453f86270bca10cc1f988b304a602b405c80b706f6020426985551549094e45f88630246038c1e685510a22148c129887e879b0b6c269823b09ce2a9448284bd022614521d3c8a514a60ae443f8273110a218a1d0c4310c1e159c15c82770f590e7e26d828086bb109c49c43538f4602bc30185a9038d0c06150893e858b134c52d42c3825e154210ac2150ed2109c3af4215842a1da215fc0cd057d08563b584190ebe1d1c14e8939057624fc38a860f058215dc3ab82a90ace1c8c25e80a90c82061c14b81bd042a0ae438182750e5d0b061568ab8857f01a4078426b893209aa159c35d073d0a2628685b684d72a14183820b80ce048a06fc18d0661000600086fb01be1b9c2e3841b01aa082a0cac2730509037e000865f000200ec34680df0d6a0a240ca86ef04d60fac36182b3055a0aac33f869f0a460e0c2a8823b15490ace000828900761a340ca86ef07d61b0c21080df0d6a09cc37d830b0b7e173c15f8641154a19e427c88f8832b000421080df0d6a09cc37d82a10a86) (ReplayFast.packedGroup 6 0x1fa43f084bf11c105a640482ba82af2c94302414190da21a40d2883e824b0a7449f411d91360c04424411b859a044200bc417002d0466385855f0e7902963018a7f0149043e1a584b9052d03b614d829d0fe5024620e81be810f0084043408d844615f2045c3e10ac901561f28448807b007c0084039862e043a01bc4bf0b6900ae00f802a80672a9c42e402b80721d0200bc6d70c2213142008124801700ac0058017105e055c41384270862183c2b382c910221884414808908ca201200bc02b00160ab400f80170fda1b9445d4017884e005c20c829d0581005e21382ad0fe60a6c00b8ab90b7a148433783fb0d6629fc269838b0b760dd2015c01f001600cc01587b710661804390402b882e109c21886030c1e29fc2b3802b006e1b5c02a40378f7e205c14d8b0c8067007c005803d0066022c21983ef006e1d7430087f48117293c30740338ff2005c2e1866f0c4e134c019403d882e109c01e8431053a0a6c301860f14fe159c015807d94a61f6a02ac2c90f6500f620b84270581005e15683f08017002c00f80170e8500e63a586d70e19002e00f84270e9e133c218860314fe0e0c0f5800b0056282444984c10fbd00de310800a80570eac18284d3005500ce26184e6805702b4052400b8016007c01e4017913600ac40d400b803e005c00583c10a42056c0f58383139e283c2438121131608f402a84390c7616742b980730bfa2402015c88b125e1f8200bc0330706007c0f5852102b6048c33784cf01da00f401c8b29003e07ac1c1803906120f04502801707b60e2c49e89ff139e06a45078a09091217542ec8a7d0b7200ac28989fb09de05cc50640178a5608d4184832506560bf41eb84e1096a26c425b8091022e047414b812903fe00dc1008169008e25d44fd839d002d00e601c815c807b0e0c0f582048073046c046841107160f5c19d8337095600f2019c21b0706007c0f58521024619bc03e81a111ea00cc01b8039008e0f6c205838b023e1acc15384cf089a24f44ba8a0913f6117c1a782070fa61fcc36087de80fb148400f81eb070608140ae81130236023408c808b031608042ac8a05035e22044fd807d028225d41758a0e8437048c337821781da166a108c53507bd081626786af1411071e29a83dc81770eac29680ba8317062c208416982d2011a0d4c9cf124227fa0b4c9cf02d2281a0b8c30501de02ee0ed825e80372c2c481400d8036003405d82ee82cf011c0b8890b02ce276a0b8c17111f505ae0d4816b091d05ce01c846e82cb011c0e3817302ca278a0e3ca1f02d2276a07ac97713de03d44c641a982d623f20d2c4270601062e285829682af106420b882e827703541f782b1085904e62318154824f0aac156871c81630e2c1ed806b15f9028e213834106ed026e0b4815280930e9c051801c803f026c00f8048814b109c23b40498a42049c024402f887a055a00fc5210aa203b4077809f01d2038c00f82a9005e034c05282ff016204ec0d281390656062c05584350d42163415c413b892a2aa41918937042e08442a04139803e1f6423085210aa200bc05282ff0162134c20380ed013e03a415481a5043612841b584bd0b6a089c32440a5803e101c2a880ed013e03a433d838511ea166c48e8433128e28dc090811716561814052836514b2036c020843b05a228bc2da830f069e1d32017c01f080e14842a880ed01de027c07480e3055219040e383830816103409083db014a166c24a802f027202ac49b813b052a06f425889c7089e0f4c0d482e504c60cf4037810b07b2170430382b9085e109c3a14139892a1484154815702720c8c195818b0896132c22e875b05861d52017c5210aa2071c20583db092a03a4206809f05520484052801f080e11843ec802f126e04ec14a81bd097a12c44e385b50352193413188c4805f007c3ec85210aa2071c20583db092a03b42cd80e9013e03bc15486410706055c017813906460cac0c5844b09961a844bd894114360e743be875482af110421f81ff158904e6154802f0272150200fc01f013715b4290838b07b601ac21084110c720aa40ab82fd038e0364040848d050a0d1c1a481ad11d60ed41e8809a838f0aa404f811e82af0e2c1ed806b0b3615420a0c80f0db6241a00fc52105521544295801f0092027c07780ed0b36146c1ed8b2b08160484052811f02420e1415488f502ba036c0ff8a8b052d012603683de803f148429585510552049c04f80ef01620bfc0ab8641023e103409080a5003e05041728323005e150402481398a1e09245618234809302ac2278a9a805f09ec24a80ab089e071a00fc5210aa212541eb80ef061214ac00f853f0a720cac0c584ed009211d423c80bd1292252c4a289591265007e00f830903260cf401b804708e62a342588b130996061c228844108d20a5c0ff82010272164c2c88a970c32081416b824112fe00bc522424187360902102c9df146205a41024241948e28bc241897c82af14842a8812705fe125405880ed013e14ac154815704360ecc554804105da15041088936843714842958551034a12ac195818b089602ac26584051519069619e8035091a038410d8297042e15020abc1270162027c18485210a56064c1a683cd05be048401a803f067a14fc29c8157008e06944918967017a25220d2c1a51436040c48841a58bee)) (q (ReplayFast.packedGroup 6 0x27420d7c89b12721f8208dc23302b600cc0f68011007a19bc2ac85210352046c2138173029a27544ec89d1035e14ec29f89d713a613bc22d847b0a2618d431883ef0a0506be0a6823302b61bda0b9c77312721e6208dc89b0fc2046c44a40a58e02039405780a5062905562f285e30959049e05786610629046e1f7811a824b0ba417382b28223140414480b10b362caa076c51d039500ce0aa841902e606bc38d81110e0e00f407681410e3a18141ff8032822310644718111024e192c2328124835f10641568aa711c617142f28141057600f4388417382aa06bc0b9803d01da0fa42d688150c0a1824131827714b2189c37884f903662004291822d0a9906ce019877882e706bc0aa80950f620a9c0b9801101da1ecc13c81b682e711942ac87b302e61ee20d7c155012a0e7c1568aa71576171401e85e508660fbc3e380110ab21fd20aac1550e66202c1cf885c82ab02640aa8727035e00f459e83e90e7a09b452980e50b8219041ec8a56835f0ab433b82b70b8a17940d785ad002106be2ac840705761d8a0aac155035e205413b877e835f0fa41f780110ab220da0aac39f02aa00f459e83e9102a09b443c4155855a0e7c15381af0c06183c2d4856707e2294c15c87db04c62b64291854d09a605520d7c5ad086600441f78559119503b6136842505560a7420c80ec801f19bc29084df0162003a0d4cb13087a29da0d2c36b15560b9c2f0419f83a604f20b7c91f0eea0c4448a40f381e6199c4b580fb11d9041e083888682af0f0c1e7810882ab05fc0e28154825727cc27189f482330aa456140a587aa180a04cc099002e002c00883e9014a04641a188928233005c04c800b00220fa405284190282181c1ec860f0ace0b243a080370f2102961f4842510ea219c374860f0ace2a8c3c5407d801600441f484250132005c03e884110ae211c20c829d014901f600883e900fa039408c83e70b8a04762f285ac823300441f4874f0e82050430383d9043e1e4203ec07d10cd0296052837e8133125c04c40b380e60bc204cc0170016004404c86b3028218143078a590ace02cc1aa40998b5a183c2b380990167055c15c40998b5a181c1ec860514b20fa4291855109a608cc423874f11261d0415080990a920aa431c84fd111602cc40c8ac303f61e441d780e3043d02ce30486270b06180c53f8425015e0d4c274868b14160df402c80b2813304443ef407d814a205202fc3e908d900ce152827903ea16c402f8229156a292c046812b0131005e20b800b034a002c00b803300220fa4212816f023a01f414d8b0d033e046208ec3e90a4615442698aa3023a1dda019c417001600cc0d2c5c5024b17940a080108067002c00b8011084a00cc09281a50572294c13b878e834b299415c827704e61e1a019c3e9084a00cc0b7881514a609cc40b819b101505be212812480670ab418581250066066c529816f09b621e20cdc52305b2128c582855080670ab4019839f08b105be43c82810e7905062128650823b130c15e40f98546048a051c2ad0615005e20b800b02de028c008842507d210b430285cf14b2105c00b8341099e0e0c129842b0fd1028e0b7803d084a0fa420b842d0c0e0f641c1811d014621b401b87988147002c0b78417007a0fa4212842d0c0629fc2f582a90706047407c8ac30a86028c269803d07d20692051c3e9084a105c2a8824f1486144413585330a5e23a451b814103360d041b9855312ca028c0d4419b90d22bac07281b314d222520a0c3e902820954072899481f3105c1f48425085a181452c85cf02b603e440d8823068224fc04884cd0a860a0c04988030aa61fc41c4881c81f3105c21686090c4e180c53f819b09a6093c50e89e103861a3c4b280f9035304844ca411d882e00f41f48425085a180c53f86090c0e0f6431385230aa2134c0cd81a914ca04741a0847706ea02b409180e3148e06bc2a1884f043e1e620d7c425079223a42a941a99046069625f82bc83370e04235889a8147038c1e58123015a028a0c5c0d301ba036408480e3075d05be20b800b0316004439a842507d2039421786030c0a182430385b314b2189c1ec874b097e193c13e827f0e0209bc085823f02de13aa036c2af00d9062e005821507d21d2c25f82bd09a61532077c3e9102903b61f4826481bf037c56c40998382026204bc2990266063c146820880db09bc1a8403781ca00da00bc89b0c221f82005c017012e007c337852101da134c005818b04da0aac0ef85c50bca01b41fd86b301de0e2c2dd418b8e6e1f4c04a887481df03b415a85bd0b8a29fc2f2806d07ee10641ba88ba80db10c421380ee8017002c1c1806d060905ce13683ef1029055e13b82730f01029613980a4812f005c00f809681df22ec47187ec814b09b4420409791261f7c1ae888a806f01cc137810a805704cc0cd4017801619bc269801f0706005c015809700da00da04bc017003e0c1401bc19f082e1abc01b842711b6297a01bc7390f8a1d8a015c66f09a6007c01b80ad00da00ac21380a514bd01b633781db0172148407780bb04c2071c108853f052207f40fd840b00da058c12d84f705ca0cf201bc01f082e0c14015842714be18143078a590ace00dc03e402b8ff21f541558484802f007c20b81730056025c00b889b0986055c15d402b8e86109c0154173882e) (ReplayFast.packedGroup 6 0xc41640b98006208205ac0031169029e00188ac8143000c454409980061d4204ac00310a1022e00188248113000c3f5407b80061e5c3d78ad50f41018e00187cd0ffe18343fd405f800623442ed885a807f000c3f38191114d00f600187e70c8e2132005c0030e62002c3b6403b8532053200fc0030749005e001803a801718343b2400380f6005c0058003003e2bcc04c803d00221484337819b001e00fc20c80950f8e1f2421383ef15722054155826302e21f0201fc00b0cde148400b8003007e02d2007c66f09ba14041a3800e807f098c1368171108900f600f8003002e16b430785671546109401e89390edd00f600b80030b5a183c2b38aa30f0d007e005803d0132029c01f811d0c55005e001884f0016005c424835d0f861e8c3048627014e00fa00bc00302b5002e0018016800b14843378501068a15bc59540038142002c00f8003013209cc0448005057217142f287a3012a1fd2001c01f0142002c04c82730006001602f8011071614041a38004800710640018062803f002c00f809904e602d4077808a816b03bc00885210cde134c05a80990846205415c83ef07e616f42e188b1119629fc2c18627084e05a403e84e707f612f41bd8375015a0bcc091813f1656187409440b5902a0fbc41b839f1195007e005809904e60ae42e285e5003e16b4045c0110a421404045866e803f007c00540a7824a029a050c03d00bf017c005406381121c4a00fc4070ec609cc0b4400b80c61484337800b003e1404045c56d068e2cac05a8216803f018c00f80c50172022444d8427017d018e0318011084a080404c808b024a028405381af01f20a8449c87a30aee182425e85df024e0b3c16d81b70fb9049e092801b02260c34552840f070a0d9a07cc011084a080403180990116049405080a7035e1fa41f484330c12177c09382cf05b606dc07c412780c6004404c808b024a02841f484330c12160c093860707b2189c00d84bd09ce134c2a6886d077609a40c541278126056444481131549029e32081190c72036412d824b014a080c12389028143022c00884250132018c3a580c50542190431c857701b2096c25e824b0405022e00884250132018c210808b035e0314053893908321e8c3da81270c0618243ee8a7f0b06189c050408b8022109404c80630842190405480d30116029c20c82a1086215dc3028607097a29641ec85150a920d1427c801b05ce0d5c097855109c2122c24a854104c60fa45238157146d029e212889b10460fa405784db08660bc40aa86030c1201d43158a7f0b062224050c2db02e5022e212874b0e3e1d0c20c82a109b60aec2bb86030c0a12f453f8a590a2a152419f84f906ea006c17a80a080c700440fc8395084a10bc3048627014e080404c8063007e02e404580bf82761e6201fc2a90c8202a40c3859501c200fc0de84bd0992131c273812f1541018e04c8423017e02e404580d500c502fe212809908460e5421786090c4e160c3018a7f0402190405480d300c60a840458577112a207425e80af02e6136c1bd816b0301018e1ca8425085e182431385830c0a018c3018a7f1142226c411838907460b3c0b940a78e96022c3a240a185b61cfa03ec093014e028408d80be800b140403e8905150e034c27c800483371c240e0873282e7136c0f4817309ce024c19f84bd16161042093c07507e6049a03fc07f080505d6170806082e7109c58840a5819e02920b5c35f06b504ee20a813a829b0a3c1f1414584e2025a045c2c701150506148811e8173228405c87e281f303e444441258a5e08ec2a840c58e1a03143a541118bea0eb419c40f986ba220a062c35d0e8502e61ae8894816f12fc2f940b3870a124a03dc07b0131023620584f080f7080400b807b05b204840bd824a80f7080400b82a7006605ec05981870152190431e808d01ae2a3408c83af00f60afc01b84df0a3e087424f40b383de080400b8033016e03e453180b2816f05ec15380b7017206ec088858b045607642a840b38402005c0198123006e03e409f801102f60fa409180e30402005c153829702c2050429d853f049e075c09280c5067202ca092c3e9054e05d411780d3024905061f480e3054e051406981bb00d204940a682f902d504961f4842502e60ef40a0860707b20424350826d0f1e02543b8411182f6155a07cc29503ea03e203ec38b083e10441a28124806f01ac0d94033872605ec12d813f05dd005e03e8033100600dc00b8818806f044400883e90866181c1ec801107d21c7c0cd880d006e1dea088c01f0cde04443da84d109a6208c1ca87a882b7005c42340a589ea07fa03ec1bf014a00cc394807d084602a4320801f00220fa4212884f0832212426d815b057a0cfc25e836d06de14541ad41c186ba1cb20dfc0a500661f0c579884f083224e4260842514b6212c269866e836f0bd418f416d84b225540b641b384d618cc2a841118cde1484088415b962217a418a414d82da096424d8212823702b417740b3870a2812052c19b0066029408d814d0e6a1e2405783e9016505360cd88688237004401e84650fa21cd4434809d10d9029601981ed0466056c08d81b7029a06cc2128701077a1e6404c83e901ca10bc26d8641014a181c1a980d3046e18da0a6c1ed0f260fa40a689d0836f10940f6817303670534119815b07d2))) (q (q (ReplayFast.packedGroup 6 0x9b433784d301de1f140b8802503fa1494321856b03d216f425e817b03ee16a40bf818902360722012c66f018a07e414e8005006601fa005c201000a027406281f9004a0a7413681c7056a16f42df8a7f14b2002c56485b503d20fec1fb83f9117e003c01d80ee804b0f94062841b040207e43e28171040207e413680c5053a039404e81070569002e06280050982085c3178170800f0b241004005800a001c2df8a590015001e0fc8aa30251001601581f90322031402181fd014616fc52c80050c82001a002c1f9032200ac02181fd014617041ec85bf14b216bc2de80c5000a001e26681e8800b07f40628005042a009428c8523000d009600282150552044c06981fd018a18e421081f9032209cc14c85510ab608d4003802503e20a54104813103da06d2012c551156a0a5c23181b904c1001e06985b303f20ab42a182a9032606441398299040a080402881f3041a039414b806d041213f411f810502fe01240a78025044a001c2c7404380560aa40628639084207e40c882991586049407780430aa201c406c825b00fe092c1c68467040501fe26980c50c1607a2038c2a90c82047c0f480930121010e09282a91586108428c8523071a01441dc8410805700ac094403b87d60bd4294402b818a07bc0b88191026607e413984c1005609ec021402b832205c40fc82990a9a134c30581e9005616fc17b402b8322130409981f904e6168c2d78a59031e187c0a2800b050e13e40698a4d154a170c007859f0439003e0d78099012e076415580b5090a02840f08017032a074c14c8b0d0b820f642e18627005601c4045800f0022039425984130a22154406484d30076124408282cb09d101c604c809703b20aac05a84850142078400b8299161a170c31385bf0b5e150c0f9802b00e2022415486410152034c0538209015e136c03f84e7026205fc2ee40978186026400b802b03c20ae42de85bf0b8629fc52c8627016a133429180a1012e072c0604097818602d404c80c903c2005c01582b90b7e296426680a10b5e168c05480890982025c09340c18132029c1c2854d0c42134c00884e7085212f40d2851509be0cfc060808a819302640f0801700560ae42df8a59099a02842d180d30c8202242608acb09f2081c1c2819d008e024c0a48492818707840e981950169030622380a6816f02dc13b8275030102de0aa827302b102ce25b8138814b093403485790279027615581f88123107405b8151159101261048135020900be1c585210ada15041ed83bb064606aa009c00102d207e40dd80030552046400b8181002603240678641023e10440db8093067e0242009c00102d206ec0fc811903e2005c0c0809d075e00040b481bb03f204640f880170302027400182a10552048412a855109ba012400980eb00ba075c052802f04d2104416e814704f606641a583591519012626981bb0092182c0db409d8c7205540e1827509c9000e0fc80030846005c02ac1b703760604150809c800707e40df80030376015421081c2813b06ec2908aa10c15007e0dd811d04ee031400f807301660ae40b585050b8602b40578627024607ec04e818702320aa413d838f019a092411c40b981aa0f9408640b3823a2a8c2e18583002e05cc099819300e609cc06080af0166167c2e18aa2816701cc0be81790942052c059827b03de05b2059c1fb013b027400b8172813b06ec13982b90b8617042c1862707b2153426984dd09be139c274814d00e6282c25280c3015a02d4049830502460044071821f020a0f9406981c1084206b4552811f0552084204ac4cf04222882042c0f501ee25ac07e8972807f09b413981da802b06040dd81c3002a075a015c09504e606ba001c017030100060fc80170302064c04e80b9000202b400183050022048c07580e703f206ec01f854d00aa092c17184df09ba070c06e82e9035a2a94059400383f2000c039815480070004056812303f2064c01f80170302075c0dd80150386027405c8125001e00ac260826901c6021412784d309ce18941ec81050216034c5528002810b07bc47f402b8bde06845128aa4800307e40008a0b02a9000611184d301f2154428884d509b2160452c85a30afe16cc53f809d03f2005c0c0829f037a06ec2a6866f0982152c0eb80110a8e0fec1fb826901ca00041bb8243048a1674143802b0109088e07c8569037502760fc80f9013a06ea10ec077094a05f20b7c16f0eea0c741898a38826f05cc09b818a843710f42224217818a12fc0f440918122054426641078b7e170452c83d90212034c32081e915920312006c305001a0e62001c003020d078600181e083a3000c0e8421180060d8a102c0030cb90806001873a83fb000c39241fb800620f20fcc0030e9107ae00188b883d3000c3ac41df80060fd20edc00310850766001886e83af000c43541d3800622ba0e3c0030ec9071600188bc8387000c44f41c18006235a0dfc003114506f600186b08377000c45341b7800622420d7c003110d066e00188548323000c398418b8006217a0c0c003109905ce001886482e3000c38b416b80061ffa0b4c0030fcd056e00187fa82b3000c3c2415780061e320aac0030f2d053600187ae827f000c3d3413b80061e82094c0030e09049e001879c823b000c46840f980062262077c0030ec10316001876c817f) (ReplayFast.packedGroup 6 0x494540801a8033001400c81210ae2060c13d853f049a00ba00cc0290a6a0062014c9eb0052261a00ec0b7003e07bc0008011004e00ac29a801d0033006402e401d800a093c29d85350a7e007c13d8001004e07bc211812101ce093407582e3005e01bc4aa8035065e15c427b803d0da22c9c15c81a90b7e01dc52c801d00c500be19c81e3005a0b6c0af84428057000401389eb0052261c4f783c313f2148c299854f041e27c4311812a80530f144f7401f800e000400f40258936175a00fc02f016e00940c0819b057216fc52c8ac9003d0096002802f00e6004401580b7006606dc15c85c107b202e40e28029070e020c012853f121500a607681b7000a0e0c0f580290a0a02bc05f81630a9900ce015806d0a9a12fc20e82a1058900be05b807a8057001413d802b00e602dc1c189ed121607bc00981ed039a0aa42828187015a0a5c09181ff0076110422584ca8057055409d8157055612140a640038006110c0844013802607b2012c025005e247a014c43d095605d2013c037041606ca011c26b04621542010c24f0a9a00fc4f6401d8262065c014401785b606b420f828a802b04cc007c05311e6003c4c180fb134d003e02988f3134e03fc081896d133e00540078020802b008c4d180151352269c1e18016801f008c4d1801513520eb44cc848900a623cc02789a7003a268400780430baa176453e85fb14f601544d6839704420022010c9a700a623cc01189a3002a26a41d689990912013c00e89a1001e009c54f83c10041009e01189a3002a26a41d689990912014c479804f134e00744d0800f00f2008602180210ba9008e4d3805311e600744d0800f002a26a41938046804329f453d853d1359007600a89a900a623cc4d3801d005606ac4d1401d802a26a41968046802f14dc4d7401580a6128400a803302bd005600a861b0042005a00ac0270046014c47989a7002a00740c2845313560d84023402388fe11ec4cc804b135d008602988f30046008402b896c802f2bd4013801d002e2664019c05311e6269c08180a5133d005e02988f3134e005416d804d01fe01d44b680c7002e2aa2013c01d069a014c47989a7002a268402c8065004e115c5608a7900bd007602988f3134e0054250801d13420ce4013805900ca2b0401c81530c3226b44b68a7d12ae0e5c0208999009a00cc0898121126a02f44a9404180a623cc4d3804100d609341108a9f147a16ac1eb8115022e0142032c05311e6269c00a84a102be05dc088899e80b3128402988f3134e005419c847b060e26ba00ec05311e6269c00e83b301fe25b200ec9ad08aa0072020c103133d007600e89a300a623cc4d38015064203fc4b68121022600c60ae8004803b014c47989a7002a1284027847d01fe040c4b6899f008200740c286170c36165c2e98af5077e00c402189af0782048412b895313320dc405780750042015e0898934803b031c0af8069049a279c2bc801d031a04b2029c047006b099c4d383291346015c4cf810112da00d41e28571130500d64d38267066626a402b899f065e268401a81b1133204044dd896c806b099c4d383331352015c4cf810112da00d419489a308fa185c2e9804300a617f44a9405787060d34133833313520ca44d1847d00ca172c2e9807d00f2010c02b8059130609344cc4079934e0f0c1e28079135d01f613383291346269c03e83c1078a083c4c1407d84ce0ccc4d48329134611f4021805700a6260c090895280cb099c19989a9065e268422b89a700ca17241cb839b12da26b411085fe80f309444c1407784320ae203ac30900f1019618482d280bf0c2416a40558612077a021c30905f500c61848adc801f0c64007402f894a003a015c313001d005618e800e801b2a44015400384ee1242000c003000e188413d800700060004310803f0a420e2c1ed80b10cde166c24a852b15fa00340178065047606b429c82490706025431f84b5143e27b44bd8a23143a068c0b283a908f6054c50d400d87160f6c24a80b1001a06b41d889b0801b166c2a085b7080a0cac54a857902ce01ea001c001000a19bc26980070a42000c0918305007e0ae42df85c30b8229642c1862707b213a427384a1002a09ec0748305000a003408a8ae9006a060c2a081ed0492073a00ac07d013e0842006c0e3000a0034154821100c60d3409b84c1003e070406a86bb129e24c40438104801b12f4002811f08460e0c108803b0331000e3378001000e14840908003002a098c01f8b310176097400680310281005609080ad000219bc26980070a420ae42de85bf14fe296402f83df05e60df420083788007148421b4001800e000c00a805500260004006864102d1000e00185210716010c3378013092a26c42704071827e06540ac406d803e0532014c979005228444ea8a15135627f4243809a803300641e283c3132101764c48019078e280a028c10f0821012603a800e80870e2c59584108077017428b8213151900ce013845706361742015ca8316920772012c077001d002e19d816f001d001e00b800583f2001c00282a7110a071c56c82d909460314034841b0016036c06b848d01be05c437a81fc8017001400382790a460a9c56c81f50b6211c428380b30aa1001e0fc8025042a002c2fc8567000e0312012c0c5000a15640e3841b03f20a740558201013a)) (q (ReplayFast.packedGroup 4 0x2400682db076d00360388063002a04da004c4bd14ee16d4234841b154a056c09f80150315001600f80030002002c2118011023e0a440028009001a00c405b89ed04f614fc182821b004a0182006c00103dd002600081ef003e0004001814300160024284840f08460b7c008804500b6048408f8293001a0cd429f8084801b003404289b704f500262fe8121000200440f780f2800b1e6c046836b05be00240f380050242034412d4005800a048c19885cd002500261b582df00120584018400982860014007803d06d60b6c16f85fd0011004600f80030002002c002811500220b7c16d80e10bfe032c0f7815d0b2a091c0478ae50a661542009c1d104f60662008c01f0846000c1b483470002002c00281ef0022020424d815d00ce0cda008c001003e000c0a1800503de003c01e85ff00132404036807300e100060058003003e0aa40548641016e004c1b584c9098e0004013812f002200642a881a703da137c0b1859503aa005c556800901e1004e00f800b0c8200b416d8aa90196007c05482a908462c84546400b816e001402480830006242c29f80010046002a001c385003e001405b801d055202a432080d300020044013801903da004c561818700060754291864480070ae42e083d90b86189c00080e30242067c00181e505b6) (ReplayFast.packedGroup 1 0x3800103de007c0008003000a044c00584230286003c01e80b7057216fc52c806d0042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18073 : (runProg 6 (evenMask 217) (s18073,get4 s18073 0) p18073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h72 h76 h80 h84 h96 h103 h108 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s18073 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5509,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1307,(R (R Z7653 u24 24) u108 108),Z1307,Z1307⟩,(R u45 Z2303 45),Z3756⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5700 u112 112) u126 126),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u29 Z1470 29),(R u49 Z2587 49),(R Z4427 u96 96)⟩,⟨⟨(R u12 Z581 12),(R (R Z6821 u24 24) u40 40),(R u12 Z581 12),(R u12 Z581 12)⟩,Z1801,(R Z2968 u60 60),(R (R (R Z4788 u72 72) u84 84) u96 96)⟩,⟨⟨(R u29 Z1044 29),Z7285,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3393,(R Z5343 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5537 u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1349,(R Z7707 u40 40),Z1349,Z1349⟩,(R u109 (R u78 Z2362 78) 109),Z3826⟩,⟨⟨(R u78 Z282 78),(R (R Z5736 u96 96) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,(R u29 Z1507 29),Z2628,(R Z4496 u112 112)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z6858 u40 40),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1845,(R u127 (R u124 Z3031 124) 127),(R (R Z4818 u72 72) u103 103)⟩,⟨⟨(R Z1121 u24 24),(R Z7502 u24 24),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2157,Z3527,(R (R Z5385 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1382,(R (R Z7798 u40 40) u108 108),Z1382,Z1382⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z5802 u112 112),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u49 (R u1 Z1675 1) 49),(R u56 Z2749 56),Z4568⟩,⟨⟨(R Z930 u84 84),(R Z6984 u40 40),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u45 Z1873 45),(R u124 (R Z3102 u108 108) 124),(R (R Z4850 u72 72) u96 96)⟩,⟨⟨Z1148,(R Z7543 u40 40),Z1148,Z1148⟩,Z2189,Z3616,Z5431⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5638 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1412 u95 95),(R u49 Z2532 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R Z509 u76 76),(R Z6449 u24 24),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1752,(R (R Z2836 u103 103) u120 120),(R (R Z4643 u103 103) u126 126)⟩,⟨⟨(R Z986 u84 84),Z7128,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1962,Z3333,(R (R (R Z4878 u72 72) u103 103) u112 112)⟩,⟨⟨(R Z1198 u95 95),(R (R Z7605 u40 40) u108 108),(R Z1198 u95 95),(R Z1198 u95 95)⟩,Z2243,Z3672,(R (R Z5456 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5516 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1328,(R (R Z7662 u24 24) u40 40),Z1328,Z1328⟩,(R u45 Z2312 45),Z3761⟩,⟨⟨(R u65 Z221 65),(R (R Z5715 u96 96) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1475 29),(R u49 Z2591 49),Z4447⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z6827 u24 24),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1818,(R u124 Z2986 124),(R Z4800 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R Z7334 u24 24),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2084 45),Z3434,(R (R Z5352 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5552,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z7734 u108 108),Z1355,Z1355⟩,(R u45 Z2393 45),Z3830⟩,⟨⟨(R u78 Z293 78),(R Z5756 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u93 (R u78 Z1534 78) 93),(R u124 Z2662 124),(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6864 u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1851,(R u127 Z3037 127),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1132,(R Z7506 u24 24),Z1132,Z1132⟩,Z2170,Z3536,(R (R Z5401 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5600 u96 96) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1388,(R Z7810 u40 40),Z1388,Z1388⟩,(R u113 Z2513 113),Z3877⟩,⟨⟨(R u65 Z440 65),(R (R Z5818 u103 103) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2779,(R Z4591 u103 103)⟩,⟨⟨Z934,(R Z7013 u40 40),Z934,Z934⟩,(R u109 Z1917 109),(R Z3181 u64 64),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨(R Z1172 u24 24),(R Z7567 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2203,Z3620,Z5436⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5655 u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u12 Z1416 12),(R u113 Z2553 113),(R (R Z4271 u84 84) u96 96)⟩,⟨⟨(R u79 Z551 79),(R (R Z6601 u40 40) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1756,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4656 u112 112)⟩,⟨⟨Z993,Z7165,Z993,Z993⟩,Z1972,Z3341,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z7633 u24 24),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,(R u12 Z2249 12),Z3680,(R (R Z5462 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5523,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1336,(R (R Z7668 u24 24) u108 108),Z1336,Z1336⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3765⟩,⟨⟨(R Z244 u77 77),(R (R Z5720 u96 96) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1485 93),(R u113 Z2605 113),(R Z4463 u126 126)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6840 u40 40),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1826,Z2999,(R (R Z4805 u72 72) u103 103)⟩,⟨⟨Z1091,(R Z7341 u24 24),Z1091,Z1091⟩,(R u109 Z2121 109),Z3489,(R (R Z5364 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5560 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,(R Z7742 u40 40),Z1359,Z1359⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3843⟩,⟨⟨Z323,(R Z5772 u126 126),Z323,Z323⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2708 113),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨Z883,Z6906,Z883,Z883⟩,Z1860,(R u124 Z3082 124),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1138,(R Z7514 u40 40),Z1138,Z1138⟩,Z2181,Z3566,Z5418⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5612 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1396,Z7846,Z1396,Z1396⟩,Z2522,Z3950⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5830 u103 103) u112 112) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1723,(R (R Z2786 u120 120) u126 126),(R Z4604 u112 112)⟩,⟨⟨Z959,(R Z7045 u40 40),Z959,Z959⟩,(R Z1945 u40 40),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R Z4863 u72 72) u112 112)⟩,⟨⟨Z1180,(R (R Z7571 u24 24) u108 108),Z1180,Z1180⟩,Z2210,Z3641,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5674,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1424,(R u113 Z2557 113),(R (R Z4306 u84 84) u126 126)⟩,⟨⟨(R Z562 u76 76),(R Z6767 u24 24),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1763,(R u113 Z2928 113),(R Z4676 u112 112)⟩,⟨⟨Z1003,(R Z7215 u24 24),Z1003,Z1003⟩,Z1976,Z3357,(R Z5315 u84 84)⟩,⟨⟨Z1254,(R Z7637 u24 24),Z1254,Z1254⟩,(R u12 Z2257 12),Z3708,(R Z5476 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5533 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1344,Z7688,Z1344,Z1344⟩,(R u45 Z2332 45),Z3794⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5727 u96 96) u103 103) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u29 Z1501 29),(R u113 Z2615 113),Z4479⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6850,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z1833,(R u127 (R u124 Z3026 124) 127),(R (R Z4811 u72 72) u126 126)⟩,⟨⟨(R Z1116 u24 24),(R Z7489 u24 24),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2144,Z3500,(R (R (R Z5371 u84 84) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5572 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1374,(R Z7770 u40 40),Z1374,Z1374⟩,(R u49 Z2496 49),Z3855⟩,⟨⟨(R u79 Z343 79),(R (R Z5791 u103 103) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2726 113),(R (R Z4547 u96 96) u126 126)⟩,⟨⟨Z908,(R Z6959 u24 24),Z908,Z908⟩,(R Z1868 u108 108),(R u128 (R u124 Z3089 124) 128),(R (R Z4841 u72 72) u103 103)⟩,⟨⟨Z1144,(R (R Z7539 u40 40) u108 108),Z1144,Z1144⟩,(R Z2185 u108 108),Z3591,Z5424⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5626 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1407 u95 95),(R u49 Z2526 49),(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u78 Z492 78),(R (R Z5855 u112 112) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1737,(R u56 Z2793 56),(R Z4627 u103 103)⟩,⟨⟨Z980,(R (R Z7110 u24 24) u40 40),Z980,Z980⟩,Z1953,Z3320,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨Z1190,(R Z7576 u24 24),Z1190,Z1190⟩,Z2235,Z3647,(R Z5449 u112 112)⟩⟩,⟨⟨⟨Z164,(R (R Z5685 u103 103) u126 126),Z164,Z164⟩,(R u124 Z1443 124),(R u49 Z2576 49),(R Z4351 u112 112)⟩,⟨⟨(R u12 Z573 12),(R Z6806 u24 24),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1788,Z2946,(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R Z1010 u24 24),(R Z7233 u24 24),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z2000 u40 40),Z3380,(R Z5328 u84 84)⟩,⟨⟨(R u93 Z1287 93),(R Z7641 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2298 45),Z3724,(R (R Z5486 u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5510 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1316,(R Z7658 u24 24),Z1316,Z1316⟩,(R u45 Z2305 45),Z3758⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5709 u96 96) u103 103),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,(R u29 Z1471 29),(R u49 Z2588 49),Z4431⟩,⟨⟨(R u12 Z585 12),(R (R Z6822 u24 24) u108 108),(R u12 Z585 12),(R u12 Z585 12)⟩,(R Z1812 u103 103),(R Z2970 u60 60),(R (R Z4793 u72 72) u84 84)⟩,⟨⟨(R u29 Z1056 29),(R Z7308 u24 24),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z3395,(R Z5346 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5540 u96 96) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1350,(R Z7710 u40 40),Z1350,Z1350⟩,(R u109 (R u78 Z2364 78) 109),Z3827⟩,⟨⟨Z283,(R (R Z5738 u96 96) u112 112),Z283,Z283⟩,(R u29 Z1509 29),(R u56 Z2635 56),(R Z4507 u126 126)⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z6860 u40 40),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,Z1847,(R u127 (R u124 Z3032 124) 127),(R Z4820 u72 72)⟩,⟨⟨Z1122,(R Z7503 u24 24),Z1122,Z1122⟩,Z2158,Z3528,(R (R Z5388 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5593 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,(R (R Z7799 u40 40) u108 108),Z1383,Z1383⟩,(R u113 Z2509 113),Z3874⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5805 u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u49 (R u1 Z1678 1) 49),(R u56 Z2750 56),(R Z4571 u112 112)⟩,⟨⟨(R Z931 u84 84),Z6992,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u45 Z1886 45),(R u45 (R u29 Z3115 29) 45),(R (R (R Z4851 u72 72) u96 96) u103 103)⟩,⟨⟨Z1167,(R Z7544 u40 40),Z1167,Z1167⟩,Z2197,Z3617,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5641 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1413,(R u113 Z2549 113),(R Z4262 u84 84)⟩,⟨⟨Z512,(R Z6451 u24 24),Z512,Z512⟩,Z1753,(R u56 Z2841 56),Z4651⟩,⟨⟨Z988,(R Z7129 u40 40),Z988,Z988⟩,Z1964,Z3335,(R (R (R Z4881 u72 72) u103 103) u126 126)⟩,⟨⟨(R Z1199 u95 95),(R Z7606 u40 40),(R Z1199 u95 95),(R Z1199 u95 95)⟩,Z2244,Z3675,(R Z5457 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5519 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1329,(R (R Z7663 u24 24) u40 40),Z1329,Z1329⟩,(R u109 Z2314 109),Z3762⟩,⟨⟨(R u65 Z226 65),(R (R Z5717 u96 96) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1476 29),(R u113 Z2602 113),(R Z4450 u112 112)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z6831 u40 40),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,Z1820,(R u124 Z2987 124),(R Z4801 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7335 u24 24) u40 40),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2110 109),Z3436,(R Z5354 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,Z7735,Z1356,Z1356⟩,(R (R Z2456 u40 40) u64 64),Z3831⟩,⟨⟨(R Z296 u72 72),(R Z5762 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1554 29),(R u124 Z2668 124),(R Z4527 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6866 u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1854,(R u127 Z3042 127),(R Z4829 u72 72)⟩,⟨⟨Z1133,(R Z7507 u24 24),Z1133,Z1133⟩,Z2171,Z3538,(R (R Z5403 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5602 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1389,(R Z7825 u108 108),Z1389,Z1389⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨(R u65 Z441 65),(R (R Z5821 u103 103) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2781 u120 120) u126 126),Z4599⟩,⟨⟨Z936,(R Z7014 u40 40),Z936,Z936⟩,(R Z1920 u103 103),(R Z3182 u64 64),(R (R (R Z4857 u72 72) u96 96) u126 126)⟩,⟨⟨(R Z1173 u24 24),(R Z7568 u24 24),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2204,Z3632,Z5437⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5658 u96 96) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1418,(R u113 Z2554 113),(R (R Z4282 u84 84) u103 103)⟩,⟨⟨(R u79 Z555 79),(R Z6736 u24 24),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1760,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z4667 u126 126)⟩,⟨⟨Z997,(R Z7176 u24 24),Z997,Z997⟩,Z1973,Z3351,(R (R Z4892 u72 72) u126 126)⟩,⟨⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z7634 u24 24),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,(R u12 Z2251 12),Z3684,(R Z5468 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5526,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1337,(R (R Z7671 u24 24) u108 108),Z1337,Z1337⟩,Z2329,Z3767⟩,⟨⟨Z247,(R (R Z5723 u96 96) u126 126),Z247,Z247⟩,(R u93 Z1486 93),(R u113 Z2612 113),(R Z4470 u96 96)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z6841 u108 108),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1827,(R (R Z3020 u60 60) u63 63),(R Z4806 u72 72)⟩,⟨⟨Z1095,Z7353,Z1095,Z1095⟩,(R u109 Z2122 109),Z3495,(R (R (R Z5365 u84 84) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5564 u103 103) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R Z7748 u108 108),Z1360,Z1360⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3848⟩,⟨⟨(R Z325 u15 15),(R Z5777 u126 126),(R Z325 u15 15),(R Z325 u15 15)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2713 113),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z894,(R Z6909 u40 40),Z894,Z894⟩,Z1863,(R u128 (R u124 Z3083 124) 128),(R (R Z4836 u72 72) u126 126)⟩,⟨⟨Z1140,(R Z7515 u108 108),Z1140,Z1140⟩,Z2182,Z3572,Z5419⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5619,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1400,(R u49 Z2523 49),(R Z3999 u72 72)⟩,⟨⟨Z459,(R Z5838 u112 112),Z459,Z459⟩,Z1733,Z2787,(R Z4615 u126 126)⟩,⟨⟨Z960,(R Z7083 u24 24),Z960,Z960⟩,(R Z1946 u40 40),Z3317,(R (R Z4866 u72 72) u126 126)⟩,⟨⟨Z1181,(R Z7572 u24 24),Z1181,Z1181⟩,Z2211,Z3642,Z5445⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5675 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u12 Z1425 12),(R u113 Z2558 113),(R Z4327 u96 96)⟩,⟨⟨(R u12 Z567 12),(R Z6794 u24 24),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1765,(R u113 Z2934 113),(R Z4687 u126 126)⟩,⟨⟨Z1004,(R Z7227 u24 24),Z1004,Z1004⟩,Z1996,Z3359,(R (R Z5316 u84 84) u96 96)⟩,⟨⟨(R u29 Z1255 29),(R Z7638 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u12 Z2260 12),Z3710,(R Z5479 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5534 u96 96) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1345,(R Z7689 u40 40),Z1345,Z1345⟩,(R u45 Z2335 45),Z3799⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5730 u96 96) u103 103) u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u29 Z1502 29),(R u113 Z2616 113),(R Z4483 u103 103)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6851,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1834,(R u124 Z3028 124),(R Z4813 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R Z7493 u40 40),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2150,Z3505,(R Z5376 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5575 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,(R Z7776 u108 108),Z1375,Z1375⟩,(R u49 Z2505 49),Z3857⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5794 u103 103) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2731 u125 125),Z4556⟩,⟨⟨Z926,(R Z6971 u24 24),Z926,Z926⟩,(R Z1869 u108 108),(R u128 (R u124 Z3091 124) 128),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1145,(R Z7540 u40 40),Z1145,Z1145⟩,(R Z2186 u108 108),Z3613,Z5425⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5627 u103 103) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1408 u95 95),(R u49 Z2527 49),(R Z4027 u72 72)⟩,⟨⟨(R u78 Z502 78),(R Z5981 u24 24),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1749,(R u56 Z2797 56),(R Z4628 u103 103)⟩,⟨⟨(R Z983 u84 84),(R (R Z7111 u24 24) u108 108),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1954,Z3326,(R (R Z4874 u72 72) u126 126)⟩,⟨⟨Z1193,(R Z7580 u40 40),Z1193,Z1193⟩,(R (R Z2236 u108 108) u111 111),Z3649,(R Z5452 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5688 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R (R (R Z1460 u76 76) u84 84) u96 96),(R u49 Z2577 49),(R Z4352 u112 112)⟩,⟨⟨(R u12 Z574 12),(R Z6810 u40 40),(R u12 Z574 12),(R u12 Z574 12)⟩,Z1789,Z2953,(R (R Z4703 u112 112) u126 126)⟩,⟨⟨(R Z1014 u24 24),(R Z7240 u40 40),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R Z2001 u40 40),Z3384,(R (R Z5329 u84 84) u96 96)⟩,⟨⟨(R u93 Z1292 93),(R (R Z7644 u24 24) u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2299 45),Z3729,(R Z5489 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5512,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1323,(R (R (R Z7660 u24 24) u40 40) u108 108),Z1323,Z1323⟩,(R u45 Z2306 45),Z3759⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5710 u96 96),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,(R u29 Z1473 29),(R u49 Z2589 49),Z4435⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z6823 u24 24),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R Z1814 u103 103),(R u124 Z2975 124),(R (R (R Z4794 u72 72) u84 84) u112 112)⟩,⟨⟨(R u29 Z1057 29),(R Z7312 u40 40),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z3397,(R (R Z5347 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5546 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,Z7725,Z1353,Z1353⟩,(R u45 Z2383 45),Z3828⟩,⟨⟨(R u78 Z290 78),(R (R Z5741 u96 96) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u93 Z1531 93),(R u56 Z2647 56),(R Z4515 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6861 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1848,(R u124 Z3034 124),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1124,(R (R Z7504 u24 24) u40 40),Z1124,Z1124⟩,Z2159,Z3531,(R Z5397 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5596 u126 126),Z87,Z87⟩,⟨Z1384,(R (R Z7800 u40 40) u108 108),Z1384,Z1384⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R u1 Z408 1),(R (R Z5809 u112 112) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1679 1) 49),Z2754,(R Z4583 u126 126)⟩,⟨⟨(R Z932 u84 84),(R Z6993 u40 40),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z1905 109),(R Z3179 u64 64),(R (R Z4852 u72 72) u96 96)⟩,⟨⟨(R Z1170 u24 24),(R Z7546 u108 108),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2198,Z3618,Z5434⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5645 u112 112) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1414,(R u113 Z2551 113),(R Z4263 u84 84)⟩,⟨⟨(R u12 Z522 12),(R Z6541 u108 108),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1754,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4652⟩,⟨⟨Z991,(R (R Z7145 u40 40) u108 108),Z991,Z991⟩,Z1967,Z3337,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨(R Z1200 u95 95),(R Z7612 u108 108),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u12 Z2246 12),Z3677,(R Z5458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5521 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,(R (R Z7664 u24 24) u40 40),Z1330,Z1330⟩,(R u109 Z2315 109),Z3763⟩,⟨⟨(R u65 Z227 65),(R Z5718 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1477 29),(R u113 Z2603 113),(R Z4451 u112 112)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z6832 u108 108),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z1821,(R u124 Z2988 124),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7336 u24 24) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2115 109),Z3437,(R (R Z5358 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5554 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,Z7739,Z1357,Z1357⟩,(R (R Z2457 u16 16) u40 40),Z3832⟩,⟨⟨Z300,(R (R Z5763 u103 103) u112 112),Z300,Z300⟩,(R u29 Z1555 29),(R (R Z2677 u84 84) u120 120),(R Z4531 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6867 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1856,(R u127 Z3044 127),(R (R Z4830 u72 72) u103 103)⟩,⟨⟨Z1134,(R Z7509 u24 24),Z1134,Z1134⟩,Z2179,Z3543,(R (R Z5406 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5603 u96 96) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,Z7835,Z1394,Z1394⟩,(R u113 Z2516 113),Z3879⟩,⟨⟨(R u65 Z446 65),(R (R Z5823 u103 103) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2782 u120 120) u126 126),Z4600⟩,⟨⟨Z941,Z7029,Z941,Z941⟩,Z1924,Z3183,(R Z4859 u72 72)⟩,⟨⟨Z1175,(R Z7569 u24 24),Z1175,Z1175⟩,Z2206,Z3633,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5661 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u12 Z1419 12),(R u113 Z2555 113),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R u79 Z556 79),(R Z6752 u24 24),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1761,Z2893,(R Z4673 u112 112)⟩,⟨⟨Z998,(R Z7203 u24 24),Z998,Z998⟩,Z1974,Z3352,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R Z7635 u24 24) u40 40),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,Z2253,Z3686,(R Z5473 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5527 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,(R Z7673 u24 24),Z1341,Z1341⟩,(R u45 Z2330 45),Z3774⟩,⟨⟨Z259,(R (R Z5725 u96 96) u103 103),Z259,Z259⟩,(R u93 Z1493 93),(R u113 Z2613 113),(R Z4471 u96 96)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z6848 u40 40),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1828,(R (R Z3022 u60 60) u63 63),(R Z4807 u72 72)⟩,⟨⟨Z1102,(R (R Z7370 u40 40) u108 108),Z1102,Z1102⟩,Z2133,Z3496,(R (R Z5367 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5567 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1368,Z7761,Z1368,Z1368⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3852⟩,⟨⟨(R Z326 u15 15),(R (R Z5781 u112 112) u126 126),(R Z326 u15 15),(R Z326 u15 15)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2719 113),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z906,(R Z6947 u24 24),Z906,Z906⟩,(R Z1865 u108 108),(R u128 (R u124 Z3085 124) 128),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1142,(R Z7523 u40 40),Z1142,Z1142⟩,(R Z2183 u108 108),Z3575,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5620 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1402,(R u49 Z2524 49),(R Z4003 u72 72)⟩,⟨⟨(R u12 Z475 12),(R Z5841 u126 126),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1735,(R u56 Z2790 56),(R Z4623 u103 103)⟩,⟨⟨Z962,(R Z7087 u40 40),Z962,Z962⟩,(R Z1948 u40 40),Z3318,(R Z4869 u72 72)⟩,⟨⟨Z1184,(R Z7573 u24 24),Z1184,Z1184⟩,Z2212,Z3644,(R Z5446 u103 103)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5678 u126 126),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u12 Z1427 12),Z2574,(R Z4339 u103 103)⟩,⟨⟨(R u12 Z568 12),(R Z6798 u40 40),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1770,(R u113 Z2939 113),(R Z4688 u126 126)⟩,⟨⟨Z1005,(R (R Z7230 u24 24) u40 40),Z1005,Z1005⟩,(R Z1998 u40 40),Z3373,(R (R Z5322 u84 84) u112 112)⟩,⟨⟨(R u93 Z1281 93),(R Z7639 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2263 u60 60),Z3716,(R Z5481 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5535 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R (R Z7705 u40 40) u108 108),Z1347,Z1347⟩,(R u45 Z2337 45),Z3800⟩,⟨⟨(R Z272 u14 14),(R Z5732 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,(R u29 Z1504 29),(R u113 Z2617 113),Z4487⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z6856 u40 40) u108 108),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,Z1838,(R u124 Z3029 124),(R Z4814 u72 72)⟩,⟨⟨(R Z1118 u24 24),(R Z7494 u108 108),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2151,Z3506,(R (R Z5377 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5579 u112 112) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z7789,Z1380,Z1380⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨Z354,(R Z5797 u112 112),Z354,Z354⟩,Z1659,Z2734,(R Z4559 u103 103)⟩,⟨⟨Z927,(R (R Z6974 u24 24) u40 40),Z927,Z927⟩,(R Z1870 u108 108),(R u124 Z3093 124),(R (R Z4847 u72 72) u126 126)⟩,⟨⟨Z1146,(R Z7541 u40 40),Z1146,Z1146⟩,Z2187,Z3614,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5630 u103 103) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1409 u95 95),(R u49 Z2528 49),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R u78 Z503 78),(R Z6001 u108 108),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1750,(R u127 Z2828 127),(R (R Z4631 u103 103) u112 112)⟩,⟨⟨(R Z984 u84 84),(R Z7112 u24 24),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1956,Z3328,(R (R Z4876 u72 72) u103 103)⟩,⟨⟨(R Z1195 u95 95),(R Z7581 u108 108),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R (R Z2238 u108 108) u111 111),Z3651,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5693 u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u29 Z1468 29),(R u49 Z2578 49),(R Z4391 u103 103)⟩,⟨⟨(R u12 Z575 12),(R Z6811 u108 108),(R u12 Z575 12),(R u12 Z575 12)⟩,Z1799,Z2964,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z1015 u24 24),(R (R Z7265 u40 40) u108 108),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z2002 u40 40),Z3385,(R (R Z5335 u84 84) u112 112)⟩,⟨⟨(R u93 Z1293 93),(R Z7647 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2301 45),Z3733,(R Z5494 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5515,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R (R Z7661 u24 24) u40 40),Z1327,Z1327⟩,(R u45 Z2310 45),Z3760⟩,⟨⟨(R u1 Z195 1),(R (R Z5712 u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1474 29),(R u49 Z2590 49),Z4443⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6824 u24 24),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R Z1817 u103 103),(R u124 Z2976 124),(R Z4799 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z7332 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3399,(R (R Z5350 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5551 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R Z7733 u40 40),Z1354,Z1354⟩,(R u45 Z2384 45),Z3829⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u93 (R u78 Z1532 78) 93),(R Z2652 u60 60),(R Z4519 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6863 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1850,(R u124 Z3035 124),(R (R Z4824 u72 72) u126 126)⟩,⟨⟨Z1125,(R (R Z7505 u24 24) u108 108),Z1125,Z1125⟩,Z2161,Z3534,(R (R Z5398 u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5599 u96 96),Z88,Z88⟩,⟨Z1385,(R (R Z7801 u40 40) u108 108),Z1385,Z1385⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨(R u65 Z434 65),(R Z5817 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2770,(R Z4584 u126 126)⟩,⟨⟨(R Z933 u84 84),(R (R Z7009 u40 40) u108 108),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z1906 109),(R Z3180 u64 64),(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R Z1171 u24 24),Z7559,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2199,Z3619,(R Z5435 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5654 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1415,(R u113 Z2552 113),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R u79 Z550 79),(R Z6543 u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1755,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z4655 u112 112)⟩,⟨⟨Z992,(R Z7149 u40 40),Z992,Z992⟩,Z1971,Z3339,(R (R Z4887 u72 72) u126 126)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z7625,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,Z2247,Z3679,(R (R Z5459 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1335,(R (R Z7665 u24 24) u40 40),Z1335,Z1335⟩,(R u109 Z2322 109),Z3764⟩,⟨⟨(R u65 Z232 65),(R Z5719 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1483 29),(R u113 Z2604 113),(R Z4452 u112 112)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6839,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1822,(R Z2997 u126 126),(R Z4804 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z7338 u24 24),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2116 109),Z3488,(R (R Z5361 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5557 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R (R Z7741 u40 40) u108 108),Z1358,Z1358⟩,(R (R Z2458 u16 16) u64 64),Z3842⟩,⟨⟨Z310,(R Z5769 u112 112),Z310,Z310⟩,(R u29 Z1564 29),(R u49 Z2687 49),(R Z4532 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6876,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1857,(R u128 (R u124 Z3079 124) 128),(R Z4832 u72 72)⟩,⟨⟨Z1135,(R Z7510 u24 24),Z1135,Z1135⟩,Z2180,Z3564,(R (R (R Z5410 u84 84) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5606 u96 96) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,Z7844,Z1395,Z1395⟩,(R u113 Z2521 113),Z3881⟩,⟨⟨(R u65 Z452 65),(R (R Z5826 u103 103) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1712,(R (R Z2784 u120 120) u126 126),(R Z4603 u112 112)⟩,⟨⟨Z953,Z7042,Z953,Z953⟩,Z1943,(R u128 (R u127 Z3242 127) 128),(R Z4861 u72 72)⟩,⟨⟨Z1178,(R (R Z7570 u24 24) u40 40),Z1178,Z1178⟩,Z2209,Z3639,(R Z5441 u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5667 u112 112),Z141,Z141⟩,(R u12 Z1421 12),(R u113 Z2556 113),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u79 Z557 79),(R Z6756 u40 40),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1762,(R u49 Z2895 49),(R Z4675 u112 112)⟩,⟨⟨Z999,(R Z7207 u40 40),Z999,Z999⟩,Z1975,Z3353,(R Z5314 u84 84)⟩,⟨⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R Z7636 u24 24) u108 108),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,(R u12 Z2255 12),Z3688,Z5475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5530 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1343,(R Z7680 u24 24),Z1343,Z1343⟩,(R u45 Z2331 45),Z3793⟩,⟨⟨Z263,(R (R Z5726 u96 96) u103 103),Z263,Z263⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u113 Z2614 113),Z4475⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z6849 u108 108),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z1832,(R (R Z3024 u60 60) u63 63),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1114,Z7390,Z1114,Z1114⟩,Z2136,Z3498,(R (R (R Z5368 u84 84) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5570 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,(R (R Z7769 u40 40) u108 108),Z1369,Z1369⟩,(R u49 Z2493 49),Z3854⟩,⟨⟨(R u79 Z340 79),(R Z5790 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2720 113),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z907,(R Z6951 u40 40),Z907,Z907⟩,(R Z1866 u108 108),(R u124 Z3087 124),(R Z4840 u72 72)⟩,⟨⟨Z1143,(R Z7531 u40 40),Z1143,Z1143⟩,(R Z2184 u108 108),Z3589,(R Z5423 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5623 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1406,(R u49 Z2525 49),(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R u78 Z491 78),(R (R Z5845 u112 112) u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1736,(R u56 Z2791 56),(R Z4624 u103 103)⟩,⟨⟨Z979,(R Z7107 u24 24),Z979,Z979⟩,Z1951,Z3319,(R Z4870 u72 72)⟩,⟨⟨Z1187,(R Z7575 u24 24),Z1187,Z1187⟩,Z2230,Z3645,Z5448⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5681 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u12 Z1430 12),Z2575,(R Z4350 u112 112)⟩,⟨⟨(R u12 Z569 12),(R Z6799 u108 108),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1771,(R Z2942 u125 125),(R (R Z4701 u112 112) u126 126)⟩,⟨⟨Z1009,(R (R Z7231 u24 24) u108 108),Z1009,Z1009⟩,(R Z1999 u40 40),Z3375,(R (R Z5325 u84 84) u126 126)⟩,⟨⟨(R u93 Z1286 93),(R Z7640 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2297 45),Z3719,(R Z5482 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5536 u96 96),Z35,Z35⟩,⟨Z1348,(R Z7706 u40 40),Z1348,Z1348⟩,(R u109 Z2360 109),Z3823⟩,⟨⟨(R u78 Z281 78),(R (R Z5733 u96 96) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u29 Z1505 29),Z2626,(R Z4495 u112 112)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z6857 u40 40),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,(R Z1840 u40 40),(R u127 (R u124 Z3030 124) 127),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R Z1119 u24 24),(R Z7501 u24 24),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2156,Z3512,(R (R Z5380 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5587 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1381,(R (R Z7797 u40 40) u108 108),Z1381,Z1381⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5800 u126 126),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u49 (R u1 Z1669 1) 49),(R u56 Z2748 56),Z4567⟩,⟨⟨Z929,(R (R Z6975 u24 24) u108 108),Z929,Z929⟩,Z1871,(R u128 (R u124 Z3096 124) 128),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1147,(R Z7542 u40 40),Z1147,Z1147⟩,(R Z2188 u108 108),Z3615,(R Z5429 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5633 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1411 u95 95),(R u49 Z2530 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u78 Z504 78),(R Z6003 u108 108),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1751,(R u127 Z2831 127),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨(R Z985 u84 84),(R Z7120 u40 40),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1961,Z3331,(R (R Z4877 u72 72) u103 103)⟩,⟨⟨(R Z1196 u95 95),(R Z7589 u40 40),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R (R Z2240 u108 108) u111 111),Z3656,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5696 u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u29 Z1469 29),(R u49 Z2579 49),(R Z4403 u112 112)⟩,⟨⟨(R u12 Z580 12),(R Z6818 u24 24),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1800,Z2965,(R (R Z4787 u72 72) u84 84)⟩,⟨⟨Z1042,(R Z7269 u40 40),Z1042,Z1042⟩,Z2003,Z3392,(R (R Z5338 u84 84) u126 126)⟩,⟨⟨Z1304,(R (R Z7652 u24 24) u40 40),Z1304,Z1304⟩,(R u45 Z2302 45),Z3735,(R (R Z5501 u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18073 ok18073)
