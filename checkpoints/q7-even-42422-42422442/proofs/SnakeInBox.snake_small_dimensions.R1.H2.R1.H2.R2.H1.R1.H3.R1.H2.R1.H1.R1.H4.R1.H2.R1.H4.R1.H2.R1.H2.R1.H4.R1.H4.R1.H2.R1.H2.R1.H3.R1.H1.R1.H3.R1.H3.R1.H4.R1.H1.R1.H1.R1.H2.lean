import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s24857 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 112162400469008) (lf 90119) (lf 90119)) (node (lf 1548459) (lf 131952670539854) (lf 1548459) (lf 1548459)) (node (lf 193520556802136) (lf 123153624596558) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440927) (lf 675618015336906766) (lf 3440927) (lf 3440927))) (node (node (lf 1225005488064790536) (lf 123156577386524) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 98531217821735768159698950) (lf 1008900880974069804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 738675560569667598) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 8707755012281399296048) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 1080976068271767580) (lf 1368103) (lf 1368103)) (node (lf 12322848423038629232654) (lf 12215287932) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 114361021718576) (lf 1974385) (lf 1974385)) (lf 116553870237724)) (node (node (lf 131403384938639) (lf 8855337962174994251806) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 123157517140064) (lf 5973401673) (lf 5973401673)) (node (lf 974937) (lf 1130538762373087342) (lf 974937) (lf 974937)) (lf 116553869918224))) (node (node (node (lf 4764803079) (lf 918844280247222288) (lf 4764803079) (lf 4764803079)) (node (lf 8389107741) (lf 7379481350381815316524) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 698134917183275016) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 675621313871790100) (lf 3457327) (lf 3457327))) (node (node (lf 188437) (lf 100067235446812) (lf 188437) (lf 188437)) (node (lf 57729259970569) (lf 900818893198131246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 114359612375060) (lf 16040943787) (lf 16040943787)) (node (lf 3342697) (lf 1044949475913433156) (lf 3342697) (lf 3342697))) (node (node (lf 128104447402121) (lf 1080987063388209180) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 963882482523619404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057856721) (lf 1130531062973005892) (lf 132507057856721) (lf 132507057856721)) (lf 86869740642334)) (node (node (lf 97318524526761) (lf 105564660367404) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810643) (lf 1080976073640771660) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 8707538817509052563464) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 86869740339216))) (node (node (node (lf 15944059559947) (lf 1080980466318344208) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819226783) (lf 98967590240300) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 85221278679048) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 7305658333195195957270) (lf 3293511) (lf 3293511))) (node (node (lf 10478164998020038606868) (lf 116560312827932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8560226109437932765320) (lf 100067236085806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 1130534358420930582) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375485) (lf 127557308317784) (lf 3375485) (lf 3375485))) (node (node (lf 128654538801323) (lf 864785697058684958) (lf 128654538801323) (lf 128654538801323)) (node (lf 134705007206597) (lf 1008923976355545174) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1130534361642156102) (lf 16309182643) (lf 16309182643)) (lf 117660629778499)) (node (node (lf 99517816152213) (lf 12886376616) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 131954281250928) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 1098992667415445512) (lf 3195139) (lf 3195139)) (lf 105564659351568))) (node (node (node (lf 43432789794827) (lf 105563719712796) (lf 43432789794827) (lf 43432789794827)) (node (lf 117111747322053) (lf 1080969475228827692) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 792718755963994124) (lf 15638257863) (lf 15638257863)) (node (lf 3162451) (lf 9076861023945032040484) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 109964048269340) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 1080959575597367342) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 792724804284579878) (lf 69826438324271) (lf 69826438324271)) (node (lf 109955995164688) (lf 9076861061328427384936) (lf 109955995164688) (lf 109955995164688))) (node (node (lf 8707709974640019669132) (lf 98966650716190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 12886392956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 127553751547992) (lf 140204310421687) (lf 140204310421687)) (lf 116556554731587)) (node (node (lf 855784546461073558) (lf 12886278222) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 954875279510765644) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 792710506137124876) (lf 3244301) (lf 3244301)) (lf 963865983540641808)))) (node (node (node (node (lf 1351817) (lf 123157516910608) (lf 1351817) (lf 1351817)) (node (lf 1564843) (lf 116559507849300) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 963886876812034132) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 936845489046159374) (lf 3178789) (lf 3178789))) (node (node (lf 46731190509587) (lf 783720896249823260) (lf 46731190509587) (lf 46731190509587)) (node (lf 15436677319) (lf 7896161321232462676012) (lf 15436677319) (lf 15436677319)) (node (lf 132506789159081) (lf 891797947900542990) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490145) (lf 1071971072335527984) (lf 3490145) (lf 3490145))) (node (node (lf 100617059377319) (lf 123151745400860) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178579145) (lf 116561118920788) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 1044931880975925296) (lf 62129722695729) (lf 62129722695729)) (lf 8322048028)) (node (node (lf 8781505959783715651726) (lf 8855355976573503766558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288981) (lf 918844288031883336) (lf 6510288981) (lf 6510288981)) (node (lf 860249) (lf 936826796945555464) (lf 860249) (lf 860249)) (lf 8321728528))) (node (node (node (lf 2617434119) (lf 109959484866576) (lf 2617434119) (lf 2617434119)) (node (lf 105565801316524) (lf 7895990184446622285868) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315693637) (lf 738675560167014408) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 936856484565254164) (lf 3391803) (lf 3391803))) (node (node (lf 729111) (lf 95662746484764) (lf 729111) (lf 729111)) (node (lf 12101532535098123534344) (lf 963869287981432878) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930667) (lf 1044920335634071572) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211631) (lf 1044942872669519940) (lf 3211631) (lf 3211631))) (node (node (lf 128104984289417) (lf 1144046255204073500) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 1144026467618766924) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 1130534361507938372) (lf 16175145169) (lf 16175145169)) (lf 1144008871808172067)) (node (node (lf 132503030849705) (lf 1008900885806055468) (lf 132503030849705) (lf 132503030849705)) (node (lf 1827027) (lf 117660629778510) (lf 1827027) (lf 1827027)) (node (lf 17114783983) (lf 936845488643506184) (lf 17114783983) (lf 17114783983)) (lf 12080971792))) (node (node (node (lf 42333143965709) (lf 1080981565829988368) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581245) (lf 918834391085056044) (lf 1581245) (lf 1581245)) (node (lf 7449944167) (lf 1062934733338279944) (lf 7449944167) (lf 7449944167)) (node (lf 3457353) (lf 882787996242837526) (lf 3457353) (lf 3457353))) (node (node (lf 10551960982613777399830) (lf 12080611356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 954868685796442158) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 792723704772952100) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3473789) (lf 135253889826904) (lf 3473789) (lf 3473789))) (node (node (lf 59926672416781) (lf 7895981169550786134046) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364884) (lf 1080987067951743072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 13959364635) (lf 8389566549) (lf 8389566549)) (lf 109956397858883)) (node (node (lf 134702322458773) (lf 131953476305008) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 1144024264971239496) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211)) (lf 954857684640038928))) (node (node (node (lf 11678236815) (lf 1080950779503951900) (lf 11678236815) (lf 11678236815)) (node (lf 14295834821) (lf 900814488709169196) (lf 14295834821) (lf 14295834821)) (node (lf 16040911015) (lf 1130512367516958732) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 936857585284857894) (lf 3391829) (lf 3391829))) (node (node (lf 160531650748450) (lf 117660629778460) (lf 160531650748450) (lf 160531650748450)) (node (lf 121510062301325) (lf 954858786836348974) (lf 121510062301325) (lf 121510062301325)) (node (lf 61029808201775) (lf 114360350629926) (lf 61029808201775) (lf 61029808201775)) (lf 117653516083216)) (node (node (lf 61026184060967) (lf 963870386419318814) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553951430) (lf 1144024268729729096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 130852286480472) (lf 140204310192311) (lf 140204310192311)) (lf 131949717749827)) (node (node (lf 1107989974220062870) (lf 131954281611376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321431) (lf 9371909871923351961676) (lf 15101321431) (lf 15101321431)) (node (lf 3440913) (lf 114358605250572) (lf 3440913) (lf 3440913)) (lf 12886376464)))) (node (node (node (node (lf 1613965) (lf 109964048269328) (lf 1613965) (lf 1613965)) (node (lf 1466523) (lf 1080987067146436704) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1144030862041382996) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1044949472289554446) (lf 3326245) (lf 3326245))) (node (node (lf 1237015) (lf 918828887084204060) (lf 1237015) (lf 1237015)) (node (lf 48933166964805) (lf 8855401020266358947884) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 1062934733740933134) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195235) (lf 1062946276331159600) (lf 3195235) (lf 3195235))) (node (node (lf 126455515512999) (lf 1008922871206674460) (lf 126455515512999) (lf 126455515512999)) (node (lf 123159329734856) (lf 139650863104126) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792527921200) (lf 1130538758212337712) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 98966650249246)) (node (node (lf 26941189365777) (lf 8265096195010743402526) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510288969) (lf 1008916280579457096) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 936830095480487944) (lf 2089211) (lf 2089211)) (lf 98966649946128))) (node (node (node (lf 1140924423) (lf 112158508154896) (lf 1140924423) (lf 1140924423)) (node (lf 8523341855) (lf 9371729710346070769708) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 792718755695558664) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1062930883168370708) (lf 3178821) (lf 3178821))) (node (node (lf 729097) (lf 1080959575597105180) (lf 729097) (lf 729097)) (node (lf 128107132035271) (lf 1144013273076580398) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 1130534358286712852) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457393) (lf 114362497564742) (lf 3457393) (lf 3457393))) (node (node (lf 1044928033423917192) (lf 105564391850014) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 131953475846222) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 138002669551686) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 139650057355331)) (node (node (lf 132504104607917) (lf 105564794585134) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728715) (lf 963886881375436884) (lf 1728715) (lf 1728715)) (node (lf 17114603713) (lf 882780299661443080) (lf 17114603713) (lf 17114603713)) (lf 116559507521552))) (node (node (node (lf 9887797121270329483274) (lf 123153624596496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 614467) (lf 1008906383632629804) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130537656016338952) (lf 7986864231) (lf 7986864231)) (node (lf 3391821) (lf 8707908120375079010326) (lf 3391821) (lf 3391821))) (node (node (lf 8191210140077751713934) (lf 112162400469020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15705145547) (lf 900815591307804718) (lf 15705145547) (lf 15705145547)) (node (lf 1067481769849749676) (lf 90170356072484) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3383707) (lf 1108013065641574504) (lf 3383707) (lf 3383707))) (node (node (lf 97318390292645) (lf 7895990176750040891422) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1144046258828066928) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 127557308735592) (lf 134706416615604) (lf 134706416615604)) (lf 1144024264971190339)) (node (node (lf 1098977826827436180) (lf 112162401222732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 9371954905720602493000) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 639588118806249484) (lf 3482023) (lf 3482023)) (lf 1144008871808172048))) (node (node (node (lf 11678236815) (lf 12080971804) (lf 11678236815) (lf 11678236815)) (node (lf 1026937276964864197) (lf 918828887218683948) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9076870068535266164902) (lf 137998105247756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424599) (lf 1098992669428711462) (lf 3424599) (lf 3424599))) (node (node (lf 11611218085) (lf 109956397858844) (lf 11611218085) (lf 11611218085)) (node (lf 8117504253868195217548) (lf 9371909855430677545006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058031) (lf 1062940781927301158) (lf 132507192058031) (lf 132507192058031)) (lf 139646432993296)) (node (node (lf 91277957880799342247591950) (lf 918839887703670814) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1108007568553853078) (lf 1144026467752984652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144050111280234678) (lf 1062977065811017832) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 94560953008144)) (node (node (lf 499739) (lf 954873083440300104) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 1144026463994871884) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1062926485121859596) (lf 3375389) (lf 3375389)) (lf 116560312827920)))) (node (node (node (node (lf 882795696851353736) (lf 117660629778448) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 2056347) (lf 139649252049020) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1144031961553010774) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1071934784022446094) (lf 3309863) (lf 3309863))) (node (node (lf 14362591383) (lf 1080958476085461020) (lf 14362591383) (lf 14362591383)) (node (lf 48933166964745) (lf 1008900882853265452) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 747682760227078164) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 936857587298123844) (lf 3342691) (lf 3342691))) (node (node (lf 92919941079177) (lf 1008923970718318620) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 1008916279774150728) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 138002669535300) (lf 16175194345) (lf 16175194345)) (lf 86866653634590)) (node (node (lf 1369155862660497452) (lf 963857189998084126) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 761939) (lf 112163071574092) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 6493929528659879837704) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 86866653331472))) (node (node (node (lf 13423149193) (lf 131948912164880) (lf 13423149193) (lf 13423149193)) (node (lf 17114341567) (lf 954862088592457772) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 891797947497889800) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 7305649325995941199894) (lf 3342661) (lf 3342661))) (node (node (lf 221195) (lf 12886376476) (lf 221195) (lf 221195)) (node (lf 128106595131529) (lf 954863188238303278) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 882787998591647766) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424633) (lf 1098992671576195142) (lf 3424633) (lf 3424633))) (node (node (lf 3154485291) (lf 954855490583167006) (lf 3154485291) (lf 3154485291)) (node (lf 102762089264516544363790356) (lf 1008922876843917396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1130531063107223622) (lf 16443662547) (lf 16443662547)) (lf 109964048269379)) (node (node (lf 12282405043) (lf 1080959579355742254) (lf 12282405043) (lf 12282405043)) (node (lf 1663131) (lf 1080981571198910550) (lf 1663131) (lf 1663131)) (node (lf 17047486656) (lf 891787498916200456) (lf 17047486656) (lf 17047486656)) (lf 139649252048912))) (node (node (node (lf 43431850270727) (lf 92369580179484) (lf 43431850270727) (lf 43431850270727)) (node (lf 11953868503918762827842) (lf 918839888643194924) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 7986798631) (lf 698139315498287116) (lf 7986798631) (lf 7986798631)) (node (lf 3359055) (lf 9076689887159191650340) (lf 3359055) (lf 3359055))) (node (node (lf 15033958558) (lf 123157516910620) (lf 15033958558) (lf 15033958558)) (node (lf 12249124504285601153092) (lf 918829989817319470) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826572574799) (lf 1130533259848810532) (lf 69826572574799) (lf 69826572574799)) (node (lf 86865915133968) (lf 1062977062656868440) (lf 86865915133968) (lf 86865915133968))) (node (node (lf 6936768500368374268044) (lf 954862087652933662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426781003847) (lf 12886392910) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 130855843618926) (lf 2023543) (lf 2023543)) (lf 117653516173379)) (node (node (lf 135801968418983) (lf 12215189628) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 963882476215320652) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 9076536751577721241612) (lf 3211529) (lf 3211529)) (lf 900815587817930768))) (node (node (node (lf 26939175837705) (lf 112161460944924) (lf 26939175837705) (lf 26939175837705)) (node (lf 56630687948871) (lf 918828890305691692) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161865) (lf 1071941932861472780) (lf 7584161865) (lf 7584161865)) (node (lf 3391835) (lf 936856486444302384) (lf 3391835) (lf 3391835))) (node (node (lf 15369314469) (lf 1144024264971190300) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898083468) (lf 12886393012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144046262788374758) (lf 1130538757541249062) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 12214362140)) (node (node (lf 131403519221927) (lf 105563720482846) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973401685) (lf 1080981570527821910) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 1130538761970434152) (lf 7986913385) (lf 7986913385)) (lf 12885131280)) (node (node (lf 1007679) (lf 1008918477992099916) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 1144030862041055310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 936830095883141134) (lf 3490077) (lf 3490077)) (lf 12080611344))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214452240) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1548443) (lf 11275305038) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 131949717749838) (lf 15101321425) (lf 15101321425)) (node (lf 3473695) (lf 8781325797102559870990) (lf 3473695) (lf 3473695))) (node (node (lf 1543675923) (lf 131952670539804) (lf 1543675923) (lf 1543675923)) (node (lf 127008023060679) (lf 1080958476085739564) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 747682759824424974) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408225) (lf 114361021169712) (lf 3408225) (lf 3408225))) (node (node (lf 1324114368627269666) (lf 112158508154908) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12322920488879339945998) (lf 109964049154120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 138002669371440) (lf 62129856946281) (lf 62129856946281)) (lf 117653516083228)) (node (node (lf 7010555477762724118670) (lf 900806795214782494) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973401673) (lf 1144037462869262432) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 1130538762775740532) (lf 7852597337) (lf 7852597337)) (lf 117653515763728))) (node (node (node (lf 1543626759) (lf 109956397858832) (lf 1543626759) (lf 1543626759)) (node (lf 12953559221) (lf 7527055302971760164908) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 1130480481410842632) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 936838892378947604) (lf 3211569) (lf 3211569))) (node (node (lf 5972877333) (lf 105564793585692) (lf 5972877333) (lf 5972877333)) (node (lf 57730333745161) (lf 918833291707645998) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 138002669142036) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 1062963874422947908) (lf 3178861) (lf 3178861))) (node (node (lf 97318121808009) (lf 123153624596508) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 1008918478797406284) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 1062957274601717828) (lf 132507057856689) (lf 132507057856689)) (lf 1144001175226966046)) (node (node (lf 106114751783085) (lf 900814494748966956) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810635) (lf 112163071950924) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 936838891573641224) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144001175226662928))) (node (node (node (lf 24740957888523) (lf 116556554731536) (lf 24740957888523) (lf 24740957888523)) (node (lf 17114325167) (lf 1144013272942362668) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 137997836812296) (lf 16443547813) (lf 16443547813)) (node (lf 3375433) (lf 8781397859094644441110) (lf 3375433) (lf 3375433))) (node (node (lf 10478164998020038606860) (lf 117659824472092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1044945627757707400) (lf 1144014372588208174) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 1130538756467507222) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391869) (lf 129756331606104) (lf 3391869) (lf 3391869))) (node (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 1080981570393604182) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1098987171132375110) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131954281152579)) (node (node (lf 134702322573461) (lf 109963243749448) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 139650862661756) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 1107999866670202888) (lf 3219847) (lf 3219847)) (lf 900814488306286608))) (node (node (node (lf 43433863667727) (lf 900806791724777500) (lf 43433863667727) (lf 43433863667727)) (node (lf 125907840344261) (lf 105564660006956) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1130500272888872972) (lf 15638257831) (lf 15638257831)) (node (lf 3277139) (lf 936845490656772134) (lf 3277139) (lf 3277139))) (node (node (lf 352291) (lf 112163071557660) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 95665833754670) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076637231) (lf 1130511269750145062) (lf 61030076637231) (lf 61030076637231)) (node (lf 5234778128) (lf 9076870070726705397868) (lf 5234778128) (lf 5234778128))) (node (node (lf 8707709976289488437388) (lf 105565331374110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215052822) (lf 109963377229896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805995245751) (lf 138004279394392) (lf 135805995245751) (lf 135805995245751)) (lf 117656066375747)) (node (node (lf 1107989974220161190) (lf 116561118822484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523604047) (lf 9371900864724097204300) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 8707655913298387664908) (lf 3244303) (lf 3244303)) (lf 1080959575597105168)))) (node (node (node (node (lf 1613961) (lf 131953610063888) (lf 1613961) (lf 1613961)) (node (lf 1564827) (lf 1008923975550238806) (lf 1564827) (lf 1564827)) (node (lf 1843409) (lf 1008922873085821012) (lf 1843409) (lf 1843409)) (node (lf 3195173) (lf 792711605648752654) (lf 3195173) (lf 3195173))) (node (node (lf 5704491029) (lf 98967589584924) (lf 5704491029) (lf 5704491029)) (node (lf 126458200129735) (lf 8855392013067104190508) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080992019110461640) (lf 114359612325902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3514795) (lf 1098992670099800112) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 131948912164892) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353741) (lf 117660630548566) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171752) (lf 1062946279485440048) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 139646432993308)) (node (node (lf 8781505959783715618958) (lf 918821193724297246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385289) (lf 109964048318536) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 639585919782993928) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 139646432673808))) (node (node (node (lf 4764917767) (lf 1144024264971190288) (lf 4764917767) (lf 4764917767)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1130493675550572552) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 114359142121492) (lf 3506491) (lf 3506491))) (node (node (lf 172041) (lf 954858784151683100) (lf 172041) (lf 172041)) (node (lf 12101532535098123517960) (lf 1008905284255219758) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68726792478765) (lf 1130531059751780372) (lf 68726792478765) (lf 68726792478765)) (node (lf 3285391) (lf 1062957271447437380) (lf 3285391) (lf 3285391))) (node (node (lf 792726454291169416) (lf 139646433460252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 64327135158341) (lf 116560312827982) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175145137) (lf 1107993270875504708) (lf 16175145137) (lf 16175145137)) (lf 98967723819043)) (node (node (lf 132504104607919) (lf 1080958479844114476) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827019) (lf 131954281152590) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 792708307113869320) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 12886278160))) (node (node (node (lf 42334217707533) (lf 117656066375696) (lf 42334217707533) (lf 42334217707533)) (node (lf 1581233) (lf 100067101491244) (lf 1581233) (lf 1581233)) (node (lf 7986815079) (lf 1130533257969762312) (lf 7986815079) (lf 7986815079)) (node (lf 3162443) (lf 114359276339222) (lf 3162443) (lf 3162443))) (node (node (lf 10551960982613777399822) (lf 139650057355292) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 963875885051199534) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 1130500274499485732) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506557) (lf 1062977069367787624) (lf 3506557) (lf 3506557))) (node (node (lf 59926403915789) (lf 864786796570329118) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 123157382922336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 13959913560) (lf 134706483601589) (lf 134706483601589)) (lf 963880277192015939)) (node (node (lf 846776247694688404) (lf 12080971900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241755165) (lf 954873080487510088) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9003074032256896827400) (lf 3350935) (lf 3350935)) (lf 963864884028997648))) (node (node (node (lf 1294479) (lf 86869740339228) (lf 1294479) (lf 1294479)) (node (lf 15369576645) (lf 7822320301741961707564) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 114359612309516) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 114360350081062) (lf 3424597) (lf 3424597))) (node (node (lf 1315106069726666786) (lf 131954281152540) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 130306155323533) (lf 9371900848231422787630) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 91269867700262) (lf 69826438094895) (lf 69826438094895)) (lf 123151745310736)) (node (node (lf 61026184060943) (lf 1080963976731164702) (lf 61026184060943) (lf 61026184060943)) (node (lf 999917328870719638) (lf 963882482657837132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 138004682096728) (lf 135805189939383) (lf 135805189939383)) (lf 139646433460291)) (node (node (lf 9076653868811560468630) (lf 12886278268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 8855446073854818779212) (lf 17114603743) (lf 17114603743)) (node (lf 3457297) (lf 1044949472155336716) (lf 3457297) (lf 3457297)) (lf 109963242962960)))) (node (node (node (node (lf 1351829) (lf 112163071557648) (lf 1351829) (lf 1351829)) (node (lf 2056371) (lf 123156577615968) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1008923972597448790) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 1071971070053826574) (lf 3162407) (lf 3162407))) (node (node (lf 5838725143) (lf 94563234840604) (lf 5838725143) (lf 5838725143)) (node (lf 57729259987013) (lf 963864886579478572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 1071941932995690510) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3228003) (lf 1071953475720118320) (lf 3228003) (lf 3228003))) (node (node (lf 126456052383911) (lf 1080980466318344220) (lf 126456052383911) (lf 126456052383911)) (node (lf 131955422757064) (lf 109963243012168) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107241) (lf 891820488761327684) (lf 132507192107241) (lf 132507192107241)) (lf 105563720015902)) (node (node (lf 62125695688749) (lf 8855392005370522796062) (lf 62125695688749) (lf 62125695688749)) (node (lf 794713) (lf 1080973874617516104) (lf 794713) (lf 794713)) (node (lf 2056435) (lf 666607517547266056) (lf 2056435) (lf 2056435)) (lf 100066161573904))) (node (node (node (lf 4899086345) (lf 1144026463994478608) (lf 4899086345) (lf 4899086345)) (node (lf 12953575607) (lf 900818893063913516) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1130500272620437512) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 1098959680724205588) (lf 3195205) (lf 3195205))) (node (node (lf 1261056275651919880) (lf 95665833492508) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 114912455614601) (lf 900819992709759022) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429613) (lf 1130494776001740822) (lf 68726792429613) (lf 68726792429613)) (node (lf 3482023) (lf 1044949476047650886) (lf 3482023) (lf 3482023))) (node (node (lf 1044931881915957384) (lf 900812295054622750) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 64327403610133) (lf 12080611406) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 108862053744710) (lf 7986913395) (lf 7986913395)) (lf 12886392899)) (node (node (lf 1080961229026328744) (lf 900815594260594734) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2056403) (lf 1080980471687282772) (lf 2056403) (lf 2056403)) (node (lf 16175079617) (lf 8560172030501967134728) (lf 16175079617) (lf 16175079617)) (lf 117659019165712))) (node (node (node (lf 13758734477) (lf 131949717749776) (lf 13758734477) (lf 13758734477)) (node (lf 680003) (lf 1080963977670688812) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1107970729612066824) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 7305703376888051138596) (lf 3457357) (lf 3457357))) (node (node (lf 15101075615) (lf 12214452252) (lf 15101075615) (lf 15101075615)) (node (lf 1679437) (lf 9371846805035894243374) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 137999715860516) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408255) (lf 1071986467645800556) (lf 3408255) (lf 3408255))) (node (node (lf 95119232770189) (lf 100067639017502) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426915254343) (lf 139650057355388) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416484532) (lf 138004280246376) (lf 134706416484532) (lf 134706416484532)) (lf 112155421147203)) (node (node (lf 9002857884217955877012) (lf 116560447733844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 1080973870054113352) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795)) (lf 98967723819024))) (node (node (node (lf 9346855575561) (lf 12215189532) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1044920335097200652) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 1107999868683468838) (lf 3473751) (lf 3473751))) (node (node (lf 125905692598437) (lf 954873077803057180) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707800064226900869260) (lf 1008901982364893230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735727) (lf 1130533259983028262) (lf 140203907735727) (lf 140203907735727)) (lf 86865915133980)) (node (node (lf 91277957943850287122169870) (lf 105563720106014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 116560447045710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 1130533264412213352) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 95660598853648)) (node (node (lf 1007677) (lf 109962438082632) (lf 1007677) (lf 1007677)) (node (lf 17114587295) (lf 963886874261880910) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 9076842996352382992396) (lf 3391773) (lf 3391773)) (lf 117659824472080)))) (node (node (node (node (lf 1006706695) (lf 131954281152528) (lf 1006706695) (lf 1006706695)) (node (lf 9224227824150015983770) (lf 810743601981407276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 133056612319460) (lf 1080987064193646688) (lf 133056612319460) (lf 133056612319460)) (node (lf 3391789) (lf 9076861011850404134926) (lf 3391789) (lf 3391789))) (node (node (lf 14362787991) (lf 94566321848348) (lf 14362787991) (lf 14362787991)) (node (lf 57729259986953) (lf 9371954890327439704108) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 792718756500865044) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 891820484265033796) (lf 3178857) (lf 3178857))) (node (node (lf 128104447402149) (lf 1080981565829988380) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 1080973873812209736) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 107762542116932) (lf 132507192074449) (lf 132507192074449)) (lf 954849988058832926)) (node (node (lf 11216124826914795126800) (lf 1080950780309930014) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 761931) (lf 954875284074168396) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 7305586267904576503816) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 954849988058529808))) (node (node (node (lf 1006739467) (lf 8322138128) (lf 1006739467) (lf 1006739467)) (node (lf 12819292335) (lf 963869287847215148) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1130512367248523272) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 738672808166719510) (lf 3162439) (lf 3162439))) (node (node (lf 1302683) (lf 109963242962972) (lf 1302683) (lf 1302683)) (node (lf 128107132035209) (lf 963870387493060654) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 85222218203158) (lf 132507057873101) (lf 132507057873101)) (node (lf 3449251) (lf 1107999870830952518) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 92369580949534) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 1080980470881976404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1062958374113345606) (lf 16443662515) (lf 16443662515)) (lf 112163071557699)) (node (node (lf 16308936883) (lf 95668786921518) (lf 16308936883) (lf 16308936883)) (node (lf 9224371956932425629850) (lf 117660630089814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16107962560) (lf 114358336815112) (lf 16107962560) (lf 16107962560)) (lf 783720896249823248))) (node (node (node (lf 25840603766799) (lf 774706000279355420) (lf 25840603766799) (lf 25840603766799)) (node (lf 11953940561512800755778) (lf 105564659630124) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 738675560435449868) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 114360215863332) (lf 3408207) (lf 3408207))) (node (node (lf 15033958558) (lf 131953610063900) (lf 15033958558) (lf 15033958558)) (node (lf 12249052438445024641036) (lf 9371864819434403758126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826572574767) (lf 1071946881670430756) (lf 69826572574767) (lf 69826572574767)) (node (lf 94562496643088) (lf 1071984262045827160) (lf 94562496643088) (lf 94562496643088))) (node (node (lf 8707709976289488486564) (lf 963869286907691038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 116561118937172) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800691) (lf 138004682899566) (lf 8523800691) (lf 8523800691)) (lf 8322138179)) (node (node (lf 135801968418967) (lf 139650191917182) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1080976068271784012) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 8707610877302113878028) (lf 3293449) (lf 3293449)) (lf 918829986595848208))) (node (node (node (lf 1224988445433233416) (lf 11274928156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 47834057990151) (lf 9371864818334892130348) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040712) (lf 1098963530625744908) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440987) (lf 882802289893998640) (lf 3440987) (lf 3440987))) (node (node (lf 12148121765) (lf 112155421147164) (lf 12148121765) (lf 12148121765)) (node (lf 43435743043599) (lf 112162401321036) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796782) (lf 882802294390292528) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 12885450780)) (node (node (lf 96218744414351) (lf 900806792127774750) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401685) (lf 117659959001174) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 1071986464089030764) (lf 7986913369) (lf 7986913369)) (lf 109955994845200)) (node (node (lf 94905178124558540946620442) (lf 112161461338188) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1080981565829988430) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 666610816082149390) (lf 3522845) (lf 3522845)) (lf 139650057355280))))) (node (node (node (node (node (lf 1155209) (lf 116560447045648) (lf 1155209) (lf 1155209)) (node (lf 2056381) (lf 139649252048974) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1144046255204073550) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 936839991487938574) (lf 3490079) (lf 3490079))) (node (node (lf 1220629) (lf 11275304988) (lf 1220629) (lf 1220629)) (node (lf 126458200129735) (lf 94566322126892) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789388457) (lf 792718756098211854) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440993) (lf 1044949474571255856) (lf 3440993) (lf 3440993))) (node (node (lf 10847144907794593103878) (lf 1144026463994478620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 112163072409676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946225) (lf 96767425839152) (lf 62129856946225) (lf 62129856946225)) (lf 123151745310748)) (node (node (lf 8781505959783715651750) (lf 9371846796239801221150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 729175) (lf 131953610162288) (lf 729175) (lf 729175)) (node (lf 958569) (lf 936825697433911304) (lf 958569) (lf 958569)) (lf 123151744991248))) (node (node (node (lf 2617368583) (lf 954873077803057168) (lf 2617368583) (lf 2617368583)) (node (lf 12953559213) (lf 783720898397323308) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 698136016694919176) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 936845489448812564) (lf 3244337) (lf 3244337))) (node (node (lf 188425) (lf 900815587817930780) (lf 188425) (lf 188425)) (node (lf 12101532535098123534404) (lf 98967724081198) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023324234301610) (lf 85222083985428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 1098992671441977412) (lf 3244397) (lf 3244397))) (node (node (lf 128104984289445) (lf 1144037459110920220) (lf 128104984289445) (lf 128104984289445)) (node (lf 16309199059) (lf 1080976072835465292) (lf 16309199059) (lf 16309199059)) (node (lf 16175177937) (lf 1130533261996294212) (lf 16175177937) (lf 16175177937)) (lf 112161460944931)) (node (node (lf 132503030849709) (lf 918828893258481708) (lf 132503030849709) (lf 132503030849709)) (node (lf 2056413) (lf 1144026468424073292) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 7305658325498614562824) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 94569274638352))) (node (node (node (lf 42333143932939) (lf 1144030862041055248) (lf 42333143932939) (lf 42333143932939)) (node (lf 17114325151) (lf 105565331488812) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 1044920334828765192) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 792716003695263766) (lf 3408201) (lf 3408201))) (node (node (lf 1302559) (lf 123157382692892) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747592) (lf 918839888777412654) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057627309) (lf 747687708499165220) (lf 132507057627309) (lf 132507057627309)) (node (lf 3416479) (lf 130855843250264) (lf 3416479) (lf 3416479))) (node (node (lf 26941055082509) (lf 7527046288075924013086) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 117659824783446) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 1130537660177088582) (lf 2007157) (lf 2007157)) (lf 12885917763)) (node (node (lf 103915996881045) (lf 112162267005004) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 7822338331533634011208) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 1044909887320686600) (lf 3227907) (lf 3227907)) (lf 918828887084204048))) (node (node (node (lf 81604190059559036492267526) (lf 954849988058529820) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 13758963909) (lf 1144019870012129324) (lf 13758963909) (lf 13758963909)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527)) (node (lf 3342675) (lf 792724799788285990) (lf 3342675) (lf 3342675))) (node (node (lf 417827) (lf 12885540892) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 1144009971320078382) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 891803996086911014) (lf 69826438291535) (lf 69826438291535)) (lf 5235040272)) (node (node (lf 1433647) (lf 900819991636017182) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1008916279908368456) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 129752774836312) (lf 140204310323415) (lf 140204310323415)) (lf 1144031961552699459)) (node (node (lf 1107989974220161174) (lf 117660630450262) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6375989279) (lf 8855401037858544992332) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 936856484028383244) (lf 3375377) (lf 3375377)) (lf 95665833492496)))) (node (node (node (node (lf 1220749) (lf 12214829072) (lf 1220749) (lf 1220749)) (node (lf 2056383) (lf 117659019477078) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1080980467123880020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 936856484162600974) (lf 3227941) (lf 3227941))) (node (node (lf 14295670933) (lf 100067101212700) (lf 14295670933) (lf 14295670933)) (node (lf 15436792007) (lf 9371900847131911159852) (lf 15436792007) (lf 15436792007)) (node (lf 1080992019110461608) (lf 85221681332238) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3539297) (lf 1107999869354557488) (lf 3539297) (lf 3539297))) (node (node (lf 127005875314855) (lf 8322138140) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353737) (lf 131954281709680) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171696) (lf 1130533260654116912) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 774706001822973982)) (node (node (lf 8781505959233624260750) (lf 963857187447881758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 729173) (lf 954873085050912840) (lf 729173) (lf 729173)) (node (lf 1024123) (lf 5534689829625983565832) (lf 1024123) (lf 1024123)) (lf 92369580179472))) (node (node (node (lf 4765048839) (lf 112155421147152) (lf 4765048839) (lf 4765048839)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 747682759421771784) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1044949472692207636) (lf 3350935) (lf 3350935))) (node (node (lf 5972860937) (lf 963865983540641820) (lf 5972860937) (lf 5972860937)) (node (lf 114912455614661) (lf 1080962878293278766) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 1062934734143586324) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375473) (lf 8707908145663846449220) (lf 3375473) (lf 3375473))) (node (node (lf 1044931881915957412) (lf 783718704742776862) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 46734814781461) (lf 117659824472142) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 1130538759554515012) (lf 132506789224625) (lf 132506789224625)) (lf 116560312827939)) (node (node (lf 106114751766697) (lf 94569275293740) (lf 106114751766697) (lf 106114751766697)) (node (lf 2056415) (lf 12885917774) (lf 2056415) (lf 2056415)) (node (lf 17114734817) (lf 7305793433487435923464) (lf 17114734817) (lf 17114734817)) (lf 112161460944912))) (node (node (node (lf 42334217805837) (lf 1144031961552699408) (lf 42334217805837) (lf 42334217805837)) (node (lf 565315) (lf 954863188104085548) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1071941932593037320) (lf 7047274567) (lf 7047274567)) (node (lf 3244363) (lf 1107999867609726998) (lf 3244363) (lf 3244363))) (node (node (lf 10671546511) (lf 12886392860) (lf 10671546511) (lf 10671546511)) (node (lf 99740291179273090748661770) (lf 105564794224686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855504637150434525356) (lf 882795697320525860) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539325) (lf 1071984268622545000) (lf 3539325) (lf 3539325))) (node (node (lf 90671650296583557193433100) (lf 7379481342685233922078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9003002017000365523092) (lf 1144037462735044704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 13959651416) (lf 134705544077493) (lf 134705544077493)) (lf 1080973869248479299)) (node (node (lf 1098981675319574692) (lf 12886393000) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369885) (lf 9371900862525073948744) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9076861008551869251592) (lf 3416479) (lf 3416479)) (lf 1080958476085461008))) (node (node (node (lf 1425551) (lf 94569274638364) (lf 1425551) (lf 1425551)) (node (lf 125908377247941) (lf 900814491796176940) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 138002669076492) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 1062963872409681958) (lf 3539285) (lf 3539285))) (node (node (lf 160535408844834) (lf 12885917724) (lf 160535408844834) (lf 160535408844834)) (node (lf 130306960629957) (lf 8855401021365870575662) (lf 130306960629957) (lf 130306960629957)) (node (lf 110620845065368920025317422) (lf 137999850078246) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131948912074768)) (node (node (lf 61026049777679) (lf 100066162343966) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 1080976072969683020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280365782) (lf 138005084799064) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 86863432089616)) (node (node (lf 516157) (lf 139650863005822) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 1080976069077368908) (lf 15101321375) (lf 15101321375)) (node (lf 3522833) (lf 1062963870664851468) (lf 3522833) (lf 3522833)) (lf 112162266251280)))) (node (node (node (node (lf 1613973) (lf 12885540880) (lf 1613973) (lf 1613973)) (node (lf 1400987) (lf 1144037461929738336) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 1080981566635507798) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1098992667818098702) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 963864884028997660) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 9371909854331165917228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 1130534357884059662) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260771) (lf 1107982273275953200) (lf 3260771) (lf 3260771))) (node (node (lf 126456052433063) (lf 116556554731548) (lf 126456052433063) (lf 126456052433063)) (node (lf 131956429430988) (lf 954873084245606472) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194349) (lf 1130512371275055172) (lf 16175194349) (lf 16175194349)) (lf 900806791725080606)) (node (node (lf 62125695688721) (lf 954849990743326750) (lf 62125695688721) (lf 62125695688721)) (node (lf 729161) (lf 109964048695368) (lf 729161) (lf 729161)) (node (lf 2056427) (lf 8707529810309797806088) (lf 2056427) (lf 2056427)) (lf 900806791724777488))) (node (node (node (lf 1188989885118226438) (lf 116553870327824) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953575599) (lf 918833291573428268) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 882790748243132424) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 8707908119275567382548) (lf 3227973) (lf 3227973))) (node (node (lf 237595) (lf 1144009971319816220) (lf 237595) (lf 237595)) (node (lf 128106595147913) (lf 918834391219273774) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1130500273559961622) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539313) (lf 1062963874557165638) (lf 3539313) (lf 3539313))) (node (node (lf 1044931881915941000) (lf 918826693564137502) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 64327135043605) (lf 139650057355342) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 138001997561926) (lf 7986896947) (lf 7986896947)) (lf 12214829123)) (node (node (lf 1080969475564863656) (lf 95668786544686) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728667) (lf 116561118462036) (lf 1728667) (lf 1728667)) (node (lf 17047617760) (lf 8707745983091911983112) (lf 17047617760) (lf 17047617760)) (lf 123156577386512))) (node (node (node (lf 13691617421) (lf 1144046255204073488) (lf 13691617421) (lf 13691617421)) (node (lf 1613893) (lf 100067101868076) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130538755527983112) (lf 7449927719) (lf 7449927719)) (node (lf 3490125) (lf 792723700276658212) (lf 3490125) (lf 3490125))) (node (node (lf 1573022) (lf 116560447045660) (lf 1573022) (lf 1573022)) (node (lf 42336231399437) (lf 918829986730311726) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 1099008065410072684) (lf 3473791) (lf 3473791))) (node (node (lf 103915460010125) (lf 900818892124389406) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 109964049170504) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 129756331991148) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 112158508154947)) (node (node (lf 1098981675319459988) (lf 117659959361622) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 9372026963314640552008) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 936830095748923404) (lf 3383707) (lf 3383707)) (lf 100067235446800))) (node (node (node (lf 26939175854093) (lf 12886278172) (lf 26939175854093) (lf 26939175854093)) (node (lf 47834058006599) (lf 7896125292435443646508) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 1062934733606715404) (lf 7584161895) (lf 7584161895)) (node (lf 3490135) (lf 1071947978161979430) (lf 3490135) (lf 3490135))) (node (node (lf 12148088997) (lf 1008916274136809500) (lf 12148088997) (lf 12148088997)) (node (lf 8707854109071898132620) (lf 1080959576402952238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 1071947981182058534) (lf 140203773485231) (lf 140203773485231)) (lf 12079882268)) (node (node (lf 91277957943850287122137102) (lf 954868684722700318) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332287348821) (lf 131953610063950) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050110474928310) (lf 1071984265065775208) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 12079824912)) (node (node (lf 516139) (lf 1144024267790205000) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1080980466318344270) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 9076861010750892507148) (lf 3440925) (lf 3440925)) (lf 123157382692880)))) (node (node (node (node (lf 1543577607) (lf 12885917712) (lf 1543577607) (lf 1543577607)) (node (lf 4094009373) (lf 819750801236148268) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 1144037459111149664) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 6493929535256949604372) (lf 3457325) (lf 3457325))) (node (node (lf 117659959279767) (lf 1144008871808172060) (lf 117659959279767) (lf 117659959279767)) (node (lf 57730333745221) (lf 1080958476891324460) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 882790749048438804) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 8560181070686570725444) (lf 3211625) (lf 3211625))) (node (node (lf 97318121824393) (lf 117656066375708) (lf 97318121824393) (lf 97318121824393)) (node (lf 7718232147) (lf 109963243389000) (lf 7718232147) (lf 7718232147)) (node (lf 16175194321) (lf 138001863344196) (lf 16175194321) (lf 16175194321)) (lf 963857187447791646)) (node (node (lf 1369155862660497424) (lf 98967590600748) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 778315) (lf 963882483328925772) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 936831194992132104) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 963857187447488528))) (node (node (node (lf 80396297311661228071944203) (lf 139646433083408) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12819292319) (lf 1008905284121002028) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 114359612276744) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 9076536757075279380502) (lf 3211591) (lf 3211591))) (node (node (lf 10478020865789331144716) (lf 112162266251292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1044949476249747652) (lf 1008906383766847534) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873069) (lf 137998776336406) (lf 132507057873069) (lf 132507057873069)) (node (lf 3187075) (lf 1044943972181147718) (lf 3187075) (lf 3187075))) (node (node (lf 15772000427) (lf 1144006674933071902) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726246480931749908) (lf 116560313155668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 1130533262130511942) (lf 16577880275) (lf 16577880275)) (lf 12885540931)) (node (node (lf 16308953267) (lf 1144009974139043886) (lf 16308953267) (lf 16308953267)) (node (lf 6510321749) (lf 1144031965982212182) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1044949471886901256) (lf 3162371) (lf 3162371)) (lf 98967589584912))) (node (node (node (lf 43432789811215) (lf 98966649946140) (lf 43432789811215) (lf 43432789811215)) (node (lf 11953940565910847266882) (lf 954868685662224428) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 1062939679261392932) (lf 3457359) (lf 3457359))) (node (node (lf 1835200) (lf 12214829084) (lf 1835200) (lf 1835200)) (node (lf 12249124504285601153036) (lf 954858784151945262) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856700463) (lf 1098968479434702884) (lf 62129856700463) (lf 62129856700463)) (node (lf 12885450768) (lf 1071986461069115480) (lf 12885450768) (lf 12885450768))) (node (node (lf 8707655931444491223180) (lf 1008905283181477918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 117660630564950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 138005085552756) (lf 8523800663) (lf 8523800663)) (lf 139646433083459)) (node (node (lf 135802505322663) (lf 109964049055816) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054863) (lf 112158508171340) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 7305703363693911605260) (lf 3326217) (lf 3326217)) (lf 95662746484752))) (node (node (node (lf 1225005488064806924) (lf 116559507521564) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 98531217785703672605851654) (lf 954857684640317484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 1130538755796418572) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539291) (lf 936857585955946544) (lf 3539291) (lf 3539291))) (node (node (lf 125906229502117) (lf 954875276826345500) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028197523471) (lf 123157517598816) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 891809493645049904) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 109955995164700)) (node (node (lf 131403384971431) (lf 7822320294045380313118) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288983) (lf 1144031965311123542) (lf 6510288983) (lf 6510288983)) (node (lf 974965) (lf 1130534364192292972) (lf 974965) (lf 974965)) (lf 112155286536208)) (node (node (lf 1564861) (lf 1144026466813460556) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 117656066375758) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359007) (lf 6124994650483552600078) (lf 3359007) (lf 3359007)) (lf 12886392848))))) (node (node (node (node (node (lf 1220745) (lf 117659958689808) (lf 1220745) (lf 1220745)) (node (lf 1564851) (lf 1080980470076670036) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 139646433460302) (lf 15101305041) (lf 15101305041)) (node (lf 3522847) (lf 747675609374965774) (lf 3522847) (lf 3522847))) (node (node (lf 1946329107) (lf 139649252048924) (lf 1946329107) (lf 1946329107)) (node (lf 14362935495) (lf 1144008871808450604) (lf 14362935495) (lf 14362935495)) (node (lf 128108474212521) (lf 882790748645785614) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473761) (lf 1062963873080770608) (lf 3473761) (lf 3473761))) (node (node (lf 1324114368157466630) (lf 117653516173340) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 123709085556937) (lf 12886376526) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 138000521166896) (lf 62129856913457) (lf 62129856913457)) (lf 131948912074780)) (node (node (lf 8781442908838841073806) (lf 7896125284738862252062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510288981) (lf 139650191573116) (lf 6510288981) (lf 6510288981)) (node (lf 958553) (lf 630578720528236552) (lf 958553) (lf 958553)) (lf 131948911755280))) (node (node (node (lf 4764852231) (lf 1008916274136809488) (lf 4764852231) (lf 4764852231)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 698139315229851656) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 792714904183635988) (lf 3359035) (lf 3359035))) (node (node (lf 5972877321) (lf 918829986595848220) (lf 5972877321) (lf 5972877321)) (node (lf 12101460469257547055112) (lf 954862088726675502) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 137998642118676) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 1107999870696734788) (lf 3309933) (lf 3309933))) (node (node (lf 128104447385737) (lf 131949717749788) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309215443) (lf 112162266644556) (lf 16309215443) (lf 16309215443)) (node (lf 16175177905) (lf 1071964473856475204) (lf 16175177905) (lf 16175177905)) (lf 918828887084204067)) (node (node (lf 106114751783081) (lf 954857690277511212) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810587) (lf 116561118134350) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 936839991085285384) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 95668786282512))) (node (node (node (lf 24740957921293) (lf 1008923970718318608) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581247) (lf 900819992575541292) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 8781442895090918227990) (lf 3424585) (lf 3424585))) (node (node (lf 10551960965571011592206) (lf 131953475846172) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044949476249731208) (lf 105564793847854) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307497500845) (lf 1130494776941264932) (lf 130307497500845) (lf 130307497500845)) (node (lf 3441021) (lf 134154378182744) (lf 3441021) (lf 3441021))) (node (node (lf 59926672416805) (lf 7822194193255813709854) (lf 59926672416805) (lf 59926672416805)) (node (lf 990909030104334484) (lf 1144031965176905814) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566579) (lf 1130538759688732742) (lf 8389566579) (lf 8389566579)) (lf 139650862661699)) (node (node (lf 134702859460757) (lf 123157383282784) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241820701) (lf 109959484915784) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1062924286098604040) (lf 3293443) (lf 3293443)) (lf 94563234840592))) (node (node (node (lf 81605370723237347941498886) (lf 963857187447488540) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 891797947766325260) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 936856485773213734) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 116561118134300) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7896161322331974303790) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 1130512369261789222) (lf 69826438291503) (lf 69826438291503)) (lf 116553870237712)) (node (node (lf 26941189316623) (lf 954863187164561438) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116066455) (lf 109963377606728) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 138004547862616) (lf 140204310323383) (lf 140204310323383)) (lf 131949717749795)) (node (node (lf 1107986125593821334) (lf 123158188589152) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523603999) (lf 963882478765523020) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 936857583540027404) (lf 3408145) (lf 3408145)) (lf 1144009971319816208)))) (node (node (node (node (lf 1351821) (lf 139650191573008) (lf 1351821) (lf 1351821)) (node (lf 1466539) (lf 1144031964371599446) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 9372026969911710318676) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 114358739468302) (lf 3309861) (lf 3309861))) (node (node (lf 14228553877) (lf 105564659351580) (lf 14228553877) (lf 14228553877)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1044920335231418382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162467) (lf 1044931877553242160) (lf 3162467) (lf 3162467))) (node (node (lf 127005875364007) (lf 139646433083420) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898653896) (lf 12886376572) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138928) (lf 1071953478740197424) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 783713201077731358)) (node (node (lf 1450033) (lf 7896161313535881281566) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 963880284305670216) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 6493920521460625080328) (lf 1040507) (lf 1040507)) (lf 774706000279355408))) (node (node (node (lf 1122313) (lf 1080976068271767568) (lf 1122313) (lf 1122313)) (node (lf 8523341871) (lf 783720901484331052) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1062963871201722388) (lf 3547567) (lf 3547567))) (node (node (lf 729109) (lf 1008901980485435420) (lf 729109) (lf 729109)) (node (lf 128106595147973) (lf 98967724458030) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 1071941933398343700) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408241) (lf 9076861041537218084932) (lf 3408241) (lf 3408241))) (node (node (lf 8560081976655523119240) (lf 100066833711134) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 64327403610181) (lf 123157382692942) (lf 64327403610181) (lf 64327403610181)) (node (lf 16174948529) (lf 114362498113606) (lf 16174948529) (lf 16174948529)) (lf 123157382692931)) (node (node (lf 132503030833321) (lf 98967724818478) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826971) (lf 139650862661710) (lf 1826971) (lf 1826971)) (node (lf 17114734785) (lf 936856483759947784) (lf 17114734785) (lf 17114734785)) (lf 11274928144))) (node (node (node (lf 9887652997286160605194) (lf 1080987063388209168) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 581699) (lf 963870387358842924) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 1062931982679998486) (lf 3375437) (lf 3375437))) (node (node (lf 12819095703) (lf 109963377180700) (lf 12819095703) (lf 12819095703)) (node (lf 15772262603) (lf 7822320302841473335342) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218401956012) (lf 1130511269615927332) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359103) (lf 1099005866386817128) (lf 3359103) (lf 3359103))) (node (node (lf 90673421238059478307651596) (lf 7527055295275178770462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269653250196) (lf 131953475944560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706416615636) (lf 16846028888) (lf 134706416615636) (lf 134706416615636)) (lf 109959484866627)) (node (node (lf 1098981675319574676) (lf 109963377967176) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101305045) (lf 9371909869724328706120) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 936826797213990924) (lf 3449251) (lf 3449251)) (lf 94566321848336))) (node (node (node (lf 11678236815) (lf 95668786282524) (lf 11678236815) (lf 11678236815)) (node (lf 14295867589) (lf 9371846803936382615596) (lf 14295867589) (lf 14295867589)) (node (lf 15503777959) (lf 85221547114508) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 1071971071664439334) (lf 3359063) (lf 3359063))) (node (node (lf 99517413531813) (lf 139650862661660) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 963865986091106350) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799)) (lf 8322048016)) (node (node (lf 91276186993368266130636814) (lf 1144014371514466334) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1108003719927611542) (lf 112162400862284) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050111280365750) (lf 138005219033176) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 11274518544)) (node (node (lf 499755) (lf 109962437705800) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 9372026965513663807564) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 1071971069919608844) (lf 3424537) (lf 3424537)) (lf 12080234512)))) (node (node (node (node (lf 1613989) (lf 116561118134288) (lf 1613989) (lf 1613989)) (node (lf 2056363) (lf 131952670638192) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 9372026971011221946454) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1107999867072856078) (lf 3227943) (lf 3227943))) (node (node (lf 12215107735) (lf 1008900880973791260) (lf 12215107735) (lf 12215107735)) (node (lf 57730333745223) (lf 8855446056262632734764) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 1130485979774369812) (lf 7449976939) (lf 7449976939)) (node (lf 3309923) (lf 9076861030542101807152) (lf 3309923) (lf 3309923))) (node (node (lf 97318121824421) (lf 1144030862041055260) (lf 97318121824421) (lf 97318121824421)) (node (lf 131956429430984) (lf 963880283500363848) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107217) (lf 114362363895876) (lf 132507192107217) (lf 132507192107217)) (lf 918821190502998046)) (node (node (lf 62125695672337) (lf 8855401012569777553438) (lf 62125695672337) (lf 62125695672337)) (node (lf 778333) (lf 1144024269400817736) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 6124994647185017716744) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 918821190502694928))) (node (node (node (lf 13490266249) (lf 117653516173328) (lf 13490266249) (lf 13490266249)) (node (lf 12953575583) (lf 98967589863468) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1130511267736879112) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 9076861015148939018260) (lf 3293509) (lf 3293509))) (node (node (lf 253979) (lf 12215287836) (lf 253979) (lf 253979)) (node (lf 128107132035269) (lf 100067235708974) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630988) (lf 882790749182656534) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3252619) (lf 1071971073811923014) (lf 3252619) (lf 3252619))) (node (node (lf 1400875) (lf 92369580572702) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 963886880570130516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691)) (lf 139650191573059)) (node (node (lf 1466419) (lf 1008901985317683246) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 1144030866470584404) (lf 2056395) (lf 2056395)) (node (lf 17047617728) (lf 936857583271591944) (lf 17047617728) (lf 17047617728)) (lf 11275304976))) (node (node (node (lf 1171471) (lf 139646433460240) (lf 1171471) (lf 1171471)) (node (lf 46734412161093) (lf 900825490133680172) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 698136016963354636) (lf 7986798663) (lf 7986798663)) (node (lf 3539277) (lf 891802892078989348) (lf 3539277) (lf 3539277))) (node (node (lf 1835166) (lf 117659958689820) (lf 1835166) (lf 1835166)) (node (lf 59928551661581) (lf 7896125293534955274286) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856897071) (lf 1062939682415673380) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506559) (lf 1108015264664830060) (lf 3506559) (lf 3506559))) (node (node (lf 130303739076749) (lf 918833290633904158) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254295) (lf 112163072426060) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705476960436) (lf 138004548681836) (lf 134705476960436) (lf 134705476960436)) (lf 116553870327875)) (node (node (lf 100617327796375) (lf 123157517500512) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338127) (lf 1144024264971616328) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 738667310608580620) (lf 3178761) (lf 3178761)) (lf 105564793585680))) (node (node (node (lf 26939175854089) (lf 109962437656604) (lf 26939175854089) (lf 26939175854089)) (node (lf 43435608825863) (lf 8855355984270085161004) (lf 43435608825863) (lf 43435608825863)) (node (lf 7584161893) (lf 1130533258238197772) (lf 7584161893) (lf 7584161893)) (node (lf 3359067) (lf 9076861025044543668262) (lf 3359067) (lf 3359067))) (node (node (lf 125906229469349) (lf 1080973869248479260) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854107422429315212) (lf 1144009971320455214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463)) (lf 12080144412)) (node (node (lf 97318524477583) (lf 1080969474289303582) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106603593) (lf 12214829134) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372058511608756486326) (lf 1130537662458789992) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 12214042640)) (node (node (lf 516123) (lf 954875282463555660) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 116556554731598) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473693) (lf 5534689832924518449166) (lf 3473693) (lf 3473693)) (lf 131953475846160)))) (node (node (node (node (lf 2617319431) (lf 139650862661648) (lf 2617319431) (lf 2617319431)) (node (lf 8389107757) (lf 864786797509853228) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1144046255204171888) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 936831195797438484) (lf 3359023) (lf 3359023))) (node (node (lf 1543675913) (lf 98967723819036) (lf 1543675913) (lf 1543675913)) (node (lf 48933166948361) (lf 1144008871808827436) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 891797948303196180) (lf 16040943819) (lf 16040943819)) (node (lf 3309929) (lf 114362363347012) (lf 3309929) (lf 3309929))) (node (node (lf 128104984289447) (lf 1144031961552699420) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839151123) (lf 1144024268595511368) (lf 5839151123) (lf 5839151123)) (node (lf 16175177961) (lf 1044942876092203076) (lf 16175177961) (lf 16175177961)) (lf 1080950779504255006)) (node (node (lf 1369155862660481040) (lf 100067102228524) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 104576584825608356753915930) (lf 1008918479602712652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 675614716802023432) (lf 2089087) (lf 2089087)) (lf 1080950779503951888))) (node (node (node (lf 1155085) (lf 1008922871206674448) (lf 1155085) (lf 1155085)) (node (lf 17114325175) (lf 1080962878159061036) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 138002669043720) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 6494001593950499291158) (lf 3227975) (lf 3227975))) (node (node (lf 10478164980977407000588) (lf 12080234524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 936859236700815496) (lf 1080963977804906542) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029)) (node (lf 3219847) (lf 9076861042636729712710) (lf 3219847) (lf 3219847))) (node (node (lf 15772016811) (lf 819749700784979998) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 1144030865665278036) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1071965573368102982) (lf 16577880243) (lf 16577880243)) (lf 116561118134339)) (node (node (lf 133053122248883) (lf 12215287976) (lf 133053122248883) (lf 133053122248883)) (node (lf 6510321741) (lf 123158188228704) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 1062963870396416008) (lf 3187075) (lf 3187075)) (lf 100067101212688))) (node (node (node (lf 43433863553039) (lf 100066161573916) (lf 43433863553039) (lf 43433863553039)) (node (lf 11953940565911115702338) (lf 963875884916981804) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 747682759690207244) (lf 16577798375) (lf 16577798375)) (node (lf 3539279) (lf 1107975676206186532) (lf 3539279) (lf 3539279))) (node (node (lf 303139) (lf 139650191573020) (lf 303139) (lf 303139)) (node (lf 114912724082885) (lf 963865983540903982) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 1130537657895387172) (lf 69826438324303) (lf 69826438324303)) (node (lf 109955994902544) (lf 1108015258624950360) (lf 109955994902544) (lf 109955994902544))) (node (node (lf 8707709976289488486540) (lf 1080962877219536926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103366625961301253300994070) (lf 131954281726064) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 138005219770486) (lf 140204310421719) (lf 140204310421719)) (lf 1080980466318344227)) (node (node (lf 135801968320663) (lf 112163072311372) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 1144026463994495052) (lf 8523604055) (lf 8523604055)) (node (lf 3522827) (lf 936845488911941644) (lf 3522827) (lf 3522827)) (lf 954858784151683088))) (node (node (node (lf 1225005488064806920) (lf 117659019165724) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 98531217821732469624815622) (lf 963864884029276204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 698139315632504846) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 891809489148756016) (lf 3318163) (lf 3318163))) (node (node (lf 15369412773) (lf 963882476215304220) (lf 15369412773) (lf 15369412773)) (node (lf 12322920488879339946054) (lf 131953610621040) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1144046262788341934) (lf 1130512369932877872) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 5235040284)) (node (node (lf 131403384971407) (lf 7896107270340352737310) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 1080987068085960800) (lf 6510288983) (lf 6510288983)) (node (lf 974953) (lf 1130537662727225452) (lf 974953) (lf 974953)) (lf 5234720784)) (node (node (lf 1548467) (lf 116559507521614) (lf 1548467) (lf 1548467)) (node (lf 193520556818520) (lf 1144031961552699470) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408159) (lf 6493929531958414721038) (lf 3408159) (lf 3408159)) (lf 109963377180688))))))
set_option maxRecDepth 524288 in
private def p24857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x884309436788d60d9a80cc20f0412078a80bc32306d1058e0e1821a82bb057410081629f970a747e5501588ce0a22315c23b1e0d17e62fc81fb0d1618aa808c46520213e8607081690a0e3e8234dc69b08f53d3e0ef8f4e8cd31b143344fcb849a108c7e54fdf81c209f40b68fdea02711947f650118b5215b2807c073006940360ef8fb4a01710ec79f4fd381c23f4a338c35d073e19c435d867aa013108c224850708f5401e24c85a909f13ee624d83ba8d7f126426446a98bba3ee423d469188c240121b3c367051513b6276840d0d521afc3485005851e0a227bdc3d91ef5400e28c848aa003052421482d71fed3fce0948ff28c4f1b4431381fa9fdf11847f74fe381c23f8a7fcc5370ad90d3e1aa834e9cb710cc24c8513099909f622982fd04f9388e20c84fa869f093c22d900086970d2c1d0834e9b4700b47fc437186e2368c72d80af000e388a800cfe11faa09fa7ffc0670c7f178c31f4ffd882213ea7fdc1b90446072a7fccfdd1faa3f9a7fbc4970971041e07081069edf05dc7b74fd59faa19027f7c4371fdd3fd60b2806c83bb00847ee41d983b2077410d449188c20abc21b84909fe714ac2494ff1893213327f7c2af09150976126825c9fdb126427d4feb8a3e12327f4c42d09913e8e2f985fe8c673e8c3194fe781c211640834fe588c6047c295848c9fc7059c0824fe181c2116c0834fdf8c823f540824fdd849e115c1a9827e9fb706bc2dd4fd99e7618f27ebc5b10ae13f5633f86189fa705a40824fd1899610b620c854e87530934216832f04b90dc60588e5a86df0dbc1d483709f9f0c8c1b64fcd8a6e110420d4fcb866209727e4c45706b609fa2edc67f0bb507a6235828a83cf079c10381e89f17037c7c5455781c2155a30bc6170bc71adc2f14557889e00a408341d581ea02340e8c1d503fe07422a9c2b7086e122a269c5570826154a267c4d30822133a7e3c30707a20be27e2c58d0792012c7c084b5029e1b2430ec6b30c393f0e0cb85d49f8314dc22085509f7f08ec0f045758aea3b042c38ece9f7b017c26e8e129f773b1476085031d853c060b9858f1e013ee631686a081d7037c0a580ea8aeb16242c28ec68ae315c420b85749f6f3a1c74485031d093ed623681149eff08d47bf4fb388ca16a42b74fb18ade15b40ef836a864b0c942a1463b804218ea7d7c45b04fb093c13e4fad849e00b413f4fab8372086a7d4c46908353e9e27f85d69f4b1fe42a487f08c1700d43058fa38d7e1762312c6b70c493e8623d81050d3713fc34d463b849e09f401a863b0d7a175a7cfc13b03053e7619b8efb8d8e19ae35d866a8d87163477d453d8836164c29e83ba8d73117424645cd8d86173434183fa8b9f173c35c4f9b8782165a12dc24d04b53e6635e863a9f2f0e9c1dc82f09f2b037c0754f9388ba122a7c6c5931f193e462f0860c9f1f13ec09d821a9f1b14e41dd4f8b884a03b27c4c2cb077e0b6a7c3c3d304c20bc27c2c0b7045a018c0654f838b1e15742d04f81843e12d42cd4f7f8276068c0c44f7d879212b477d45c386c23ccc30045c18006170c2e04f7b87fa16947bccef10d0117be35d85ee9eef0d9c7a44f75886e09c27b9c42501d53dc619f834107753dbe231811f02213db606680989ed706f410d4f698372078a768cf691d8216047684f698b1215fc76445ab8b2216aa7b3c32307753d961578f5c992b0d941dd4c93992a324c1dd46378cfe18da7b1c6bf0c153d86066806e9ebf0ac47aec46105111846066806a8b97172c3084f5b88ce3d3623781848bfb3d342fe4f5989aa06227abc3011e07174430145978b1a165a32ecf030cb93d5624c84f89ea7164408a846908da16aa7a8c46f05113d3e23681129e9b1b443404f4b87a60d1a7a4c46b05193d1e79a83fc9e8b11bc1464f4388de04527a0c3d1060e0bc231ac6350bc31adc2f04b9f973e16c42d68ba0973f2fac2d78b9e8cb31b4432c46a58d6e1a9279fc5370a9d3cf61e882f09e771afc3194f3988de044a337c6d10cdd3cde2f986828ba3174432e461b8d8a186a79acef90d0519d634586749e67173c3384f318c6e19fc3074f2f844a3c42796c0bb00d51ab6356850c9e57119427c4f2982760612793c45f09153c9609d84c701e6056a24ac40f0add124e249840f09293c8e20b841909f13c86207841109f13c7e2e986ca8d9f00fc2538f108d5b1b3c36886ac9e3b08c44b24f1b811a09bc1a74f199e1212bc364850d0d6317443584f09843a3c2278bcef10d813c562c783e309b21682789c20f03193c4609d815e8c27163430945f38d8a17ca787c0ef044e0562786c37906360cea785c31b06c13c261e684af0b353c1e0dc8f058276089c10d46af816a0f3406045d58b1a087c257850d0d5a1abc2ea85cd0cb21b0c2cd8eed872e3bb277ac82300c61e52309c3cd0b3113fe35e861289fb13f420a84fe8d1f017477a45bf8b7e1a3c2064f019e021692781c6b30da93c0636a86218d66188277fc1730d5a187e368861e9dfb0c8c1a44efb8a1a166c3578ef98d8a1b0a77ac58f1de93bde36885fc9deb0f9405b84d9046216940658ef38dae181634586049de31b443674eef807e057a776c39b06053bae113815a8ba7174c2fc4ee9816a011c0618ee780fa3b962f986c50bcd37be6f68ddf0a0a37ba200c3d707f90ffe200839707fd) (q (ReplayFast.packedGroup 6 0x4e402f90a4a1530b1c15f90a788c20a32852c191045e13ac78050a38786423a850c3c3211e427e79b83faa13b0f5c84dc3c3211e3cdc1fe509987fe01f484bc5ed0d19425614182bc87570ec41d5836ca127032c848c5fd07f542360d4908ca11f087402380c29fe3145c7f8508d8212061a0c5c49b05a1061e0c58209030d19f61df85cd0cf9422e08481e6a1130424843d019030905ce27581728d2b04e40c88694a10b0d9c14581e2a10708c41f385a4a09b021482650818792166a83fc53f037d3d6602b8f58a0fb04240c2507b8b52078a83cc3bd070e0fda83bc3c90cf90b7616582dca0eb0c6c1bc83608d5b0f8c356507389aa1692838c4c3097a106a82ac3df20a941be256859aa0af0f8c82b506d8d9a40fa835c3e50462415a834c2550689419e07781caa0cb118c245506389b61692830c1b9039d417e1d882f4a0bb18b416c505b85960b6282ccef10b4919b62fd866ca0af13642d250558aba168a829c221079a129c2cd505181de0732827c32306d541362a281cea0970b2c18146ad8d5a16924a6c22f04622532824c37d07fd411e11885a3208b3bcc065504389d6169232ec5a50cba0c0a820c3c50a92166281fc5490c2540f625a8926866f19ac19b503b846a062281cc27506c540de16d90358ca617da33ac6750dad40ce23582888c5b18b4365503185a20eea817c6c90ca60b72720c159027a13226d2c0910ab207926cdc1090305365e03e80298bd6180a00ec01d005200b40158d96805300746d280291b35007600e801f00423902816c4311cc140ae15a86ba8ccf116c070433d8c9a199c19e460b9cc201e4305502980f2182c801502788ba14642464f8386a23e0a711c4171c453f6614f8e3c9f5f3f647d750258a36154a811c53b037d403e088862b0225400e2128e609fa718940cd4fa7884a112428382f91cc13e8600d900e9edf1aa401a40e9806a17647b1814501d13b8e22a8fd29dc310d42454edf8862096a217c42f01d93b5e29682b7091d3afe16784a49d5f06e40f24dcd9f4e038208ec11d1b9a02c476f4e9788de044273bc529092539860a28f949c6f103c1444df5844e3c4217ccf630d3a11ea08ecedf023a3a5c17c8ebf001239840058007000a3abc71b8df505220cc40a281229c7b0cc412e42f99dbe047474b800b0012001c0028eaf1cc238dc6fa8331028a0be40a28e1b1eba3b8270dc29d02450be6147812284fb1174801412388623e54798825c823b09f414781231cee047401c427d9dae3b7c0918e77023a002c75780071c6e38f470d81791dc60be475f827d0c7a3cec1988fcb04ba3b8420e8463057614b424742f9824639dc08e8ed7056600e2091c2f91dc2048c15d8ed6824700e471e8e1b004a04a40918ee11cc2113c7c58fa10c1138f68118edf000e38dc17c8ee11ede39dc0058eaf06620024730843100720a3c15a825d1c7a3afa811c12905f23b8271ece3d0c61172e31c85cb01d93fd6205831685f3162476f42f385e60e8c17c4e5f8b521b1271ec45b005a13fc7fa80e0822b11a408a46bd83021af21aace3d06aa397a810c23d03c9407e1fd864b0d053ffe013827d02d63ffa80ec1b90395406e2368110a00304fc20d4e39882a13221abc3571c7118d6214803b0292014431a825a9fc71174219851309193f7e11f821a9fab0fd406b41b5849606d27e4c46705193f161e783469f63083c7df4fa189fe041a7c1c1071faa0412033c1210071000e00180669f0306e40e6461782ce185a72fc35b1cbd38f671d83531c79178e1988f1a8007178c0014f7d9fb204127b9c3d31cb30d1c1d882f082f304740bc435786aa0d5c72c4f258242123a791c3f301a13c6e78c84230d3a3cec12e4f19884611ea784cfd51fc13ba629b90108da3146424946c59e46404230bc0670c2e03820bcc1790d7b11a4088428b88de0a2a35dc46105151ade2368fb08d6716347be46ab8b1a3c6234cc21d1dd11a5e2278fa088a7114c7ef434f805a0d3a34ac21f1f891a4e28290008d17007c7f14689849e3f2233fc0df1ee519f62c68f808cf70f7c7c1459d87a63c6a060c0b50181032e05b80ca84ff16342ce40e981be03a2076c0df01d9030e05a80c2817b02d405e40bf816a02fa12cc24d04b1097e126825e819302dc06440c7816e031a082c24f04fd038607081048207038408145a78b1e169a2d1c58f0b4516862c785a08cf30684792462f8b1a3c222ccc58d0b310a0612782808b3716342cd45a58b1e169201ec62f0079181e31786068bf718bc2fd45ed8c5e17b232ac68b0d1118b634586548b9318b42e445dd8c5a17722e3c67f0b8d190633f86408ca71acc32946498d6619222f5c6b30bd5191e35d86468c971b1432541fb8d8a07ea328c6c50ca11936368864c8bbf1aac2ef42cd8d6e0b32314c6bd0c51171635e85c48b7b1af42de440d8d32103233bc6970819199634a840c8cc71a4c206439f8cfa0e7a330c67b073d193633b839e8c9719e41cf43218cca0c82314c6610641177e3318320859b193416645c58c960b320fdc62903f500f62ef803c8007171400145bd8b7a000a2e3c5c7000517262e480029fa310ec7e8428588ce0a1213ec02704f93f860168fe083bb0a640ee43258b260c92075c42b01d53ebe0168fae9f0b0f947c245438b26150a252c5950949034605d80d08c27) (ReplayFast.packedGroup 6 0x4c02742ad80f240b430785db05f235c41568d3b00420a5401a42f9a05a183c2ed807905423e8401a8fa71922007c6bd90c7030233c2156cf5f1aa901a600580151892013e0558cac8003080c10a815f07720e9c1da80690002013c156800b000e0bdc1a38333083e42f468d8d1705760acc68f82f91a25107e0a482d714e61f142f080751e5a31fa199c3b5074e002c003834707720bdc0278149083e0b5c53985e1194a0ccc80a8c9e8bc3022c448441f876a0e9c0058007068e052485e8d1b083e4314533838b14e5107e80a8d1305f2347c28d831285f310ac284844d052e0be2156c203042a057c0348001009e310461e82ad202a30e420f82d7217a30d4215801501d63d8c34e85e1188a1424226829708f5178616983a7076a3dd46668348883f00040348203042a057c02782ad202a30e46208149066642f4075860d0bc2107c7968c24883f00ec03a805086670ee41d3825505220bdc53342ad80d20004101821502be013c61e83b9074e0ab412a82d705ee0cca156c28f217a30d421582b7055a311461c8509089a0be617c80ea86670a3c0348001040608540af804f02923cb461280750c6a224461a8015184e09a40458a72833f001c00482030422107a027c3b904060e9c1088c210016002400382f718ca42ec62d8c59009e31cc0cf8333218a107e0e58a348667117415d8cc4833f31646328203074e08441da8c7b03a60d34865404f8cfe183c31b8fcb18dd00060348001009e319c23383332176316c0cf8289051e0ab46328c6f071a048a199c013216d067e0008c6a809f00047968c57009e0a64637404f80ee008401a85d91e763d8c0cf8c5b0856013a0cfc0170026319462c84291fb231ba027d0bb1f2a316a000c069040608540af80790002067c199804f083e16f67968c8e883f0084284841f053611347b7404f8042093c03c814900761aa436d8d1f002e005466a8ca901be03ac304860d0b7a1784043804e8db701e414a86348d53142420f829b089a1aa47d04333866601e40a486db002a320236dc3b9074e0bdc85c8d12866701e41dc83a708ce0a2414782ad05ee0ccc79681492172321a199c0790c6a347c2c48d1a833f000403c8149040608540af83b9074e0bd481390c51aa2005c284837101be400c304860d0c4a066c0b290c71916006c36d4001829201a4101821502be0ee41d38211033e039c06f842b1cc2182464e833305ea000412780210c160a5468b801503a632844458a35008a021c2de400180020a3c66e46db8f8a1dc436d90c5008a00542de8087194100062158e610c1a178403c81490c16000402890c51a5e0abc80a4333833e10ac730860f0bb601a405d8f5f0666182c7d08021003e32248688ce48667146c64e845d06660a5414c85531a350cce1018149042a057c6a180e704060e9c10883b51a660a7c689801503a6327c1a48333147132762158e610c1a178422e80790292327402880010c160a3c662902780f20524101821502be0ee41d382f50f8932762158c9d002a409c14782b7055e182c0108d2ea04f3334812cca1015a352a66ed0151a5d333622e8cc58a363b8264ec2d708561174862851b1dc20a3c158860b0042344a0cfc0690292080c10a815f07720e9c0cf9027198a005c00980f505ee28d416b8c9c998b0524101821502be331400f8ccd19ba409422e802f07720e9c1b8851b21aa154c17b50d594f2154c2a48019146a02345394ccd80f210d4812837108ba146c2a9848b199a0a3c214825b0c6600d2812c45d05ae33348128370a04f01e40a48203042a057c3d2419f80d243540cf8439204d435608d819ea1a702ec868c18100e1433e205830e8c6b0b5c31a46a78d4e18dc12d50cd80d60622865c3351471188e7b18622a17b42f400b800b185142f661a8009199942e616b87c480d30854105806921273cb40c44c818156327a034d0b9190201a40cf8c2898f30f6c849419f81623342034d0bd1902080c10a815f217231e428290bb017603ac30686251a7e067c0348c24833f42f4101821502be42e463c90bb0a0a03ac306862500f2067a85ecc81217a3082640c203042a057c85c8c792176320462d842b0a0a3e543068625218e315c0b5819899030e9c1dc800b05ee080c10a815f217231e428290bb01763204075860d0d4a18943498d3f00d2321a69fc16b00ea066a640c00b0176333416b8a2302d601a46404c79a176336c2158c7901d6183c31b8d3f001600546268caf815632ba69fcc7907720e9c17b8d2705ae224412d825f1a7e3134003808b195d34fe14a82a11a7e35647af8d74a173080c10a815f07720e9c00b82f72172349c63c82d70292269407a8a34a1730e9c1dc801705ee0024101821502be432c85c80bb0292433416b8a23219e01c486450cf94460ebc105811108da16ac53d84eb14e143360a48c3500f21e92865c0130012005c07a90b9219630d464ec0ab1939432e0a482d7146942ee86590bb18e9432e0a2814919ad4326864816b02ce33d2864c3b9075e0e9c1da8c8302d2324a863c0bb00e1431663582d71a2d430e27d90c19e5a060a85fc2f90cfd42f60588c6ea177051c62d50b98012004c61090b78156316285ac093018d42ce02680c2898312ec260841aa1630efc02680c3206a42aa857c43d08760d12856c323068d42ae1df82dca14b))) (q (ReplayFast.packedGroup 6 0x18cc12c40ad84be01446a883b900a20e9c7b282f1000210cc056846f042a080c28f848d02360564267435381623292056c051187a02b40288c6a815b0d4c348806900a21a7c1a9800108660ee410a8203074e0ebc17880ad0932144c266815901e23f8a056c0ad003e00d42eb84ff1dc63562056c41f002632640568cea883f33a400f80350bb2175c7b184ff1dc6336c8168d26875f3d941a9c05104be3542028c25f00d2107c0288c731aea31141a983af087a33bc00f8ee30c2a3d8c00a80131a3e40b466a443d88de00540098d1f19aa40b430785db0b7a40147d043af84be01446228ca9015a35821a9c25f00a2107c10a820b1a6e424c12f8051188a107c6ba806918e602ec6b082990bc201c46474051883e01a400082150406082c219852100a2056421e8c21189a0d4c2478c39091a046c0c286a10bc2431c6124353989a005c10a820b08c6118422f8c2d030a004c0b48c2718a630e461a83af074e0ed46208369068e0cc41a98ae6887b182c0348f2d0c6e085420f820b0312080c0288159002e000429083b9075e0e9c1da86a9088e118c230845f2192185c21e85ab0aa626f44dc89b509b2324a354c0691e5a085420f820b0312080c0288159087a044486480fb135d185e62f8cf519ca1784641448f856203c4247460b800214841478493087b080c10a805101e20562028c00100d202ec21e80510c1601ac31b460b883e08541059093083e000421e80510c2e1aa4290843300d2431c83290c90fb23d7430546a9800210f41dc8f410d1702ec06b461780021484267455380361a2c30c85db1ebe182c01a443d8a4210cc17384cd082a154a028c41f189a3084034821504160144616818508aa431c612803b00ea009430b82fd1ebe30e2028c069083e000421985211842133c2658415186a0854105909305a60444863811b184a30a401d8075028a10c47308f9100a1107e00084990a2e10f420f843309951a86147848a8c17182c14c82951a35182e689829f1a65107e000843d083e097c0348c73188a347c31a8cd5205a10c430785db0d42182c7d0801f191e434c67746a1851e0a5480a8d368c6b10fc24c8517099510f612f8069042a080c0ac843d0c6a31cc03c8d61002e347c1d383b5002603c41a38ca906621ec2344c5171fd918d622e80010a2e080c10a8159087e123408d85170932117410a820b218510f612f80010a2e080c10a8159087e10f46228f5f08ba10fc28b8635185a046c2464635987231046d185cb18a510f600b828f202a10f47c98c44887b0a3c21e82951f2634da21ec28f1f26347a12fc001042a080c12f843d0c6a19fc00b8159083d19fe14790150cfe0a8c1508d1a8cff30e41498c34887b10f431ac25f187a0a8c6a5443d84be0a3c034843d0c6a0a8c150829b18de34cc33f8d27002a32ba33fc67f0a0e334464681452006188c69f4635887a097c1478069184231346148507028a400c30686251a7e309433f8c39052e310221ec25f051e01a400082150416005c31a8c4d186a141c1498c390cfe30940c4816b0a4a10f231ac017051e01a400082a10536349c68985070cfe149431a467f842a082c05d80711e9a0a2231acd27042a082c0c48c8702d610f64dc80f51559097e12f863500d216243548c6f002e19fc35085dd1e5a10f233fcd692012346a21ecfa11919097e2c4867f0d5210f400b84731a66097c80a443d8c6a01a42c486a918de01e400b867f089a008401a85d71f320ccc1a8843d0176397c6958689013232da21ec63500d2162436d86a918de01e401080350bb23cec13980170cfe11cc211825b05a60b0c867441f887a107a354c0690c6a162463786a919a11b6e2c48d4a8cff162433f8d4a8d5340a47d3801f003635a467590d319191a7e03c8c6a8cff000428b850100d218d42c48c6f1ad211247d38cd1002e346c0098f19194a1a7c2ed8fa1013e32343088cba8c6f01dc03c8c568c6b162462045e1807601d417e8ffe8b971454232900684bf000421f8499074e08441da82c308ce004c20d9007068e097c2a1441f85ce3fc2199c02102090be624c8fa880d301a468485891a090ab620580d684bf08541018fd109a603ae07d8158809f10cc027406980d233ec0008433042a080c68280eb0a2612641568c310012001c0ac8cc919361334218833105a6172c12f40eb81d630c4156c0b11a0903ae682806919f600042198c61042a080c1d383b50012001c0ac8c9b068e0cc46808521057603ac2318f2481d7343c10a820b19c206148638c8502da289c45580470fbd013e28f848a800300040278cfb00d3002c618801500d1013e0008c611a16013c0a580eb1991013e000804f01d700240098c3100d302ac64d404f874e0ee412a82f70002318468582d70852080c10a815f009e30c466482d7085203ac4d2860f026a18dc12d828f052a3d7467e404f9992001c64d8f950c1e18dc2f0825e8003080c10a815f000231d40348d23009e312400480072176335c65682ad05f2355415d8d711aca0cc470d42f985f234ec03a87c305223592156c001009e3124156901505663552156c001009e31240048cd7217601a46918c751af640b43068625055a35c42838d3f05f33cb464842ad8002013c624800919ae01a469190bb000e32b4348812306623592027c00100d2348c63a82ad19ae) (q (ReplayFast.packedGroup 6 0xf3484746bd8c5e0f3478f908e8d53083c0b046a18096053a34fc1b920411a6e07781348d2f089c0d280fd0276056a348c4ef09e2106a344c58f1ef50976149825c8cff08748584667845e418a266c3d5099918ee1f190a48c6f0f8485a463387ce411a314c22720a1177e12986288643094c2ef40b984a60c8201ec0b900790b3612882cc8b8b09442e2460f8342183a305c21d0c15178e1f385e2876b08841da4623805a199a1d4c29f0751070e0e190228c2f08c477b8ef107ce178c064855901220db2307c24309ee042c794460b879642ca2f1c2310b45178611083cd0be63be4060904d0c25176e1e2808b044203022ecc1091f7d0d4e1e583528baf175c20d859303763c122ebc10b09e23ca22e1c3d507860fea2e0cc7118de0eea2dec5c3019100a6065802900fd154e1f080930191146e0cb86988a2f0f6c2c783fd1ef61a0426a8ef71efe015c065451387f63de42d144cd86ea3c2a229c23b1b35112610781ff01de056a1dac3cd01850e9e470804917110d4e02480c285db091479142e385c60bb41dd425d889a108c1c683851efa097212cc3e51eae031a105c43b1fd103a634d80e0804b0d4c2668c3d1e5a0d4c2668c4100a2000410a820b05d600940c480e9188a0044006800f186a19fc6138c2900aa0cc40a1812281d300047968215041600940c48517093201441758433099100967968353099a01440008025001e144c0288c25186231340b58011186a310410183a704220ed40068c27068e072c1988aa6804b0d4c2668c41186201446228025189a141c2248011001a30d46138071853a178a012c02500e20002012c353099a3cb46128c41186200046168167004a03a461c86670c32190412c8c45052e114c7ee8c4d18a6145c809425986a613340008c411e5a3094616802501d230e40288521002230d41488453189a11747f640e9985a0144618801101d230d4626851b04b2311228dc423053a1a5a218c4311f29144e21984990a26107e264805309950d4e05583528773022c3ba435380a200341a9425988c210cc29082b1091503a610a820b218203a208fc42304b503a624c84670a2e13ea06fcf470b35022623284fa800300046aa808918920aec6b885891ac902260588d64800300046b880891a46037c14e8d6481bf047c63a80891e5a32441d383b905ee085410180df189201cc074816101f61faa06fc0891a460e9c1dc811f05ee31d410a8203076a001c0048d65068e32b40b0833111e62f140268a6a8113047c63a801719ae00046b8800b002a3124656841f04de3cb46488259003601cc01d80df1f421b843bd88250bb202242e0441f8016312410a811f0406005c0b08c75000235c47968c9100e603a412cc2a31ac9047e0008d710022348c007800d19ae32b408f8fcb1ac9047e008811f1a45063610a820300aa0186007815a8003355405d818d1ebe16f469d8c49049e00842eb80010022348c14a8f2d19220bf46bd851b06260b4c20f8d0b00ee1b7c01a877b0f2a1764006806104b232b220fc0111a46049466b81b39dbe047e79885528003175c6aa85bd18923d7c69d8021017631d4000811f19e2116c7968c91036601cc77a841e8baf35540c68f5f1a763cb464882fd0da235ea2a9c43101d906ce2f08c490aa600e20c6cd55042a080c7af8d3b0b7a31240c681b3023e04946788cd708b6175c63a81610bb6178614c8d648bb723c431d804714d1175e6aa852d00220c4c69182d3052a3ebc76f41b39aaa16f46248f5f1a76014468580111a460a54796882300ee32420c6cd550b7a31247af8d3b031a06cc028418d9aaa14b42de8c491ebe34ec7968313031a06ce0088d23052a27ba0c6c52d07720854101820b074e0bdc00b84371dae058422e8463031a06ca2dec3b9074e0014000852d00160bdc1894553825213360028050891f007c01a441f9b9a3e821a7c3e701950b561e682210b350ab61e6859a84bf02ec06a419f8bf61b342cd419ba006188c0cd40ad85aa1932038c4690d1101a614c834e80a3014405d82ac80a301440048c6b00d201c420f819f0d7a322c03a80510016345c000849907720e9c178821504060ed40ac825f134a001c05689a30a2a095c26689a708760d320cfc05100e2002c63583b9074e0bc40348215040604640ac825f0406084400381cb033e222c02487bc883f0144038800b00d2107c247811918d6345c6ac8d5106e23e9c14e8d4a891f107c1dc83a700a201c400582f100d20854101848f18d635646a885070aa63a5c0b2800902b20dc4801886d134a18340248fd28aa7107c6a88d5900a2002c68b8c6b00d202ec69782930bc201ac645448f8012097a20fc05100e2085410580bb0242118c866811084bf31ac0a2837081d320843bd804d0f8502b601b876f0f5a01343d2407198d601a403880751e5a322a038cf2d19d231ac0288069042a080c10581831916059c004815906e205143dd405180d2085410580bb00a202b461e8d2f0d3e107c6ac80e9030a33a4038816919160bf43ee40e980a230f40568d2f00d21a7c635825f06e2409401080e9002a0a5468b425f80a2097c6a88463000210cc08d8fea883f000412f80511aa20854101841f091e056220fc5130866396c20f8f96891f30f40099024887b118c246441f88ba099424542599e7617040448258875f) (ReplayFast.packedGroup 6 0x88c48486af152e249454c8d010bdd2496111851b0bea036c57986af9212088c28d80db0d5e2a6468081910bdf04e42f780e7843a07340e780e7010a2492357c909044602d428d858d04421abc023819102721b6c2f885f70c3a053407381cd036e06e431385af17051abe48482230a36036c51581b9039e26dc11080850d5e17c477880db045e2a02515c0db14a126de2d78a9a924b324c05e490984462af428d85f58372314a2eac3f101a1146e28d80dc82e708bc02f81728ba706e4662451b81b628ac4928a970a36248c44b8921136e242426e85d48a37036c5158925152e174c0238cad18363324684865918021374776851a8bdf06e45c040b38bea17bc0594cad9456249465685d381b62a5c2a28a990442343c30986c90d9617ac2e9807f01561aba689c08b19e124962d78924995b151463a49259456344c49280db1959346e1f8809501a1344e5158d130a8a31d460e863b1801345e235856e9a27036c54c8a9b045e036c2a286130d823bc4540cc991501343e06d805f15012e0e1178b829a1711b42b74d098bca01f254bc19503222a5a63acc750db5324e639814c9457151406d8a2a95e7324c52841118bf60442515caf3115e31d45154d019532011c4914cfb87660e941a34cd78be208bc77b8c2899a311746804cbb80be01f2648c13b0342056a647c3c7191d19761f1865c991f022c0604c8981163c3235ac22701f61ad2643c55901223242641c049017d302e1e2859681fb08841a940db81fa302c11c80da989315743194c4584421aba605c5b9048e03f607e80dc8b7b0c6c2de4bbf84620f9c6479082821b0aec01c40fd81ae04340d180fd177e302c644810911b1302e08680bb044e068c07e8c0b0b6a1a5c4eb81b9021e18ac6428c418b26106a605c0bb0276164464e900e81fb03f406b49f98462302a07ec10d03463ca409d822701fa03bc096815b0a3210cc62485b481fb043409d81a30306033407e84ef8372078207ec10d034604ec05d8f29177e13bc66885910276089c44084f713f203f4263815a89df13bc2da4a1584423102505c03f19ad2446161831084ff08841e68c8683bf31d41da41118d9a09fa086c0dd01ae2efc6228227022232240778c83017623640dc810d0c5232140e58545010a32ec09a81df083614dc2a581e5001a244404a815d078a24642538f0d1df6165a4dbc05f1211044608880d683bf089c67d4111936e320c4eb81b90222406c0f2411199062efc11389d70372077c04a811108d226e44408a15141617843698c20991303bc1138221191218a40e58545010a184c78f86ae99130f34110820f08923c3c2538c88990731146418d0581de32ec0954c83936e275c6228bbf01ae06e40f081e30176025411381b9190a220450585e10da6308450a85af134a320c4fc80fd098e00340ae46b98d721234680c45f0b5533f677c8612997703bc1138007000a32ea67dc0fd086a0732675c3cd0bb6022c6754cf588be15ba678c2210d5e17ec8364cdb845a336a675c66d1e193086117905493f308846108f1f13f107060e0821a988b092c6224cd78ba60ed2622c9e7035a3f6a35ac00502b117b603f850f0bda1ad2605c13b03063ca402b84d519ae0d3a5dfcbbf142513be34b84ef09e2302c3484bbf977e035a605c59318892efe0778bbf035a089c5c081b90396302c2da8ceb026a147c0068ca8981702ec11b82270372321407781cb0c5206b42c885af0c56306c579819519d604ac09a810d086a269420d81e50a963d84605800d071a33be6f08dab00e6382a675c227037203bc674c007039533967498e8f0a063a42670cfb50259337600381d099b7136c6148cd79de6420a27bc24309ed33561208f048d2f130c34b4cd1848213cc64e8c38999b02440684cc980be3002662c09503c932ee787820f039531063578613010a310265bc3f3048a3d4a657c5690b5532b644b863b121132a607781af02b913de27b84f518893296533805d1b2d20862ff882099433e8c1a94c9f9f46299a64ec24309ee061464dc46d137132661f1904299272dfc35e88d89923178c647cef3019132362f18da5019127e650886df13f1322e8418f59069d322601f8c878b363c7c1da4c858b2a04f410d4c2987ce30a2641c22701f6072a640c5450c5128ae51586db115d31fe1e6822118ea030263dc56903c923ce29581868c5b41dc31688f29043016c116882098eb3c7c3094c738c3a17da638c1610a4e0562637c0fd02c131ae2a781ce98cf01b41764c658092194c16e4c61841e061262fc26105e523ce1e484b511e5316e113820f0382056262cc40f1ff904de09b821a820713fc0814c57841e08040e64c53839a313600981ce989313d427b82430b2202ec622cf050376106a3d2c3d304c21e941a2419f843e0f340cf86da988315140e949a58ace269261cc11303090506167814081b7091406d4c31848616442b38561186130d600882c69863400410d4c2d8376086a614c05b0195309e209840f0ae51aa635481d2984b086c09e841a984327e41a98880978b03f40ae4a73851a0af2535c26105dd299e02e83e5019526e61f982450b5526be27b841a934b158420d48f380960b72350c4b50d41209609e8ebe90430f8406547d989ea3afa3e1c23d04351eb60d780ef0892072a3d2c3b105dd1b7e25690808db7)))) (q (q (ReplayFast.packedGroup 6 0x361e6f98e8299df33bc6c38d8b00f237426f9cdf31c1d36c674d8db11eb237126c3c07500ee361a1a4c3b107460d227bec21d01813dee82c86809edf081c0fe81cc9ecf0f041e187889ecb083c0dc8c389ebf0884531432583760c9275ec2a11d3d1f0e05d87c28d330f0c34c4ea98bc21a0a74dce9b1d520a5475e4f59852636e274dc29b05423a6a7abc147028a37b2216c43b085a13427a7c43508720732604c38906fe30227a6cf350b313d1e2f087a090fb0f0c1de887c8a270f642894f258ede1edc68987b09e4740341b44a5194a21a0278ccf4f030d3bd600b8ef49e1715340e64f0387820f0c1df8902864b152c1924efb87820efc4184ef5868e07241a24c25844e309248ac3c107860ef448a4eed9d623b0414d8dba9dbf08fc2d54ed7847e158469b4e9787b642440644e8f8b2206e47ef4e758882153a0e9c20f0402074a730c3f501b9396e024888e9c370f041df898a9be701dc6dd4d9b9362366c4d04de382d6059c73a4de182da3a4a6ecc417081e153a6e6cde1029639526d2c3fd0bfa032a6d1c22d18f1366e0c887aa9b2f36ac0558e26839f073c29b8c6b950231aa6bdc65507fd35d61c88d7180660a9a6b4c3d506b934fe1168552855b08842f98ef9076a0ab401f8d3e9acb199c78b86de9ac33c5c2cd4551888615426acc4330259076e0ed907e8c070f8c02f86028053016c0144c29845e30a26aacf032095321e1f88fce83eb08ec0fa4925864e0eea310c46b0a79180e275904a8bdf08c44929054836f08ec084823107ce176464381e282df17fc30181fb0c4206dc2f7816e9a7703c469d4ca19942299a17bc3d305ee355417a44d782b2126421f84c888eb135c23a850e9aab098418b4d439a6616a46324d3f894e057229dc53b0aa130c61108c309a77014c0ac45418a8206fa0bac1a3046a08940ba4d37837a078a4fcc1a1021208ec4fc4d338342042411d8f289a5f065403e4d2b81e2349e029815c9a473bc482a4d1f8a6e15ba68dc3cb05b932be11f8cae9a1f118420d4d0989ba0c0a680c23d1a3533360848453030e24661078918999308ec08481a71992181436b85e32106156426a90869993069c11883e7069e032402b8091195b32b42294c61818e024484585d90b523182656c20f0bb131960d38c4d8212406484580cd08a5075e0eb8182952f319436441f59dee3bc454b820f189905d609d86cf0da617fc626417182ea07d40b84c9388720572645c30904c2129c1794c5f8612317a63dc46302251b3e11083cd0be63be43674c4d8462322a618c0fd1e3e1b7a609c40f0aa11b3e1da86cf0b352e0621a855082230f34110811107692dfe007800d039526be27a89ae95e7126423484f8957b0f9c11880c8869f08c41a74a9b84de02347a54a9987a60bdc1d8834c951f002c1794a138012072a28dc28f1dbd036e28d8a1301b62a3c0d485ba951f279c509c24b01b5275e21c843503a1106620c84150ae526a619182611e95248e16482f681ff03fc0e8492188da15ca48cc5a9124123661f785aa9103420c11883e72089077e085818681b7036c06e40e789aa168206dc1df0a36036c1118235135223640dc80d7017624646808923151e220450980e7021217642c981e3012a4042440c5451102275c084907b0b692a3e28d822311b206e406b80bb1232077c6298a8f183616d455e89b9182630c41c2843b086a339248cc0d7017623640dc851b046a088c54789190b6a16442d4821b124305f40f14919951e035c05d88d9037226a411181df0b6a2af44dc8c530372146c2a2892118ea12bc48c8c31070a10ec7484a8f91b231ec4d44a1182f63efa46ccb8111b2036c57946ad89b21ab246ccb81044626a450885191926333464688d9008e332463a4a119352077c54788d90a36313402b8a10951f324c4d44a2b86460f4c130834494230f3434c49a98a36036c5158a11195a26a2508c51b0446036c44b8a99145606e42f086d30b5e2a3c54d41df81ba146c06d81df16fe32b45084cc58a8a314a656c235037204240f185d90b6a16a42b48f6d030d2dfe0ef85af16fe31ee111851b046a06e406b8c5313af151444081090bb2275c0f180951dd12dfe0dc851b0446036c54c8a9b112e17843698a8f81ae2dfc2ec89d7012a135433d8a8e96ff036c4d449d78bb2033484641df83be2dfc51541df83be088c6568a2b198a275c28c8c7b199233367d981bb18a533262be8cc893af28ac65685af03be31ec5c089d7199a03d462b4ccd8afa333446c4c4d846a088c0c4820f189a315a666c0510446146c11a8c2d030a042c2b7819f028e376408d8cc98b0a37ca662c04711b132b65158b811927151463a88d883bf077c6464b7f832e2dfa616c59318593236006800f03a1077e01f80db0a8a077c63dc8d918ea2e02490cc1b18ea24820efca9903be225a440c881142528464d48197142131ce0c4818308d2044a600c3d31ecd01ce6d48e0900e6377a5c1c0571999220663a8880892b14dc24a854e957b091404a8c7a952f0f9c1188ef71de23232540c1cb0886073a3e1c1b90f85294677b86368b7b0f841bd85bc936f087c82045a78dae169a09bc1410435039e09b80e6924b1b5c30285529213092c6f1414f98e6053a28dc51b01b917be08081e28a37146c11185f50bde2362357c09509dd17be06e851b01b6) (q (ReplayFast.packedGroup 6 0x12b478d402b821a354c22683a9085204340e4824f004200742ca85930b22003c21e8c6d0a060b5c0158d5b13f61c944fe86310952106c2df84650ab6357a21ec429089a11ec34e8f3b005631b21d4c013021a072401085950b26355c21f84c90a02147c6a9844d1e360ca419a854f1ab90cc612585b6823b27c42a489f28027004c08e41dd93f615244fb411d994604360868589023904360868d21023a09cc010801d002633ec655833113e20024161411d996616140868d628237078c4e7410d8872043408d811d0afa35b208ec581021b111c08684390042007408d847103ba1114688811d1ade360c0078521075231f421e863900f233e42ee848e88e309cc2c983ad0b220ecc696845f0d6e330467141dd8872111c00e81dd088b117c23841dd894e11141d983a50872046c1a2810d003a34446b78d83065e11c422e846f0a0a0772238c529091911be23e8a0688b735fc6b3857b0239111e2968591200d07760108d291ad635f46c0842903ba18f479d8e3d002632c2222c01d1ced108e0b489b2821b00740868439003a14a42118c51091a117c621857b18a9108e21c811b8b26004c22340218042046c00b8d1483930edc1d2800f05e1047e6988c3f0532353a08dc28f003a00e208bcd191a9e0a4469840218042002408b4021823601a40108d21075a0e942ca83b704321114310845a823700841518d1d0afe0eb41d28595076e086422286211add045e0108017186d008601082a1053a0024621402180d2008407cc009188d01a621c8cbe80430a7c6b1401d803a01a41478f5100d2008400e811b001230ec69c82a31a6901a6010801d023603e469c806901ee0722034c11f01f2008469e8069003a046c69c8423022e33fc2ca85930836003c2348c690d4e350208fc01d0236008407c8d3900d21654237869d1e76047c16980f109a111be01080f91a62007408b8cff023634e403490090392350407786348393164c2c285511a8903e600e80f904b501a60348c33039101a60e48021003a1114034825b8b2a164c6c541c98042007408d80090b2a164c6238c3b08de072420d4021803a046c004802104b6311a0e4c44308e10086010801d02362afa010c01d0042403c23690048043161461980211ada313c0e480210aed313e2c98550986702c468e4ac38b2616441a1c46d0ad904962c985911a2d00760928343003a2afe0588d6288b735e42c9857d1aee15440e480ab1955007600e83ad041a084c1d98439197e409c23f845f03c60da42c885b50b6e034c04e42819e123eb2092c3430012311c0928439197e30ec6208c2f08b600b46198217041a1644109847f08be11740f18c55030a313c7f381690c322afc8168ac30c820d4426c82809983116c01685930b223e0c2b64cbf8b2a164c6874343868632d62c48585196735b42c985510392110c223ccfb0a9d0d0e223834316fb16242c28d6c86872df41a184450b2615540e48b7d816215de0558ca688e3161462844478012096e2c48c4280d302c469a402b85ae096a00ec01d024a00ac03484470afe00aa034c125001215fc623402b803a0494109820d03c200242c98591005601a468b8c5480d311c4235806888e316542c985910836110c2238b7d08e215da5bec5851b0511c62c983ad0b220ecc2b7836c888f029465f402b842608340f080090056164c2c884470ade3152223c0a50b2616442b78cc280570024015846518aa01a60528cc2805700740928213041a07848128470803b084c10681e100120eb41d9813319ea40a4223847f08ba11841b9801d18aa33e46618d4700d235ba00ec01d041a084c0f0802b042e08340c2859119fe339c6a08169205900ae10b820d030a16440158cb319ee0d6c8168b7d09b62de2015c5911fce1864320802b198240b40b48cb4a05b2aec2ae8ac2805716441ad802b16fa2de42c084d91ad540a60048133204f10e4620c5951881345668a8c431a6a0a5468e4d15a04e30dc14c8d14a04f0a4414f8c3a99eb164c2c88cf4a037406c6a75025875a16441d9902186d615c280dc29d1a31404e8098293052e3472809cd35053a3452807c5950b26111420d5007881616d2802c5890afe35ba801c58919d9375e0a38dd69fff12b406f4ffd9ffa214c25a882e9ffb12c425788308c0b1174234812e805700ac1ad828081d3113c07445a787ce08bc7c284eb0c0a169a0ebc20f03ad3fc626d86889fd7087c25780de89ef164427b4da587b60f046d243758116311479b83749fd3089c7828c8509f53f8e16782f49f5b116c7d646a785ae1a9c349437586ea170a7efc3cf06890e8e1d883a306893f761f4904e9fb70f4c1a24fd9a13e02fa77ec3cf1df91aa611380ef0d513f4e1e683f71e6a184a7dcd0af099216547dc4fcb8a1a1ac43434fb38caa3ebe1c983fe9ef73de41ff4e6584624152705c3d506fa0fea641c22f0a2509761e58c828043008412e47d9827e1f6264cc22f1931080e10a8025094e080c0af45178462145a06fc3c101bd381e1ec8f7b07f5378e6f08e071c3205a47054de19bc637847324fa9843e16627d3c21d01853e8e1ec83db12793e860fe81e49ebf08747af4da380b6368a7cccf1f20ed3e5e2f983b5007e089c0af820f0bc13bbe2f083b5041e3bba7c9d0770f813e4654f80fd11393d66039807700ea36126c5c46f0835) (ReplayFast.packedGroup 6 0x192a227c72506a50eb61ee827506090cbe21a8f3e853711c42fe84008433425c03f420d8aca157c20d41e186fe170a0a7c047029e428a0b0cf0d02c2154a0eec0930b7905863358600824b117c29f841a823f0fa480b411d8ae63a3c2b6410d85121054168406787820f6428983fb03da3d32015c3c107b21732010c0210056019c2c983ad0b220ecc35b900480cf3d44010c02b08e6004c10b8219040a084c08f8131004227bc086806703ba30ac6218c51053a30dc00a811d0022072c6258c2302c204920eec013042e0edc10c8205075a0e9410983b305460a846698d6d1a3a005408e80110396359c0b085c1024b052c4ce410d985e0a8c67640678026084c1028545039a11cc098820d021a310c14b806718760d9c0f089be821b004c10982050a8a0734151829b19a634d421780670c120d9c27f855719790086010802b08e6004c08f81310b2227d44f98205042640142bf8b7d0a8a049408685b70b6a034c43b89330c263c5c2f14125802a072c7e0410d802616246838cd319da347422789b3021a14946a740218056008429785891a9d047e009811f024a14bc1b8811f024a00ac1979003089e14040ee869d1ec63e2a197c52f0016406a092c013005611cc0968038823f00ac010820d0426047c0f09005075a16441d981252041047e0098473025a081410980070396002c19789c320260d9c08f432f800e0ecc1d2800b068e004c10982050396085c2c985550876056c00281171339047e1098013040a0734033411b8236047c51a84ad147d047e25a84af1649046e5938a4109622d3a033c20d0426078c4df402b823600ac29580208057046c0338593023e2e040098217076e08141d28591076600ac21b8433068a056c19784850b6a102c1778055022e290451c8d1311150cbe2c9811f170200ac21b8433092614642948d0308b63d44197445b8026085c102815b0b260eb42c883b31a2a165435b8d030026116c5678c2b0162334a567c147146516561978d028057004c2ca85930055047e00985950b2608141098f4f005732fc20d8463005604ac249402b8a52047c23f802a934710cc61f41178026268c6658c6302963432033c11b00ce045a211cbd711f2344c5e641178846102c5678c5d042608340f1836708be001410b8205002605642ca85930426106c00584331e9e045c68189a31465108e5678c5d042608340f18d47012a0d9c22f8595042e164c2c885b50a3214a40c2800b022e106c242842298bb0eb41d98cf51eba0da404d4acf800e2b3a61fc51f09952b3e56780a10152329a567cc97015e32f208dc11b195602bc6b1411b800e046a4b5c96b095e25b24f7cc3f0546353a4d1c01313de268c66c49ef828e051463b49b38a1210a40a390be9347052462e4423926627d44d98d2913dd0cbe10b820d030a004c102815b1a32356c1978d4f053e30fa197c9a3065e051c2118cf2865f0ecc1d283450026331c1978169159d354e6a98d5715da13645784d5789d6137460b4d5397fe2b7c26d8bfa9a8f164c2c8845f0ad9066e03a819a9a8b0c8c1a24d41811602fa69ec0f102b5236611c88d89a73083c10081ca833705140cd43af801e014201ac3af006934de29b8d369a633b5c4d74d2d9d8637a416b8e9e9a5332647798f849a430fd42dc4d1784663aba333c3d90ccd34461178ff09a1f08d40d18f2899ff0f641fe4cfb9f661b2a67cc1ed20ad33de118855299cf0f047d44ce3849604d266fc21d191d333e0a581451d0d33361eb867c99870b2c660c22f09d6017c32e432f8026334c667832f19bd17362e6859a98db085c6364cb59e2e41da36bcfb30dad1a9e1c486a6996735848414cb187ae0fe2651c1ad0d3531f67e583fe98db004c0ad4c69843a05240614c558026085c10281a302b519fe258867e8bbb068c2ee4c4f81563882623c37f01263a5a61ac5af1cc130ce02f904a805308b40144abf859640ba4fec22320c127ee224862893ef06e411981e093e3182c4e7cf3707fd1c9682586590be11a9e0458fd88c7b3de41fb463980be374231ac1a31e5d18c61f4836886630cc473f46219d02394c0a58ddc8bbb08d47cf4581847e33322bbc1451be1156e6bd86ca8aa33a6c14c82a3053e3a72296c3ef0775148614882971b65140e1488db687530ea462244d18372089c833449d9f32182a1c7c38f07fd111e22380fc83f7038c07281fa891f06946fa447b879a417416a432d865a1932238c05d069d11be111846583721782223c049206d11162f9843d8d063eba212c5491fa5100e1c3854907ae3f4a1d4cf1f05a90d362a2808518fd0d0601f827e867f001461a43319d2a0d6c722430f9bd20dc40a28e8285cf126424e818883bb109423d41c9843e12bc1e0859a823b0b9c21d827106820cfc2928fb908060c3a009c0170025046e6b180b1188d04362c48d6681f30fd42da4069857200e2010c591066100762c885b48027004c65a802101f201a400e4021996a004c0108d39002634d4813845f0b02351a015c20d0426117c231811a804332d40348abe803b002461d4013821a346401584390752004c042810d0392008400e811d19f6164c2a7411d810a16542c983a507660d346ae811d066a077450484ad08de106a015c3a90026021408681c9004200741d283b30056110c1a68d53089a357419a8a0913ee))) (q (ReplayFast.packedGroup 6 0x154c61f444786ba0cdc3814397866e0f7c381435d816a0d7432183cd0e890d7632282d901a60e142ae83df04a6093c1ae86730c920e5c36c84470e290e5e12780b5072e185a322c3370e821914069871c8ce302144fe4645866e0b643a5858f07ce1ba41ca80330ec602d41268253049e09441e6864b0c8a0a9a321c33705b21ce43a083810c2f163c129824f04a20f7c2ae8670866f0cdc16c87390dba00cc1ca8706888f0e541a043a3849a09442234337866e16cc16c874d08161bb41ca83a2866f16c416c83370ea2102c1ca83a30de10cde069833705b21b8438a868f0e910cde1ca840b066e0e8c377433781a6185c32183c50e020cf405b83e7066d190e37383a380660e8a30bc3e906461bf432186450c2e157c379470d99a2122a2afcef90be631142af86128e0f102c1d146fd849a093c23c82a48cdb0fa47e745538e060e0c37e43a3849a0e8a22dc3dd04a6093c12883830682190c32c866f06022e0c1af43a39b76002c74f4341849a093c6b8430d84c2282c2a287a50746129c1a08f8685b30c3406982d904b21b62186c6dd05b30b6418685b10df61d141e682210cda1cfc2d6874308b61cec2a982610bf6282c36685450b36129c3d2466d871a1c02330c66d191d0e662f980fc861b0b6412c830d0732034c39043998732034c3304701879a0934129903f0a923e72330c259049a1c8c330871b049616cc38f845b0d7a1c4438b870d04c203ac505870f0a8a06543578e7b070a1c72330c259079a02d42c6825304a2176c2f8864d07c61c62186c7450e8e1cf437d83e30b1a09341298251016a0f34326864f0cc20c3439d4661879a094c128858d016a19342f882d30aa708841e683b5018200fc042808b0aa5116e126825108f50c3602482da85b30c3418382d9060e096422d80d30e2d116e1868259049a09441cc83cb00920b6c32986c901a61c8438f822120dd0e6612c833d81a61bca16cc24d04a21d1439d8743079212b416c86570bf603f437d4337871a0cda12cc2590eb609643a285b30ed20cf43b5868f0ddd0cf612c85b10e89096612c875d04b21cdc2d9873308b602dc330833d0e021c1c39885ef01221c0c1f48fcf0ab20e642f1473784b2116c37d473388b61bec050845b0b6619843838731977e136437f45538e7e154c39d445b8b1a02dc1298251079a0884326864b0be21b042ff8c450b32151422d80a1157a1d1a22dc08501422af439889fd0e6d096612c83e50b621cf212cc5b10dba16c41f580b704a6093c1288c510e7a0c0412c865b0122024c22d87330e82310c39f4c5180ba1cf2621c5691f9d0cf62c6824d04a609441e2854906790e662c680b70da61b541cc85d1079a310c37f475d87ca0f9c3ae4c43849e094417f830100ba16c437684d90de119d625682d48cc31bec2d8870a88f712b423d4397872e19d47324337849a094c128858d0a920cdc3304c3f84a6093c049835e98770fc482749b384463eaa0a9c1530395214606d8850801f04ec0ff815b001e26ca1cdcb7d0736330261bc1af01de3382617c3c919fd0e6612882530c950e5e1cc83970aba0d72615c22101bd282e1e98c7f0c2602143658a0b1cb124667ab8918984706842294b818476069c84440e78466069c2ec908b0212083c2ac80e703092df611784eb0d11273e2ed8389139d2c6626286348aa3154458c4acf815e363a103c2071e2529ae1178f0094a312bc1e086c293df089c747403b86a6428c53c4023826600240964003804600ec00149c387920b2c1cf49b3834a3c424cec15d002e0bca48ccccf1bbd209e11f891888db0f4c2364825878e3502392c0bb19a9075e10381d6870f090c1c346b784663da2357c3cf1a891a861028c6c8d2f12fc41245d78d2e175a34ec21f0d41150e0de85428d33017452890488bfb0f041e188848b9b012413f45c18486086a2dec19100be1a622cac0810bd61a1c7d74589847a1aba2afc5450abd15b601982a88acb07341a681ca8abf021477e455782da05ac731452187b21692279c393078232c2236c30914d5109602e807c86af031406a435586aa0d5c72b441f81e204aa1c3c4f30b550be60848f6880e701cc7ac8d8900f2373a108c04b00922272091cffd0f8a1f3425687ce81d703ac101822304222dfa088c387084903ae09d80eb0222155a08bc1171b3a02ac70f4117814202946c8411181d608d409d8223185a148420f8d0f0222149428f907108da3b42088c23504461484075815703a204ec616843b022e3c1408883f505f2107c02986b50a9e0ca40088143099210547b2869b1dc20a3c03580cd062a157c1b881231c52027c6d7455f872638ec0918e48883f055c0e8843b0932145420f42f983120be40c14111827603ac0888557801e3baa088c52101d6055c0e8843b0a8a129c01f8235022e18ac09d8223185a00442a7855701b6034c20485b1215a157c088885f11be17bc46b455f92da2dec2f78b868aaf1ddc088880c8aab01fc84b83fc81d7088c09d80ea8aa3036c41345218276045c1118235001a316c101821a8a07154477685030a4236b2109c3951dd9045e11182130026085c08b8b7f02b1045e11182130026072c00682230426004c0e58085039a164c003808d0a9e3d3c21d8135022e26b44d38cf110d9154e1e782611e820ec41a3452f8232044a22dc58d078a) (q (ReplayFast.packedGroup 6 0x293a338c5c50c8606ac21e82508bbf1b6c07e8a74887b1b6433885df044a1b3c21e45df8bbe427451d467181d6177c1eb909d09e60e4c3418fd30be6293c2a286711889177e2ef8bfe8ddf0f6484d46d9920e13cc46186830446235c77c81b901d622546628ce68b8b190c36c85c48dc30b2401f82f68db316bc36c86e08ddb0954155c03308f20aaa370c25111861bac1eb84f3139e1a0434186590be63be45a183b501fa0b5455484dd166e00fc59084a700be0bdc16483028db316bc12886d904a21bac27986830be63be41da85db188a03f430982d5007e02142a284a713fa1b8457386e515ad1b8627986831df2184c16a84a70a8a17cc6228085076a00fc37086a913a91bae1288bfb1f5e30c4689868317b22fcc374c5f31df20ed4622861305aa1b9e01f80850a8a129c372c34905ed1b8612886dd07ae16f402f84f315221a0461884dd18561964253830305921b2a36ecbfb0d7a29fa36cc8ad12363ebc34186871df217ac35881c9112a241c0ca84dd00be143c03f847310fe00bc651411d985a0472365ca7f14ea13cc34185f3076a176c01f82f71511171632182510b8a16d232ac91b08ca2de22e2c3c10b8a247c32a84f317fd19565a382210d0617cc77c86db076a166c54a803f094e32a450745df87b21b2a2e2c3c10b8a2aa45be8b2c8b8b0f041ec83fd0d063be42f986550b8a22b46228613010a15144fe8aba8b8b050c1e083d907fa1a0c77c85f30d023bc4280858d045e2df434485a309c2241c05a80fd076a176c622861305aa010404384270a6612e435185c50bbe193232ac3d90caa22b484d8a288cab0f041ec8b7d0caa1b2e84d8a7e8cab0f0432a46738c8a0f6448f86bd182d19565be89068c8709443218b451f5e1a0c2f9835d1526428c48e464384a2190c2d78c151f5e1a1c35885eb0d0617cc577891d21462d14549824b17fa065426e805f0a1e01fc239802f0d362832321c2511832195460a867315de30641ec8643034603ac5a24673845e3fc41e1891c8cab094432a891d18322d140d583d9072642840758a928cab3064577891d07862df45fe44ed810205ac03d44ab83f2087c11883c107fa1a2434086831dee3bc477c84710bc63ea42cd853308a2109c25584ec8c8b3fac84d891a8c87247484d8a928c2f1b3c341460181d62d1a2c0c1090b02015c63045d380b608b41c98c788acb068c075895a87b726645778d2917f90e8e06d8b40866f2dec6648a0c82df08c405b858f1852016c09c86330ab205ba007d071001d018e1f284dd00c635547c2425184a22062129c22701de06e42b24251866e1e740698251108e0f5c41b425190320cdc3ce825104a509668208f3520f1075e0d181d7013509467b38783109609443e5883708021fcc3418c2b0be63be42538c45076a184c042803f0a8a1aa43d94251909609441d185af10310946426884b0f060fd42dc82590d0617cc77c8c450c26201c042854504a10e8e7f58848867b088c0dc8ea8866f0cdc1d18847103216c419e43a38f06212c40c83db0fc20f041d185ab844a068c367868307f90f6e41b822d00c636921d1c8190f96212c3c1833d074621241ed85b1108d0f6e31786cb0caa0f342008836874716bc19ec84d067a1f84694883686bf088c0dc85e105b106de0dc81b6867b21343c1835f108e212c19e87cb103216cc424862f0d823bc483588368707031406b435f818a3f5219ec33d0f650d760d180ea867b27e4403433787ca20da16cc5ff0da6178c55e85590122345a12cc3cd19fd094e069884684a327f43f9424f84d242a2126c327083507e62d5824d04b20cdc1e1825304a207e42c680b5203e0f5c6898756849b07e41ae8259066e0f0c12982510b1a02d480f83d7067a0ca4126824f07fe1a0c3438ef90c92184c6ba854505b10d7612c83370786094c128858d016a0d7480f42d984b20f5c1ea82d90eb10cf6372833704b20f0c1d141f984b20e4c12c838303f21c8419b82590786094c12783fb0d0219bc19e809106be1d8c04a8734867b0cdc12c83c307f61a0c2f9825304a202d480f81f3191e1d8406086870c92093412786ef06a635d43aa874f04c2028465c41f984b20f6c19b83c30b560cf41fd81f903e61a0c74b85f301420302220c44104e116ae1c982588aa708fc2b085aa88b70c8c1f9836c870f15a41c34337866e0962223c13d20610cde1c98336872f3dec835438387ae1d6a1aec3d70dc90d0612285690ba50b663a9875714561d2212cc25905b10cf61298251016e0f6c80f433784b21c141c182590e0a0cf41ec858f066e094c128901f07f61a0432c8703016e1bcc37f82590e0a0d7402b8d010df10cf6384870b072e096438283410de60f6c19e439784b21c141c1c3c10e110d0612c870507fe1a0432c834105da015c37f835d849e09441eb830086830cdc38180950df10cf62c6825304a202dc80f4337867a0d0404886f90df61c241e083d504a6093c1fd86810dee19bc19b8d1686830cf4127825307aa0d7c79986851f5d0cf612c8704866f15646b442d98e5e096406d86ea84b30cf41a0874707d60cdc3a082d90e72096438982450dba116c39e4341867a0cdc16c8253049e16c43b2875101a61c8c37883e101260e0c1af86730c920d0219ec35d0df60d7419e8231088e0d741cb833705b2024c06486011e66) (ReplayFast.packedGroup 6 0x324a3a1c28308be0dba14dc3930e8617f414d47439a0227444ec89db0cc621ca09ecfed02791c663a180050e8d0a6e38c829a8e8f398412587468ecb0fbc6574763842e05623b0c32705c50c4603683108ea728642f08886887f029472543118e8a00e41fa8743062210fc3a9429b936a26f414d892c8e8710fc3a1475d87fe425c03d475b8ad6079a2b6c3910ad91d661b7836b08fe1d5e193856e8e8b01b43a2434786460d1a3a7c0370e9d1d560778c37025a3d0c1b4474f848e06b419180f1000a035c0ae851f0e350d1e0058007068d04f609e84fa8e9700140788f5302ba356439141db864600340ed834b1fde0da2302c5b507de32bc0788d2b0c0a3fb23a2c755006e1d3c3a28e6107ea06b43a583168eab1d3c73081ad0ea7014c3a8c39319dd1d3e1fa87490e9d150e19385428e9f1d143a783f5006e0c423a7ce610e9e1d1429481ad07ea338c09980171e8624423a7c3f5062a1d122e0cf510b81107e65b841e8a233e6c2c285108e9b38542be8e168e97131469547499a02035a3a2ce61035a1d140028747872619da3a2ce61035a1d0e1c98d868b83170423081328a87158c2a145c1826617040954741826604ac21c827c8e7f018431a473d9eba0da239dc6130b2e241425689288e73365c0588ace8e6f103c71c47359b5602a46cc4733819a035a397c72f1f6d1cc61078b7e85cf03c437f415f846a04ec112863502be0b9c264472f8e5e3b2c2838ed28e5f14142848ecc8e4739040ae472181de315c787471f81ae0334643471b87e2034438d871d81e204b238dc3f1201a3d441b447199f460fe434086591b4624dc49a86031279150671380a11c8901de71280771bf110fe1258e6082bf057c21f815887670ecc2a0821a8e2f0a8c14e8dae8e2b0af400582c48e2732a4006870e8e2312b43c3470f844e1eb234bc5a90d2d09b62a6826c8e1712fc5e246978d2e0832180c3d705960c02196c3c3016a0f5c1a98049059609740f9832d1f111c26515834d13510e1e1f783868b8310e4245441380a626721dcc3b90fe104f609e815e8823164409d85c0837f103c2098411037e3e3a383c0ef035e3baa382c1bf082e044a381c7e51a5220ea25fc4c7097e106a380c3c1077a210a37fc13b0342056237ec21907fd0cee2a4833a8383004c0e046fb87fe425c04046f9821a0eea136c26d1fb51bde09d81a502b11bce2ac8c648dd70f0c359c445211d1a767d78f790ccd19de6f48e8300ea383a140c28102e119ce1eb805f09ba412a332c23b20f914fe0ec853f124107e621381f88cc703f479b8c2e8cab08841e684ad152e1b7a0fcc1f91fed0cae19585648c030f041fe8f3520ed17b62f98eee87b7335c07e433780b62eec02d86b3133217b460c833707b517b62d883a28b9300cc03d45c78b263daa25cc4b903f31a942c3400383f2000a2dfc1f90b91161e0fc86628acb07e433b440d83f210321ccc1f90cc90d3e0fc85be865707e42e3412580be1374195405b874604942d983a30d3a016c06985b1069e265c5a18c1704462de432a82d8869f16c406982510d7a0e641a789488733068c2b281750c010d3e35e86730d1e2a5202dc39904a21a741d180d300de16c427e8d53069e1b6402d86ea869f354c27e85ed00b7016c1a785ff1df238642c386128bdb25444cb897f131a065402f85ec8dd7344c4c745df806601fa1a7c34f15e23e145ff4399874616cc128869d07460e6406986eb0b621bcc0ba82310bbe327c33946f187ca0174227439984a21a741d186f10dee0e6406986ea873330a466d85ff07322f9237bc2510d3a0e8c2d886f3982e30c45f446f195da30c456b46eb932e30c44c3469d874616cc48d83a304a21acc43389070d1e1a72359c0d307451a762d8891e865712b40ca86b30a1a07bc0f68efe824b0e8c195812489ef064409c869c8657094447485ad177a0cac1e8830b1616344c5d88ba909ee2b2c3228a5f0db6011c0cf85f70bd61bac1868b8e8dd700cc040814713ca1b7607a83708c8b1314029848e89ef326431d86d314be17cc26283b5007e0bd41648cc0865723a42d68bbd04a22e745d480fd0bf61b343098545009217dc32983cd016a16341f182cb13860b6c18c825506563f7c5d8412581aa2ee412883a311d21b745d480bb0d7a297c092803f076a09fc2f885f70bf6129c77886b10d9a184c27b8bbd09b23c545ae86eb031e1a843158b0a89ef094435e8a5f027602ec58589ef16b904961d188e917721b742db82510c8a2e7409283071a260c345d8412584a22e3c2c886bd14be04ec05d8645173a2c2c23c83950e4a089c4f7840b024a13dc2638c6e824b26e434b8c27024a3b0236ec6dd11d11bae2bc850e8dbb2ee41288acb032a19145ce8d1317622ea402f84dd0bda2e3c36cc307061917b601984790bd91b2e77383b48c8b0f3407e8049095a17dc32982dd1751016e02d805d15bd190e15e846b14e5171626e805f1f85115e27285a108ae0bfa1d1c3a301b910f64d289b8874710f41d18250887b190c2e2843d0b5e191411281a30d961bac367868309e51b2e0d180eb118519162d782510ce60f5c27986450d06225454883930be630c461589cf1fa631142538a890a8a02141a486ca8ce71b744834671843e294221ec5c50c8609443388673034610f2339c673112a3ebc3418a3b08de))))) (q (q (q (ReplayFast.packedGroup 6 0x12b4288412388b6014409184a30baa214c42b8193072631f426a87651019175667d9076894701443e787cd1f5e1a0c77c86750ee1116e02883bf07b234441fe86831df2116c25186952136249a251ca9d0cc6226222dc85320ee1f3203ec45b1cc2014403e84a30b5e2bdc518862d15c9128e3f287bb0c020f5c3ee445b80a201f42cf845b00a20efc1ec83fd0d0617cc25185570c5a426c45945579112198c517445b88b61f920c6c3ff0d0617cc0c644f78f7e19f4406432d94820c062f980fd111509ce446866314a90636305867d0f1104563df880d093a1dda03ece610b5e3f5402880551cc20e4c02883ff0d02196408a80571ec201f4180818d04e630ea08ac3ff07e208dc0288d010baa155c27b832d064604522abc3ff0d023bc464c82110c721c02196c6830be61c1403e86b51bd2092c28e8de0831b1a1c2f586830ca217cc3408ef107ae32642f6818d113a0cb4546407d8d0e17ac34185f30e0a1ad403e8191150a03f444944f78d06186c2f98b730e0a1ad4412889309ee24320e2c1c50aae38240b48e048437086c16840ff8a9a023407f471b913e2abc33a8aac8e3302946d547058efe182c3e347018f161f441c989f08d6b01240258892842308443c5804d0fa1128e454860b1449086e251821a8d4f242c45884eb125107167448e6f02ce384a0e0c1c503811a6e1eb8fea8d2f08cc4d9467980a20cda2ebc13b18450be611d82f8896b06a42eb414f843a053a041c0510f89000e041800288b71eec3ed845b0fcd0e763009077096a0e74817445b87b21802173c227048d063602581911975057e0458b0881e712c40c9850c81d720e43ee84db1079003e09d800e80a339840af80f300a2014e0298b1880a339840af85af01e60fd4028874900d6068c0c68235044a04ec2e382e680a3398402880f302be068c2d7822501d63bec3fd83d907fa1a0c101c80d0d9e1dda0afce6101e6068c075815f07ea1a5c06b85b503b702542b4845a82bf3f5434b8e6101e60fd40af85b5046a068c09d8225193a076c22d8d3b0c2231ca0edc13b0b5219e20afc3f50b6a398407983f50d2e057c05d8225082241fc46c415f81760894208831507e2068c2d4845b0e3e408c0af81db1da10636012818d04051a5e73080f3034603ac0288e6101e60e4c0d182250fde0f5c38083fb0d06107e3ba86cf0ff104f63b98d290efd03ce7ea86f7083e1a6c730822500a203cc0d885af0d2e0fc41c987191ece0c8c382813d0d691a6e37b80511cc2107c7b38393044a03cc0d885af0d2e1c6409e85130ab2381c11b83f50d361a9a38ccf6710ae1e2c41e83d707f61a0c123cef9048d1c1624487548d2f01440798e610b5e1a5c3fd87910fa634a43f746978d2e1bde0368d008d6b381c353c7a709d61eba34bc69700a21ea234bc0511cc203cc20f85af07e21fec09e8f67064606c41fa83930a26156435384890e3e1a5c1b646a787ea398407981b1083e08dc0288f670b5e1fec09e83930a26156434dc3f106461c7c1b48f5d0e351a5e3a781150265181623083688bdb1e2c42b8111108914b627587ee88930024296441f80a23c9473080f300a206c411285ed0a3e107c654844916fd17b60d8841f01de1a6c296c0071a721ad220fc39309a60ee40478fa51c6503ce730824b01e6014411287af0f6e17f420086831df21dbc3d48247a0a617b209ec22f0fa904567a18f2281e701b408a8037083e03cc73081ad07ea1812079c115006e39841fa80f30b6a091c1f78f5281e7107c08a8e6107ea06b4095813301e612042da81ad044a04f208ac3f50e921a5c20f8e61035a0fd408a8fb511b214b46954697883e39840d683f50d4e1a5c37b81270a5a349a37bce61035a1c7234bc247035a0fbc34b8cd10e391a5e0d68697025a122c02987468d2f06b411280f3027b1a5c46c80530279107e20f8fd48d4f39840d68133025603cc79383f50e8223642da441f80da398411b81ad044a0fd41f88d010b6a1d2c20f43b38eae0dba0dfc4850835056611985c6801f003c1d7821a80a30144730815907ea06fc296815780a618d2028c3f51cc205640ab81a300a204ec11282350b8e06fc06b82e7812a1a2c12d90710b69096e087875a82af0fd406b8e61044a05640d18051027608d407583b3037e0fd41f882e71efe343c066825b0d1616d428f86a7000a055c67187048d4f089437b80f10e091a2e0d1813b0b27089439f425b846a04ec112821b0b6a164c62a84c31a16096c1b942e79cc208940ac81a3027606fc1fa85b50a2a1cfa0dfc15907ea0fbc35383f501ae398411283f50d16056409d8235034603ac1d981bf193a0b9c066871911b219e661c86790d2d1c661f785a906d90b9e11a81a30276089402982e718e506fe1f7815907ea06fc353ccaf0ad2035c27acd01012a06040f341bf87ea035c7308159034601442d783f5062a06fc06682250346014409d823501d60ecc20883ef20fe0db20dfc13b03463274112823501d616447bf85dd02be13d400681bf0992056c2978d87016202bc6c8452d898a16d2028c02500a20636253818c801f06f4087800e86231644296415980da056214dc3c30d4d056638c83110e8a39840ac85af06120a6a0acce6104961c643a283f5062a014c06b8e61044a34043a880070012056469c89be8e3301b438c47478866) (q (ReplayFast.packedGroup 6 0x3be40dc8591024611bc3e180ad035a05440e685450f6e17843888596815b089c0fb859103720efc1bf83d507f61a0c2d7812308de1f0c3988ef9015a1e243c384ad0b2e32043b740ad877e0dfc1ea83fb0d0619a42f98681044e091c05688430f6e03bc314854d0e4511be7a3876c82470f541df8c47024607b43f28fff0fc511164598fff11610fde0fb807d04a21fa41df83d506fe0fec3418ef90eea1fe433a85af0fed02b605a831b191e209404580ac870f0b2480f433980fa0942161c0ef0dfd07de69081f700fa0b0c1088339123e22741ea860112550ce62228510858703e41df82c30cf20dfc1ea83f90d0617cc19c88df01fa2e1a19cc2c30cf20efc1bf83d507f21a0c2f983391df208940dc87530e2603bc31484a703961514042859704ba24aa19cc8cb01fa2d4a161c07d0f1609440f086830be63be430587d10586215433a8856815b0ce40f980ac85871e2c0f086830ff606c4112878b048e215a101d0770f1107de31e83bf07b20dfc1fd86811de21a0c32c820300aa0fdc161838708de133c1968601113207dc449432d865a226a237c63d040611bc1ec837f077e0fec3408ef107ea13dc11185570cf6221426a80e70e6642322abc1b90aba331403344f787b20dfc1df83fb0d06186c33e88c888df0f641bf83f708de0efc1ec83fb0d023bc464c890d0d2a224a237c3d90aae19f445943f7877e0fec34184f7031a1ef43b8846f0f9d0b0e1ec837f077e15a41fb420381f218f41ec837f077e0fdc3408ef10d0606c4112807d0b260b0c101856911ba192e82a81ed0056129c34542c387b20dfc1df83f70d023bc432586811de20b0c2b4c6811de215a4341464b98421f522c9c2251faa02ec325813b02b2164c26190710d22043c6874593827606c42c9464b8c7a0efc32583d906fe0fdc3408ef10aba308444f88b30d6706e403385450c5221ba33fc0f102b9192e0d883d906fe0efc1fb86830d023bc432585698be615a41a9464b844a192c33f824718421dca33fcc210fc9192e61087d28c7b01f419b456983da41520fbc58f0596136478a905705fe0d640fb864a870f2374300888c866708c462342c39142308446b4273870a08b62ae8c82824708b4623408389b22efa03ece6100fa09cc0918fd5058615a40288f0301060e1c19984f507ae292484d869b120515a60288bdb07ae15a2161c07d1faa048c13982c307b218f41e18faf0d023bc4359463d8c7a014419983d907fa1a0477880511e2a156433f909b0d67234404a80e710f119fe524845b14690b0e139859f1ece0b0a31ec3d900a215a22fcc82f211e29da041c82d010620c22b4c901105e426c53b45659e6a07221c3c05104e629ec41983931e061592091c0510b5e09cc1c38a7b1066048c1c983c10acb0ffc34185f3211e24121c3cf0307b23f54028807d0b5e09cc16183871492426c468438787b23c0c1fe86811de21a0c04a824901ce0cf484d8878867b29e4448846514690b0e19e883084d709ac01b8487058509ce03e8fd504e613d4028838702290e7633a80fd0f99045608a839d0aca087410f88dc8acb29545298c31111913d62b484f50ec90e761ce85f907ae18045c2867f11b90e7652a8a4b14a60f5c7ff438784e601f41c385af0aca050c31e804b073a2d8231eccfb0bd915961c385af00a229122aac0bb1a020254278c69702f627da196c04b0aaa249c0cb890884e70cb4028827307ae0f642784273877e0ff434185f304e6180430588dc84e709cc7c8870084e709cc3df432d9faa0fd406e807d012a01441df832d09e208441c984010aca1a0c2f98510865b0efc1ec83fd0d021a0c77885f3065a180430580e711090cb6028863d0ee20cb40dc85d910d918f6028861b044606e42ec86398bc226b230dc32d0f7917e65bb849d11a513c6543890f093a301a0efc1a909e2077a2c0c1a70b0115ae0848453030e04fc80c856b09f117b67c9881c8bab001c509400f8026003a2e9c60b1481171626e81930ce116864858ccd11311596495890f199a22722adc3d90c7a16822aac4b1207914461da860b153d128e05a85f9211d03ce2f98cde80fb01f402880f314461f6c453909d15a903ce78180f288ef156c0e444758ab2116e04a8d16867b0e4c419877d07b220041fd833d0fd903ce03e80f300a20ccc418845b0b7a240a22dc05114f10cce4168a710d6623ea079c07d01e601441a8845b01060ccc2e285bd12010cce02f83d707fa1a1c35885eb0d063be4340865914ee1c9c448819509ba177c28784751856184c2aa830508ee0ccc25485470c821592041c0830d3620ba22dcbdb105a29c435e88fa87df087c12c40f39cc201f41f7845b00a203cc25185bd0b5e2412251c5af14f5116e2d7883287df01f41c9822f07b2014470384eb105a29c485088fa824716bc5f840f38b5e2f7a03ec07d01e6048c1f7804b073a2bd42588faf0d0619448558ae2873b0efc1ce43ef824603cc2ea87e4824703cc03e80510f7628b45178c31111103ce730807d0246128c22d8051099e01541c9804b03221a541df85d307fe4264341868700ae17cc358908f125621ac49383ef0472340407984b11ea605b46ed44a3824601442518a9d1f5e0e4c34385eb032a015444d80491a5e020402b802f049633ba251c39307fe1a0c34385f31df21ac407e8899032a) (ReplayFast.packedGroup 6 0x6c412340eb88ca0e4c11783d90786381c1fd846f07b20f0c70390a101d5123e3848a6888df136c3408a831de2308433c4465980a301c41e82210d7a2a1c33c83d506fe078406f8fd30d06129c2a285f3076a311401f80850d522812079c33707aa30242e190a10d0603cc421444582222932214c4270971100e5988403167510365a1837516750fe61ec811087ef0f641eb890e877f301c26e8c1e873b1c2c20d434da13a2a9219ec20f044e178469c80ef13750cee1e083c311910cce2ae8512865b2a14851890c86571374338431f9b760c7638b818c82a7054c144431b870240e218ac13f1e550c067118552858709bc17940e381c60394313427b89b232ca13cc31b067507de65a905483e703bc7878721069a34e20f8c3cb09620134305903505b906367508ec1053e36f20a9c4671ea2061a091c0910cd9046e11382c280770fd403e83a3023600ec0188f031c161a0c77c85f306fe0f545b788d1100242841da8c4505aa184c524803f010a129c2a286a913a1046e018803b15f5045613c827b0655019e0dc80fb044e048a01dce611e06004c018807d066e382c34186691df200ec08a8067120607244488339007a15140428f0d011a23f2033c501044606e433485f30bc2019c11180fb067200f42a280851e1a02fc5f0803f0a9a092c3914115837204542d78900822b088c2f085af17d900ee0098f0300fa00c419b8e0b0d063be42f988bd164e0ed416a803f094e16bc08d89c5035a19fa009c03100262e94018801316e201f4018801317d200ec5f883c11c161a0c2f98ef9120a1cec6228545010a27f459440139e0601f4018803b022a0cdc70586811de21a0c0a98ba316ae3be405d8ba10cce07244718b05158a29640dc862b044e004c091415380fa00c401d83371c161a0477886831df217cc0a988d116de2db41da862f05aa199c01f8a49094e18d455a4153806200ec03e83371c161a0c2f986811de2054c4818bed00ce199c593835d15b1054e0188e0b0d063be43408ef102a6199c0e48e0b0d06063411181b9067a0d742f088a6831b382c3408ef106fe28d43258aa282a717cc48085f9044a11945924115806200ec03e81150782386c5f68be701262efc26c8bdc822b00c401d863d066626244b883330062382c3408ef10cce253c4c586831df207244a2835d12ad00ee781803a81b303642f8406794f2423c418403b806204540a98e0b0d021a0c77885f31df200ec5d288e3174630841da82d5158a00fc253848f14b21b6c409403b86fe088c01d89051206157403388d10a8a17d201dce0b0d063be42f986811de20dfc01d8bf1188a184c042854513fa2dc201dcef90be6415461081ed0182030c042803f031a2b641ae803b106106360158613094e15144fe8ab5091e292436d880082a7382c34086831de217cc77c88bd16522c9c6108221160a030c5938aa3007e0b542538635146a1b6c3f64115806201f45f48b9d00fa00c447f83d907260fec5b58b210d0606e411185e117cd03663379074815b024c4b140319cc207dc2d780ad00620452056c3bf03ee02b47ea80310c7a0dfc1ea83f90d0602ec2c881530b5e036434b84a1104e022604484fb08d21ada0a9c0ad006207dc7ea83f30c7a0dfc02a83bf07aa0fe434185f3017616441fa85af1372154c26783150ace054c06c82230d2e06e48008f4f1502021412e832d0c02168443681a70e5d036626780551df217cc06c832d0c020c020a9c0ad07ea07dc2d783150062133c02a83bf0c7a0dfc1ea83f90d0617cc34086590496054c024909b01fa37bc54e4153865a18042d088930ce62222018ce6103ee3f5401880ad077e19e41bf83d507f21a0c2f98153031a0d7445b418d81fa0d745804153877e19e41bf83d507f21a0c2f9835d1a8621c407e89ca807b089401e4031815a0fd40c6831503ee3f541df867906fe0f541fc86831df2054c165839d03e607c480f831b00620c74458871b116612b42cb88a10a8a0ce218ec3bf0cf20dfc1ea83f90d02196412280bb0b2219cc61988c7122613544dc88db0ace15840dc83390a9a3092018c679073a07cc1bf83d505960efc0f8901f063e0c740f7822507f21a0c2f9825d01fa02141fb8031158200f607d901c80630efc1bf83d507f21a0c32880491f1242ac21485f301fa0b2c34385eb0d02196434686731866017c3b384e309d213b401e840d006216fa1fbc3bf06fe0f541fc86831df21a0432c8b4f0ce61c6a1cec3bf0cf20dfc1ea83f90d063be42f986810cb20d4c2228673124e231c2cc854511b60ce611280fb1f01054e11283bf0cf20dfc1ea83f90d063be405d859102a6243445f890b095a165c43d88d30a8a03bc62b87c282a719e41ea83bf06fe0fe434185f30d0e17ac024825d01fa02145718b331806065469786fb14062ddc02b802f035a054c039418d8b5e07da0a9c2250372054c4f7415183da0d4a056c0ad00fa0634128837f077e09441ea8150831b02b40fb833906fe0f542d783bf07f61a0c77c85f3031a1dc41ce87ce839b08e42c0415187f61a0c77c85ec81b3174c08d82d4815b02b43fe807d03ee16bc1df825106fe0f541fd86831df21ddc4068675101502b60fb859107ea0fdc0dc80ad06ba1c9406c40ad815a3982091cef90be62852056c3f7067207dc11385af077e0dfc1ea83fb0d06))) (q (ReplayFast.packedGroup 6 0x222c52083930786344c51c8709146e28cc019814e84e70cb413988c90b8a22fa140cc35018509ce84e90a3166617cc6898683059a0e3c3848b12826f23244458feb118d030e02183610cf2030c3fd8f6704e5030e33c8051018604dc7d786830be6004c1c988cb07aa0fd45a983331fa630ac62286e7076904de117869d073a231a061c6790026131409b88cb078607845a986830d0e344c11085f31df2192459f80c30182184c116803f010a15141848a99166a0a0412a839b84ea35d209bc39b045e0dfc09b839d878607e21ccca3f2136231a1b0c04306c21fec7b3822f0a5a1a221b0c361070f290c465909d16690d861ec839b06c10df646490a114810d8645f909b146d0cce48a83331a220d3e5a988cb139e2cfa199c8c7081a2d3a196cb31118e16f451f432b9f52184c4454321832a064451f42cd918228e459585bd0fe10a063f58b1307362c7a13bcf491f9226e2123ca03207e27fa116c3d30be63be462283b50c260b54042803f0a8a129c1a482f481b303646474219811a407207bc0f71e15083610f84772082244a0c9c6830be6428c52a412d911a11dc46d40ab8b16152446a4043808639842d7824b0156088c1f982450b2202ec01d819303720c0401e812d190a26e42b3800d0739064e65b8d050cf217f4705868310e6091c4ec414d80be0c0a055c03b07e6088c1228591017602ac2ac85af049605347b3821907a6083419b839307aa382c340866f032606e405c828084333d9c2d7821906820cdc7058277045908660e082cd101505362d485af0ab20fcc11182450b2202ec0a681b906820c0405c833707aa0dfc1ff86810d0619bc2f9866904320f4c140c3bb06320d8413bc09118cd08661bf8c6b010a08647498191032a0c8210cc37f04320c8426e82811125086648a83d52136086423b84dd065908664898279124d05360a68191032a294a0a6c14d07ea083419b8419184e0f541bf84cb07fe1a0432c821914a6292c02f80eb09ba1b84181426d85920bda10cc3d521360862106c3f30b2202ec6008323059e09b4106414d8666065419582190502137413b814c86570654195414d86560e4c1ff86810d0e187c32c85eb04320a041eb805f02990cae1c983ff0d0617cc851821885032a146898a7c8157164405d89b90b5e092c09680ab0327202c14081930f7d0b360c9828083831dc43e48d130f9d04b604484a10d2d02ae4dc84d5196e02ac19b837f07fe1a1c358812d032a143c239802307aa0dfc10c90a1133d04b665b83f3048a02ec166812d0322294a096c12d005e0dfc37e805f16e904b6099812b19a213ec25081c10e7102ae65b89b909aa02ac096891506660654195802f069e0df41c38393029e2a121c3c0470b290df60ca89cf0d5629f41c9814e869f0ccc0ca8218825b26e41f982450b2202ec60082cf09f603d4668812c86670c841998c030b7a249a199c321032208644e785bd17e90cae07a812a8643226454e8d13151502ae1fa82cd032a0c8404689a9062e00e471280ab1b510c861c983ff0d0617cc19089ad065a16f4442432187fe1a0c77c847710da40fc4d342cd9356220c2de8a008537214c3c385db10810a06406880b0f7e0cac401427787aa0dfc10c90a1088a2952116c6810d0619bc77c84cd0f0221043e4862f1085086646e88db11a60cac44641f986fa0cca05fc3d904b1010e02180be829f017c10c8cb0829b0c142ef8280817f02fc0a68779073623920a6c0bf11dd03ae02f9098817f02fc0a680eb066d04de2ae8137190505360a686d7193105361c9890d0782320c23a88d281d70dfc0758f7b193103ae11780eb1c1604de1e0890c81d7348c34040e58f0e1e240e48770817f00ec07c890f017e014426283370f160dfc02f8887195200fc3ae802f0066328c24488f8817f0f5c01d80bf07261e2c495889d00be06441e084f3043e1bf484c8683006600fc77c88f91916166a05fc89d12560fbc48b40b9876e04da021c043002602e405f8857103e0f5c11083c307260fec34185f31df231142cc80850a8a27f440740bf845e13ac1e18688817303e41e184010d0617cc1cd85bd07ae0fd405c8679098a0dfc2dc80e5029a2f5c05f8c1101d60a6a05fc4c50786317c01f80bf010a1c3c50c414d8736017c019875d01d700fc6548a1881cb06c42628f9681730f0c20086870c921a0c77c85f307ae02d405d83f5153e1ca42c6822102220ed4622859b0b320e4c546803f0082021404384a70a8a151c62f8a99004229bc12a8d7504ea09dc1d185bf07e2300405c83868087004c075846505a60fd4021837f0cf20e8c0fc80e510760e241c888350e12208a072c139043a08bc1ec858f0a020f0c85180470322128c2f885f7029e0394778861d0b4614840a684510a6a1384215834f0d4612dc2bd8c7483f32a141c48391091e29f2021c22f07b2163c28083c3016a381c64183fb09c2139c34185f31df208b433c81f90dc620ec3e38221005604441da8c450b3212cc02180870a660e642c38321059a407a0fcc3d907860fec3418ef90be6428419682210b3214cc0fc422d878608b20fcc3d907860fec3418ef91c0e163c05a8221005616640fd81f888cb20f45d78c0708de0dfc232446f980e20f41fa867907462a1c85185f30d060e3c5e487091a262fe2232c22307aa07848508683150e) (q (ReplayFast.packedGroup 6 0x4041c9891507e206ac05d8059051235246a68e0f1d620bec17e901f1d8a0c6428c8369004615bc0be8c2c80b324541eb83fb0d0617cc0ef8d0100a206ac2808165051e12247418e0f1d82016402081b303361b7202cce0f1d060f5c33b8d8700ea01640e0800d0a8a10840e880e90a5e39aa0e0c91507f61a0c77c85f30382072646e8fa91119070685183b514a904061f881ab0b5e088c18485290a3a00842aa80231ea2042c08080cd2076083c07a81cb000e338a0d9c3b51f4e1f3a05fc393122a02fc1fd83d908de0fda00dc0311cc2006403e8051003605c40c9c393017105c611181b908b602542aa825b0ac6073c1d283b70982003417a401b80623984028801900fa0e4c18480210aaa02e200cc63d066e19e473080190036022401883f50b6a0e4c1a083ff0d0617cc77c80e502e2069c066814587fe392c74180a1025b064c09681b281cb0a6c07281c10392337c421401b8112006a01ac9af1371006e73080190cf200c41208d0104460fc41fa85b504960e4c0fc801b006a334424584370866275c00682f2806b050400280090cee0c3c0e0401b8062090468081f907263a0c70783ff0d063be42f9828f05a600dc07a82651b0e36ec1b88e9f01ca070400d8145104a00d20fccc73041e2dfc6298fd105e604ce00a8017039500667308679040602241fa85b5068200c418b828f05a602ec1c983ff02e2069c3088037028211cc3a182b70562121c1b7824d0ab203d40998019010a1a0c77c85f3122a02ac0728f7d038102ae34285cf032602ac0d9c927032e226a0c9c6830be631140c941138302326c089417187260ffc3418ef90be606cc0b881f9041a428c2ed89ac841b2214106886c840739841118679049602241fa80310b6a0c5c1208d0107e202ec48a839307fe1a0c2f98ef904060adc66882bb048e121c1268cef01ca03d400c8085188a030410e87ce849b0ba417582e106221f6412642478d7231cc1078f4e840700c41fa8393062e09046808203046f00dc0a0420398e6083c2ea8b7f19de06ca0fcca09140e1a6c4d341b38f6e1ec44e7876e82e3091c43d4115822a3d44011414181ea04d2099ce7b0366395208ac3f106d60dbc1938d0b004504061d9836a817f1a0c2f98b7311a6337c52540b990fa21cc1ff86830be602e404589d2817321cc060821d133d02261918a9a810f313c6cf40678c16080a020c78900821e02021c9291a52242a020c3ef0ee100f675f841a80633f54021803d008200c45514041808600f402083f5155e0f047d786830be63be444f903f05aa184c11080c1076a1b9c553403d9cc2010402180f900760fd405f83a306fe021c05c83c11c161a0c2f986691df200f41ba8067076a311416a8613007e021425385450dca2ae201ec223046e02ec01e88ab0112228201ec279010a00f445040b9844608dc05d88b307860784341866901722b04044c1b9067232142a68089087902e65748c890a8a0ce4560408787ea0e8c04387e30fca1eec7b385651c15021e1fa83a306fe0f5404383c10172382c1ba90a10d061ba451340bf80a20e4c05f87e30fca1eec34d87dc817f021c1ff86830d0e17cc77c86490172428c4e783b5188a0b543098a2d144e00fc04284a70a8a1c2454c86ed144102e645884771111021e51786eb1165010661a80431cc202e43e9872b1562004c1ec8aaf0782227c1108111154e02fc554837f1c1600ac34086830d0e129c77885f31df219241da8c450c2608b401f8041010a021c2a284270a8e19ec1848a99092e2a945508255022a35d205fc0430fa601441a68a1a8173004c05d83f502020e8c1ea80b90fca2bdc1bf8ac111660f0c0f090a103f21a0c51781ed0be613140d880c10d42021419e869681730f041fa81010746382c34180b9098a06c47cb837f116a157435988a081730f0470586831df217cc1bf83d50172311430980850a8a27f43ea90a1143902e61e08e0b0d0e19243418ef906fe088c11b80bb11121dcc45a80bf043e3ea401588a1094e06e405c846d1152229413a85850ad9040611b80bb07e2014408087e515ee22cc3778a2e817f222445a88ab043e02fa080c051044605c40808709004230040a086970faa287484e8ab68203040409983d7213a0444513417187ee222445a821f0726096401588a11156129c0dc83d3064602e41dd846d004104ce3ef83f90fcd0406454846507f22b72075c5df02921d72061c417182501fe16483f11801010e02180c300fe3d9c3ba803b0ff219e41bf83d51c16044434086830d0e1fc433785f31df2192462283b50c260b54042803f0a8a129c54c825504c21fbc3f58275054a0a9c04f857906c501fe06180431cc20a0433c80eb0d0e1ac42f586831df217cc34086590c3e04cc5a78b33032a017c26e807f02e2143c08089ca826719e401d83d507ea04cc6898c45076a0b543098085010e00fc02084a7084e15142a386e51656100c396805f0952045426e8304826722fc463805f09ba0654438807f02e2143c080c1ad005e04042398132829f00fc253826c81d7382c0f083c11191030e061804301d61ef43f487f90b5e1fdc0a6c69b0fdd03ae01d804307ea0a04190814f07460f541bf813707320df408881e12142088451c86810d06037c51b83d3045a196425384dd01d60c5c0a6803f04c2248a0a7c32104e6) (ReplayFast.packedGroup 6 0x14c19d8e0b0d063be419585450076004c01880f9117e1a043378ef11116087c1bf802b094e22dc1a8877507b226dc2ae88c102e222ec143803304ea058c6dc809101ce00e207cc05300760e1c3fd40539cc203b4018803b00a6004a076c17f07b204dc0a6815701da426c51f40ed82ae05fc09b80ed029a198c1ec83c102261af41fe8c2b146a1a0c34384a70be63be43248c45076a184c042803f0a8a2a6412a826101f20e441554157826e03b40ab8e60829b04dc73080ed0fee055c0a6413782fe0f6473080ed078200c401d81370cf2004c28b837f10ba22dc05d81c082ff3984076803b0ff6232c5a886bd1486055e33c837f02ad03b601888c9078639840bf83d9169e1fe484d8a410cf2145c1bf896116022ccc076855918ca272a089c03103320f640ce83c10336071c1c48b09022616ac51c41c7833606741e0819907b20fec34185f3188a071c0ab83b92142044451c41c7833606740cc83d902222c220e0c10f1a1e13542ad86f310e106760cc83d9033606741c487f1213628e41bf8678833b066c1e1819907b20fec34086831de217cc59e8b4f166633e4647419b91820e240cc88c1077a231c01888b9117e0e5c076885d0ab222dc6328870833300ec1a7419389b223920abc0310cf2068c11286170b85043e09d822502b2043c25f815682ff00ec5a9417188da317c006834881d700cc075415b834e32b206fc13b0476171c348800f834a04ec11d85c702e2043c007907102b500ee01d8e60815b089c077860f097e3242028c0ad066d00ee018803b06ba00c401d80df00a20cdc1ea822503460cec1fe868302fe1b3c45b8d4310e105fe5808d431395037e00c803b00a20cdc1bf83ff0d061a0477b83d50062064c06f817e8327068c112841e81bf068c11286cf10ba22dc0e68870807700642d783f5033600ec19d8193033206744458a371f5e08844e7839307ae1a0c06f8a391fa617cc2538545076a030401f80850dc9067634d86bd117d066e00c85af0fee05363de814d0ff1066600c8b31118e427451f419380322324520909d166505fe599869912c105f672d8a5882e30694794416f83fe3e820b1c3dd063505261e28278828b0f1c644414180622aaa09fc3e7095504b61f18456823324641b8411584ea1882089cb3d1fd62cea080c1011b9a05246eb41019cba15dc74840ff847e07aa07cc8bb0fd6428c51940f3842220ca076c4d90ab503a62ae896e81cb400425240bf832205ba05cc1c702c5006600c8fd4815712b416e409b82761c1c25e84b480fb0e8482f4059800a2a3a020c18703061174800403d81ea337200cc0190075006e09f818880330fd400d803100fa00f40dc801906a200c41fa80dd0082176406681008083010401e801b00320d4411181b9011a09bc02c8b7f1ee500f6020801b006200641a883f50136037412085af0ae20c9404680ff01ea1a4469c81850216130401e409b87ea037402083d3003600641a885af0ae2023413780591e960ec4177851f1da1016613783090a520e4c143803907fe16746d886830a8a27cc67e88768083006c01883f500fa0104066803100320d4405d83f501ba01640dc84f11f7e2b0c34f405980820fd406e801b0b5e033400c805906a215c41c98e4b1d920d6c75890a71da1016601882410032006c3228041019a0fd406e82230b5e064c1a8857107aa0e4c48a83fb0d06140405d816506121494294851d050e008c0a0833102f604640858007185a3afc0e883550836151420e80ed0c1a18940ce819921420162020c3f5003600c4020807d83560372020c01b0062191400c835107ea037411185af008201f405581b901363efa055c351072615c40c983511c963b241ad8eb1050e12242bf8ec080fb00c402083f501ba006c2d7822300320d441c986450a52147481d8187041e01f405c809b8d3e043c7fc8c5280fb03d467481348083006c018864500320f541a88393122a0fec3418ef907ea0374111809b037217545bf8c5319de1514020861301e61f3a01ac21d0786030200dc3f5003616ea00ecce5003a14142838ed8803b3b742848eda8037092c11183f5003a00641a88031048202ec00d8035011a03d40ea80ff1a72072c2a585b502e226bc29f89b8806b01f4018801b06ba02ec1fa801d01d213c4111801907aa0d44120839301f209dc48a83fb0d0617cc77c80e5028a0c5c0558c2d193a09ac2b9803481570d741ea891507f61a0c2f98ef901ca02ec1fa801d09e2015c111820f02fe26e42ac81cf010a02ac017812d0df902ae1ae86830be63be407280bb07ea0074278814108e602ac38c8e44803700c403e80e901760fd400e84f1022a088c00c824106ba03e408980ff017e05c400d81e082e3083c0dd89af030904561c9803106ba02e2074c0cd00fb0fd403e80e9006200641a8809b0203069c11181b918ca04240c38ee918a503a61fa807d0062088c05d83f501d216d4747882704963c644dc401b80361a0a074c01906a2026a00dc0bf0bc2006c3db40bf910a220c43d869b10d9006e2f9801a80fb0bb42da4019866e01f4044801880b33be40e4401ba14618e200cc019006201f473083f1035616bc00d810100b203340b880bf022a3d743ac40bf8062398400c801b0356122411b40599cc2006401885af00fa088c0288d01017e0f5c120801b03be)))) (q (q (ReplayFast.packedGroup 6 0x8d20f0c01303c22e52103c095187640cc64341e1802620440aa8c7f18ea2d540428a57160613444ee41d78a9233aa08ac013172a004c5c68d1302a9004e00980d3022a1fac0aa81e1022a2c741da82070026011c51985b30b622c6c58f8cdb02ea2a8208ac207022a05540f081d7002604dc1af85db0b622f320ebc829179607840aa8cdf14da004c1ae8ad10b6616c45e98cdb17ad0456103813700260f3c0f081550b62075c622835f010a04547fd83231de9075e00985b117ae16cc5e981d71051081e00982070b662602103c795026e260c0aa86bd12862554129893283c317ec36685f11de2004c0aa82070b6616c411c861305aa08ec2a284a7048e078458f8bd50c5e29bc12589fb13e9091e0aa85b10b6625544c289810c5e250c4bd905706ba25320f0c5f11dee17cc009815519ee04440f08b16847308e45eb423b840e17cc0aa84230472344c4be81e1162908e610385f3163a07844c1420781a6004a0fcc0491a35078616c813683af1a3c5e340b386f6022c0598c8e822b2e5c58f811503ae034c4c241d7905605545e789f5022a16cc5ea8bd70d7a29bc0d6835d05ce208456941cf83f205320acc2d71c5105560ac81cf11f205543bd886311ee1a3c478415582aa16cc47041cf82aa16c4470415982aa034c470413796ce233c5aa81cf026e16c45b44137826e25941e68b550ffe3c745b18a671a5217fc55985f302ea423c523413796aa034c0e7401b85a2127c00d410f84720e0c0d98225038e02ec1f9810f026e056427a841103ae0342087c0bb046e30c40a0819d02b2043c2ee419b80a604fe01d81d480a703740cd813f010a0234029413f83c2066c07a813e83c33fec0f041cd879a07320f1c23d03ce078c0668206846f044c01d814883b3083c50840d7849608ec08481d9041e061406b8c4d0b5207720ecc7330bb1056627a85af0496164405d8733049208dc4dc81d91f6205620ecc17b03b108de0c08e5f03cd08d616582da8187030c7fc418383060c540c34159846a06140ac901083bb008c28c85b48247048c2d985b1183d048e09185af03b905f62a080af01523872025c04b02fa011c471415f82be22e210cc779102e344c40e42158d5e005477e4211832a2b220dfc47f037d08360ca85de83f3022c0cc404b8092012c0654003844207e41f3858f079612b4110827b0005080e26382631f8d07fe49889b113c234a44f641f987ce35920f5c22701f608620efc491215107362568abf0ce905fe10a8446825f2db40978ba101a626245f6811303d62fbc1af890082af41042a486c70cd605120a4c81b0292055c3cf414982fe21540a4878682ff206c2d881de82af034c0ef41498b3e214c0ef85b70292210408885ef04a10526110904102263be416c880a8083048402040e3975e41545d44003816a12b400140cb82ae032c42d80d3111d032e0ab888f019616c444e40cb819622643b8868f1125032e06280d50b66055a05ec0811dca02f2043c087016202bc6c640538076014c0e68cf10291032625683a88007088433a83a904fe1b0477b80e30192000c06541138226257c0bf80d31619044e586817f022616c45a84013802615420f5c013173d0786009880883bf004c42741dd8026306a0eac01315f9073e0098b64839b004c41f41c9802626420e3c01312b907060098b908367004c51e419d80262c8a0cdc0130fe906660098b38831b004c5a0417f80262d220b8c0131695058e0098b4c82c3004c4e341578026225a0aac01311e9053600988c48293004c3c2413f80261ed209bc013115d04be0098bea8247004c60e411580262f42089c8c702262cc45a1855d1392169c5568cc915fd044e0098b4f169204446898b3a822308c41f3855f0da617fc2f180c90ab2048a07fcdd91dc103c647680491745037e110877480c3175c69980610342037c08881ff01e2057408487371eaa18442e580fe81bf34cc28a81a10cfe0186030815503420424002812a80c3068409d811300c2009625384c3004a037a089c1a11a66042409d80051a7a03c435f8433025d044609d84d71e2103e61438eb081db1a44800818881d707742be816081cf004c59740db92d624fa060c31f063a3af40c6405b8026279a029c01310a100ee00980da806b15744074031895e12b452c402b86f2052200cc4db09d6300a009c01901f20f640738031213603ac01a805b01ce03e41ec81110076004c11083c300a628e43848a3307220e3c01586831fa6129c2f9854501820ed4042803f022500d607380f907b203ac088803b002600c411083c300a603b41bf81e1214200ac34186871472129c2f98ef90c9228dc06083b50656021401f85451532317c12a839b146500c607380eb04420f0c07c83d900a600ec3de801302221fc4018805b0e121fac1c883fb00561a0c25385f31df206cc01a832b007e02142a2811384de2a62018c0e701f20f6407581110fe200ec00980530f7a08841e180ed006239840d5835106fe07840158683094e17cc77c87ef036600d4634832b007e02142a28c5f15321fac1438017022903ae07c83d900a61fe41c9837c81cf03e41ec805301da00c428081650eea1bd4445833b1192039c461813f07fa217434186871df217ac1958545043e166c01d8013136e0e4c46088b71456340445d805701d5039e73080ed1192) (q (ReplayFast.packedGroup 6 0x63e2be8e8c828f3a2c09481b2820f121c71b401f807a08dc2438f5d08720dc421b8433086a121c00f86151ec608ec09482471cf1007e21b8487025604a400f82391b4d007e7f08db71d6e007c22a81068257398c7f08e7c807b10e411b8371086e10d42428487081e10740c7814702560a247ca860909fe09640e281471f2a1834352860909fe00f43118e991d6e14143498113191a379a01ece6f0a0a00f40894259881e0a247908c590b52059412c8e710afa39ca0e2c16500da071212cc6231d7615f475c425782ca3164769424d9cc608e40948da6848f10c42178e8b028e3b5211dc371085e06ca0bfc17f1d3e36bc0cc8e9882ff08ec0e3817f1d6108ee6db81711b75087e10f8ea28473399c0bf8e68846f121c2428ff4843f3ad40bf8dbe83d703040f582f282d33be483b816883d73cf424d89a2839f0c345d241b39d7237040bf8ea482db05b475581631d5905b60d981c71db1055e52e815714bd02ce30982d50db610a2056c13b044e30b4056402593d600946898874804b00944f5405b88160302012c07b0176273402d89e3004a05b443a89e9186227044ef862b0db20082012c875031e273403d80251342016c0cf8c75093a129c4e0854513be0c2c64682c2804b02ec4e0862b044e0094350407b939a01ec37b833680f7016c0e789eb136221d403d8079076a17c477885ad184227b203dc05b139a366c43a89eb04420fb411e807b01a2024405989e303d6270203dc9eb10ea015c10f89df009203f42fb85eb00f5087e02d8875039e27ac11089b1061616b40ab89ed13c6308411686d2843737a46c281631bd501d603a82179bca37ac0d88de8841b3a9c75d817f1b85064652e8191159105b64f481971341013e230804e82d736a40cc8e7c82d3157c065416782da05a40b581671c8505a66fe81691c0505b671f8e4702da37fa0f0c0d300a507762d98052810f021c00a80c0829b344c065400f801e05320e4c99510ca24e40e4894712b2094c4b341c9932a25d40e481dd0b66264a0eec79b0d7a21920bcc221043e032a070c2bd1d8207040708e6b08d205e474185091d8612647688fcd0ae9038675885011d823b442d484fd02ca00b422680e10c32190408283510d8903e620580f883ab012402e807b0bca179c77b85f302a3054453341cf93d21eac0ca89b0820b0a3c08240138552004a0e3c29f002506ce150801283630a7400941ab872a004a0cec3810025066e1bb801283330a64009418d852e004a0bfc295002505ce149801282e30a4400941638546004a0b0c479002505667ad828c82ab085c0bf40f181e2207200cc019077d02ae1e480aa82a738bc0ac8dd4829f02bc696414186461cf209fc38b002504e610d83ba821f102c0e040338066004a06ec0530ff21fec0888774810f037404340e789b6243a021c8b1008621a2058c7432129029639a80b1014a391203fc07f016210fa060c0c1058e004a06ec0a1015202946c940d7824e124a03fcdbb0152367201dc2750025003e01d80dd00fe04fc07381b1001e050409d80d6801f00ec06e80e7001e08bc0aa40e7827e01fc06e803b01ce043c0b840e78076050409d824b01af035c0b0407f807601fc0ea40d781ae114a03fc03b00fe003c06e85af02c608bc0a0824b02c2042406b81dd211901fe01d81b3046e1af40b8400f807605c401d800f0282053c0b1807f007608dc618819d09b60654073905700be1ab4365865d0da6129c01f82c90be60bdc0e78c4480ff00ec09c81b3029e058c007814104420e0c0e380bb01ba06c407383e300be13ac227819d098a1a840a986d30daa17cc2e883b5188a00fc0e78c5f00260eb4181807f0319054e0a08c9902c504e601d814f02c6003c0a086db032204e42f8861f02e6039a0a7c03b001e050406e85af021f0f34110803b046e30c40ce8d130332043c2f98ef9076a31142cd86e70c25043e01d8d130332179c32d810f031a00ec11b8c31033a06541e6822101ce017c26e83dd1a121b2c0a786c2821f00ec11b8c31033a1c24073801300be0832007c03b01ba059412581530286089400786cf0da6066c0b1810f03a9066e11b905701cd003e0a980dd00760e0c0e385af02c6039c1f18225049602ec36786d30b4a1354007819a82a700ec06e81b30d7a08dc0a981558b5e058a0a9c03b02c200ec0d986db0be23bc406e80e707c616942d184d50ab22e040cd4035806a094204dc09b0026054c1848489067d054e0f080d3139903d63b084c0813703d402b82410176066c0698af9139a026c3fe8a4516c2233402386db1dca1722099c01702b903d607a81ab0352273207ac19b01a61ff4120819b0616034c099828f02a62be411c807302aa03d40068d390a32062211cc2410336034c1858af90266001c00280f5001634e417985150311084e28c818682ab0c2c109413382660c2c0f04133848231cc100820f051e00e40a981e101a62be45bf813302aa08d628f82f283c3014c01d816083830b14109801282ab0b042818012826f00ec029411584ae004e009881100262e540aa8115172e07042d68b9316061af452b81e104a604da0f0c01313b904560098b95022a08d45c5411580262c0c0f085450b3a045211ac3e302aa0f340f085450026070408a83cf1022163c05a8b89074e03f416585f70bf60e7c329831920d2) (ReplayFast.packedGroup 6 0x323c4f589e3061a277a149c7ab006600e408781ab1b7502ce77c85f30c26151c05941cf9786073c5db41ff849a08e40ff428b8f1604f609e876c80eb002c123403d80ea00f20a2c313008903ae19180330356058414a828d1b8903661f0809301160f1c07581ed028a15f406c427d9a2607220c3cf6f18ae06120c1c1871a62060a13dc009002e05fa102c2050ec5055e0ab8a6284e3038c5d541458cc20512054c0af015237da123c10f02e1063e19b803b01c501f60c7801100f908ae11b8342843f091c76f4215846e13f20f5c1c5083612fc7f1417f857e05fa03bc0771b21077600f80e2838f043c74141b188c205aa086c9171822303c6188be281cf1a9c08680e7115105564668b5916c219545ab40e3849a08e40878155038e02ec19b8baf175a205447281b1070a2c1c0ee822d061a1b4c01080e314b631d42a2859c83bb20545cc80fd093a353c2f88a5b1de2038a0e3c337175e17bc4b94155847206c411c8bad0646071c4728b0702aa1c241038b5882ab08e447281e1102a2eb40e68b99093a173452d84a702aa1c1c4f041c7847225cc11c824d175e2eb408888e483632e9c5d68d1311c9039619380e4808b030402281c083330c8c146805a826b04d4060404d8096053402687c082570464095416d9bd2379c0cc8d8482c7071417a415385a23e32071c59f066e038c610822b16b23c1c5634023807240ac1458022821b136426e88b48147146c7988430813f06e4145908509dd0006000810f013e066476140018002043c75a409f821e36fa013c7a30f42009c3b640018002043c6df81c71d85000608680a302da058c0a98f5d038a3b2c16f8287000209641dd83651ca2027c00a8e3482a7028c7568461021a054c751410d814605b4000810d1d5a3a8c2948312821b0a1c12c8289021a103c1388f71042905b66b98d25086e32fa0b1c0a31eba3722051c00102c636d46258dc71b7e05b46e580151b2a06c40e282df050e09641dd8365014636820d8c441050e043413e416d8b06371a0b1c16d02c63b0c14382591ace00040d880151c62027c08681dd192a393a0d8c1631d8600cc10f8161029105b6239816c82a7087c0b5414fa06609aa07fce29036238b2027c04f019e147c39b816a809f38dc7a8810f009e03fc293814f004600e20a7c0450181045619a8e9e81ff132420a8288819f043c0b880418016014a00fc0ff02e60cdc149817f052a05c401c812904f6049c00f8007000a0a64193829b022a053c0a9851f06de03540bf8171025209ec00f80cd019e19dc02080af03d638a214dc0050536147c097819714b21124582429982fe00140b880390252049c00f818f0532054c14dc11902ba296214cc18f02fe001400381710072007c0a781538a3e3c9a0a7c14f02a50a4e149814c852f002c022cf5d052e0a1c010832304b2011214bcf7504e2002c207828903810a4e0bf8295102e045608a813f1d3d03fe0b98337052605fc0b8829501fd063611c8f2681ff00e4094823901a603fc0b58065000a01ac39b874d03560632149c2930016070214ac257068d0a4e7ba832304720a320b9c19d00763ac20b8c17102e509ee13d8e82852337a40068e2a842305fc28f800505e506ce12381b281cb106c34880e4831b015c1798d2d0cee0532080c15d020105c60c681711d4107ae10881ea82e305c4759418d82e606340d88e98851f0cbc00b81d08283347c0a041f98e06215a022c257008a1be20a8c1f90c9e195c77b85fb02a10a3612c816b00ca1812140c32304e904d600b813484fb09647b8427b9cfa05c473c41eb9766045409741739d3e3ac40b98ec0801f07ac007416982d2003a13ccfdd001d03e607c800e84eb3f1400742739e7a003a10ac215001d080e101800e82230444007426d8abe003a135c66d001d047e08f800e84cb1abc00742639fae003a12dcfc7001d09661f4800e84af0f3c007424d8b5a003a123c3eb001d08ee1f6800e847316cc00742378b62003a069c0d3001d087e185800e841b0c1c00741e18812003a0eec407001d0736202800e838b0f4400741b3848605920c7c631001d01360268778821f102c007405b80b6003a029c10f001f003c029416b8926007c24541379b523a0c0b1816b0d763a1201ec03d1d0502060198080801f04dc007412d9efe2bcc2ee4067820e019c0a641059d9e3a940d88ec6820304046968a5880cb124c00f8f26808b352c6a881631879009e00181dd0291000e0a6802703c2000c3cc402784421b7c36486b10ca61b0432c8ef1095a16341e580b5059641ac26c83e3039a3c540968c992096416c326850b05fe01140b98359004e019431f8104800708c4001414d80a6204c0a685b11065053641888010fda204c3be814d06be1e5a0a6c05301a6204a095c15d020f1f04081c7cf020605343e4410380a604ac128810300a6041c0298111019504ae3e080530b6204aa0b2c70d028f007c249412b8fa204ac2f7878e825707843e041078b621f42081c0d30f1d00f673c81b11d0900b6368827d003f10dc2438237003e04847a8817e803f121c2078289046e10cc00f84351daa10e41b88437085e182427f8e6d090a121c10f8eb5025200b4311812b1dc6095a00fc237087210dc21a8485090e00f400f8f2118b216a40b28107049a051c0c781290476083430484590205))) (q (q (ReplayFast.packedGroup 6 0x308436985f30022032c0ab83b50366013200bc017007a08e41268035018223ba01ac017007a08e4000824d021e00d40208bc2806b005c060803c802f00f400a833704720004126881f103a08bc0fb814d0ef206cc10c4015802a005c08c823900020934087803d006a207c4778a6500831a5468981ce807b005407180170152046411c8a1f0fae228c3168d13158a00f45644035802a038c00b811919321b4c2f98ef90082041c065826d207e00d2020c0e319321b4c77c8015002e08e483b863b029a00f410c401581c6005c054811904720054566403d8a4e0004043810f067e317a01ac23911ce297436d8bb4803f043c70940178002006c01b8001010e006c0878134802b08e4126881d14c618ec5e1401184723d7c0bc88ec800308e40004005806a012a000c0010ffa043c00280d5040e0cdc3f4823d013e005a002c00100f2205a000c033002a00440028000802f05cc0714001852a0cdc0ce8001021e001c00580091ee6013c080401181aa0004087801100e603340a78337033a36ea008c1cd01aa0934000810f002e361c0ce83371a020044132805b024a050200bc0d5019a053c0c78337033a0a1c6dc4015802e035400f80cd021e045c00a805b1eba05fa00fc0d5019a000408780050016002400f8171202a06240278273050e40cc1d54017839a03540008079008203440fe8209048201140038005002e31c40c8817c802f000400d810f024e005c01e809a808b00040878044808300040878041008b06ac6c340418002043c2808007000a002c004801f007a05c41b38e111bf2385c33b8e0d089601c200fc005000206ac04a40018a56033c1438001000a14ac008805a800304640878001052a0104137800e800300041258119021e149c295821705e60132000c01f01c602a4125811900f2043c0058017008a0934293852b02c60004164881706e2086c0a58a2719822a32022c10f052d0106087852b0089007e29580e30082043c00f82f30a4605c200fc10f003d01e603e807901fe043c10881dc812b043c11c851f020101f67ae80fe80f303fc7ae8079031e0cdc0cd80f880f3073419480ff1eea01e411c80d5012a03b409281331882097c07a8015021e0a3c03e40ed84722be203cc239065203fc7ba801100f2043c16784bb02c501e60e680d504be0ca407f80150022002c00b8f75024a04cc620810f01da04140dd81cb03a207f47e6853901a20b8c1b9806d031e0cdc0548078820b03fc08280ec80f305b409b819b025601e46dc4105839a035400d8af9047a06f406885d900d903fe098800b0262001c07f81050652043c6ec828902e1041609f810f022a041207fc10f01fe38aa098c0531ea2006c02d801702610406179810083670834186414f829e09e2056c243015906be00d81b4831b0af40b84147828e06320d4c24d03650696654801a8317006c2464189821e14c20c3c01b142d061600d88828303006c4f4417b81c62fd20bbc0e316e905be0718ae082bb038c485415981c6300a0a3c133028d054e00d84928267121400d412588fe006a08cc1af003503b60df801a81cb131400d81af1a55036e12b8344818318ec07140a98352006a052c10f1bd9027647281251145026e054809b014237ea04dc0a91c0100ee0718c04802700ec00940878912006a03dc48113bd01a60878ec080b3001c1a5404b866e012c049885f014225b44a983a918fe129c2a2892f049627ec11c80da809715c404e810f1c99006e11c80d500f6043c02581a500361314209401b80f6012c09d81a503c2090400d8293021e01640e080c102b23d6c034833f026501a603d813b034a090411d80bb0a2a41c425e8c3902a6150a02cc07b02760694120823b0176001402c800902b23d6c0ae820503162494838404b939a012c03d806900b23ddc7a28fc903c501a602c8f451e92079a02cc01b0526043c38a404b939a012c14a8007000a078400d829300f6043c680809500121c5402c806903de134c2c48177030214c2034c42d03dd0166005810f05e201640ff83ab2016150a025c01b139a0254087808680370a4c03d810f08fa120c620801b055e0ad402590a71e5a096429585190a3e039406a824100d23ce461c8f29041e08040f081390136003a034c01b214e0a4c29582b5012a1eac01280a480970a4c00d82b500f6043c06a81df1a023ce4109401b81aa147c295810f01da046400d80690012001c080815d015e1eac02580251ba5006e00d852b0f56009406680a48233043c002801102fd03b603d801b01da05ec63d851f0a3214ac120823b01760a4c241847d021e071475f80cd0836171c0b7853d0232267400282e502fd0466149848308fa147c28c807b003603b40bd8ebf083631ec06680bb0482171c0b7810f0a6e14ac13d822903a2003408c89a081db1464295807b04820a4c241847d021e061413d900100f627044e68d37030d006e03d8241021e096c0028069000e08d4004852b00360a4c241847d00f60904076823b0176078428c8f8d0312074c4e0425b821e0a4c241817f04b6005c7f2807b048201ec00a8519031234e44e0425b8a3223cc03d42138a56084a0ffc03900160a0c00284c104b503961d880e483df07444e0407b83fe034c12689ed052621d40ff810f0f5601ec07189b107c6330c64c805f09d61b4c53585f303de) (ReplayFast.packedGroup 6 0x95c1918063044a3dfc09685dd0d42324408583af006a01e2031c0cb02d2015c0778904803f00ec02e80c500de013c073801e805300ec07b805d07ca0314031806f116a044402980a70051018e01d80f711de237c03180911256017407280cb022a1354443815b0496076433240e5844a068c09d8d3b110d018e01d80f71256241403180e5116a032c1ae88ca81270cdc1c280931eda00ec02e8111821e383a049c33701260e140878e4a81eb043c6dd40f382c201a201dc03b02ba0d5c01d887b046e243c07988d3199222a205fc1a1038d00ee1ab803b017e00ec1ab8159028a2ddc6648a02817f08dc603403b86ae02fc03e817706be08dc01d40bf81ea0d5c05f80dd01fe29c40d980eb066e17bc11b8a86817f0d5c07a8125027a087466f85f10bf61b3481f8b77046608dc1258c07017e07d4088413d9a262a12092c17b14fa03745fb40f581ea04f40a58125029a00ec60380ff17bd04960928159028a301a092c14f009a05bc092803a829f03fc0a28bde829703d411b813d84e22e6407f8bac81eb0d5c11b813d007605642f78d1301ea0cda09ec237027a052c0a681448297301c689814a829b0d740ba8b328297301c0d98bf8828b03cc088413d846e03140b081ab00d2054c016806b026e06b47bf84631bc62b94088cae30bde344c56f811115b903d6088817a81df083470440e38be6038a018c04d17462964471803101dd0296531803f0962029206dcb29119603fc03e40b5813603fc4664001827a000204ec3cb009202d42c680f50be217dc2fd864d0ca61b3418c82db0c2609542a280da80230cdc1a882870021000e04e8002816702cc001400180020512075c003000203aa0a4c001033105060aa8002821b00040868002827f000410a413d80020a3209cc151000504b6000812c826f00040b540818102000a09ac1d5000504ce00081cd02c90096012800281af000406b407780ee000a098c1cd0271010e0008042806700cc00140bd817a000a073c00101cd04be6c380028033000400c412b80020734180412780021cda092c3db00050466000856a805300a400141178de2000a05fc0bf000504567e180028227109400141099942000a083c471000504160008fe8820737cc00141019976000a07fcc31000503f6652800281f3073466840f78d1e000a07ac0fd000503ce66d800281df067c00140ed94ce000a072c62d0005038e1a9800281bf000410540dd8d7a000a06ccfbd000503460e6836c808f011c001405d80ba000a067c0011e41017e02f80028093012400140cd80021d7a060c001181d02c600084ce8153000446d409f80022e1204dc00116bd02560008bb28113000460640878002266a041c00112ed01f6000811280f307341dd407380022982038c0011539019e00088ea80cb0004494405b800221a202bc1970005014e0ca8002809f000427e404d800204ba022c00115e900fe0008bc0804f00042db4005807e046a001c001008a0004002814d01a6013c001804d0b3e0524013883b03f207c4081835d0ff1013e3c4800380020014026859f029a052425680030792009c02780df196613643bf404f8002052402680050b3e009c001877705b217cc77c806706ba0a2a026c001000a05340a4804d009e215c256824b0f1609fc01f80f30ff607cc3dc404f846e01360008045800a05340a48815059620742c683c9008a09441ee804f0ef202d423d81d70c9a095440b8319009a0322027c001000a053440e81490d8219d43bc404d810a09d2022c001000a053440e8815059605243bc847b0192095404282810116205a020c10f1d8900f67dd846701c100d6000849f09f1006e00689a8802f00040324015881e10d45394011821e05ca002c001000a00442db80050022005406a83410fd100560008251000a00440a4823f002a20743bc81cd000206cc0b08165033a01a200ac0050022205c40e825103ae1de2008c2370002005412880110aba052406985ef0eda043c3d08d13039208b43698f150f31005600880150492034c00b8035007a044400d403d8ede06dc09e403580020c8c12580d30f421db43c681b3052a0a342e08052802f034c00b87a104fa1db200bc0d300220b6400b801b8f6e06dc0fc4017837217843b781b70515005606987910ff21dd406e8d130fe1004642b878b0022344c42280890ff50046000823304a2034c3d1878b01b2211442b87fb044606e42f085ff0c6e34fc3dc80570fce0be407b824b0212060a002c0050ffa08dc40740058ffa034c002809100290016000859f01a60014087801104f2005c13581b108d6347c2ba401781a6167c0028011021e005c1308a2b0162347a00bc0010b3e001400b814904d6200c78a86d30be61ddc40285db1019005e2ac826b0021005600081490f26020c4014011900a1ddc689880c8003005419b8239049a006c01e8011000220745e18c210da617cc4768b0f002e2e8c12e808509a22d82000c001002f039400840018022046401e8239000208bc01a87e9160a005c45c4035802a0cdc01e800118421b542e886d30022046411c801b01de0ab43bc88e30c06038a000c01104720004043824d021e207c4778ba50b9a2c44253833f0349005e00a833707be0004043822106a617342f884a71de241cc0c44011807a005419b82390002093400b8a6514c6)) (q (ReplayFast.packedGroup 6 0x1e00c800700060214047807d12c2217407580c90e12255a004c00500d604ba003c003000a043c04c807e800b002c01b80070016002400282690695002600c800303922164689893a800b001c0048295000a00340008f3f08863fec11b8494801b002414a84d2801300140008009046e030a004c001000a098c29b8009045627da002c003000a02640078001000608dc002800d1a2e134a007c10f0002000c11b8005001a002468b800b0466079429d8267002900260018098800b002c002811f05660ad476840058032002400181c9071a002c0008237001e0dbc06882b50a72153c12580cf08760074002400f8006025a004c00109a6001c0048ffa8017000412580030002002c14a800f046e0032007c00300160a5404c81ab0002008c00789f703ce051c079807c801f00e40908074801b012c00c80e912d1002e00c81ab00060724002800701e604dc06b8dd903a22584689885c800b0064001805b1a26021a001c0d30003000c00280270002003c0ed810f049e043c122800d01f20ae415a800b006e062a006c10f03b609dc38a400b831a05fc21a8058800b00040138005006606ac07a82450266002c123828503d226e2002c001000603ac103809a8003006400040038032000c000c00110c1000e0008003000a239c00080cb11da26dc36486b1095e015c2868011000223b406588cd117226dc363866b0d8219bc0068341066e00ac050907507ba2392006c0010196015c47684af136e1b24358800d0a19004626a8559137200360c988ee800b000403340038002239c1c680670006003c11e80050052009a002c8b90372089c47388ed0a920b4c0a180bb041a009c07d841106e204ac76380a31cea3a7a001c00100ce239c47188ed071a12b42a48c0b0d92194c43a800d0022057c26888d300060014055401191ce23b42a4806711c612b471980df1c61003603388e310ea023c006811b0005003e4668001804e00640088979002e2eb400081db16c1000600d8019000200445da808b071a004c4bc80bb001e014c0128acd003e01845b0401f841a02b40478e2a80370064007801100262ed41c6808b003625e412285910176007c1068e2b001a023c05c8203044e30b42ba80f903d5007e1c68011001e03c441285f713d617ac08080bf1599005e008800f066e0e1400b801b82762b345d6805f021e01b47074017803200444bc80bb001e2c3c4f78b6080270064008897900360002008c019000203fc00889710036006400780110002344c07f8b9b12e22c140138013066e0e1412282270176005c2d4801f041e0474093845f021e00f200fc019173225c42c88725158a137402040178032003c00880011a2603fc5cd8971160a009c0098337070a09dc1228591017626e400b810500f6043c07040178022000407f8b0503720502009c2450b22089c05d82570646076c0988269064609d40e182648023003c0088d130366278c68981b31612094c5ad40118032000468981ab01e600b400b801101d6004c0e44011803204dc2318017005a00cc0d5802701ea06a44dc821f1fe601bc4a5809900a2059a007c0190002004400780ff01ba00c44a081b3003706ac079802d002e004e4dc8026801f00440008a630042004c1068261003e00bc007801b2151007e0008a63004200440098057008e3d7c00f8385066e26a404280bc803f000453180210022004c02b80471ebe09841068e83017a36ec0d78085025226a43218ed0802700045318057008e00440b081ab0066020407585e9066e191c0098bac80230004008801f004302c402a804701ba0294018401f8002004402b80471ebe03745da838d0116323c2fb85eb01020834148401194ba344c531400180020254689803e8003007c0d580330002004413840018032008404180bb04ae0a5419180790002052416f8dba80030c8c000401f803e06cc01f401f807e013403e849d00e6060412980b48033031406a8049003206ac01980f4803308dc021804f009a00d400f8123003201140c38cc9013d007e01d8043009e01341658237003e0f941108d13021208c404e810c809f010c00f803b00ba02dc169804f0b1e08c4083888109ca137c2ff8063044207ec05940638076017402786330ab2220426a8d290086027c0228b81030d0126024804300fa00ec02e801f008600bc09a804d009e312419b8065052a018a032c03b003e041c2ff85f31a52010c6898cdf008a0d7403840638076007c08385ff00ba220426f84e5008603340598088809f08dc021801f024606cc68980c080870314024804301a9012601d805d018a06ac03581108087010c1068237003e00ec07b824b00c6012460880dd151a013c1ae8b3e809f00ec07b80c500de013c06c8aea809300ec02e838d00920442031c043041a007c01d80f700ba06cc02481111c120e14029833714322e1c08c8af68087007c01d80f7008603141ab823717e2036c06e8a7b021e0d7409f806f01b22b6a024c0c500d5010e00f803b009204e401a8505022603f42f381ed01c500d600f803b00ba0f9408b904b03da197c30380ec803f007c11b8356805305840d5813300d1007e00f80670076031400f804300ba019405486330ab2220426a8b810309007e062806b007603dc02e83e50052031c44388ef003e069c2ff892b012604441c681ab122e) (ReplayFast.packedGroup 1 0x21e000c002800104961ce40038103015e01da003c0d300d5000e00c8003000e07241c68008800f023400340098002092c08780030011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24857 : (runProg 6 (evenMask 217) (s24857,get4 s24857 0) p24857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h66 h72 h76 h78 h80 h103 h108 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24857 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4840 u27 27) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1486 93),(R (R Z5393 u20 20) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z5830 u103 103) u126 126),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3463,(R Z7061 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5083 u20 20) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1791,(R Z5483 u103 103),Z1791,Z1791⟩,⟨Z2664,Z6114,Z2664,Z2664⟩,⟨Z3758,Z7655,Z3758,Z3758⟩⟩,⟨⟨Z936,(R Z5161 u78 78),Z936,Z936⟩,⟨(R Z1999 u40 40),(R (R (R Z5596 u26 26) u27 27) u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2840,(R Z6462 u40 40),Z2840,Z2840⟩,(R Z4163 u78 78)⟩,⟨⟨Z1193,Z5273,Z1193,Z1193⟩,⟨(R u60 Z2250 60),(R (R Z5700 u27 27) u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z6696,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩,(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4859 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1510 29),Z5421,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z5954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R Z7181 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5103 u27 27) u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1834,(R Z5511 u26 26),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6202 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3800,(R Z7742 u40 40),Z3800,Z3800⟩⟩,⟨⟨Z1025,(R Z5183 u78 78),Z1025,Z1025⟩,⟨Z2107,(R Z5619 u26 26),Z2107,Z2107⟩,⟨Z2878,Z6548,Z2878,Z2878⟩,(R Z4247 u126 126)⟩,⟨⟨Z1228,(R (R Z5316 u20 20) u32 32),Z1228,Z1228⟩,⟨(R u109 Z2314 109),(R Z5721 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),Z6774,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4782 u72 72) u126 126)⟩⟩,⟨⟨⟨Z249,(R Z4885 u72 72),Z249,Z249⟩,⟨(R u93 Z1593 93),(R (R Z5441 u26 26) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R Z6002 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,Z7323,Z3649,Z3649⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5120 u26 26) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1867,(R (R Z5530 u27 27) u126 126),Z1867,Z1867⟩,⟨Z2772,Z6280,Z2772,Z2772⟩,⟨Z3873,(R (R Z7797 u40 40) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z5211 u32 32),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2179,(R Z5638 u26 26),Z2179,Z2179⟩,⟨(R u113 Z2939 113),Z6588,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4531 u32 32)⟩,⟨⟨Z1341,(R (R (R Z5341 u20 20) u26 26) u32 32),Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R (R Z5748 u32 32) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z6860 u40 40),Z3319,Z3319⟩,(R (R Z4802 u32 32) u72 72)⟩⟩,⟨⟨⟨Z315,(R (R Z5062 u32 32) u78 78),Z315,Z315⟩,⟨Z1749,(R Z5460 u32 32),Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6054,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3697,Z7559,Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5138 u32 32) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1954,(R Z5562 u103 103),Z1954,Z1954⟩,⟨Z2802,Z6402,Z2802,Z2802⟩,⟨(R Z4011 u72 72),Z7835,(R Z4011 u72 72),(R Z4011 u72 72)⟩⟩,⟨⟨Z1146,(R (R Z5245 u26 26) u126 126),Z1146,Z1146⟩,⟨Z2212,(R (R (R Z5661 u27 27) u32 32) u126 126),Z2212,Z2212⟩,⟨Z3038,(R Z6630 u108 108),Z3038,Z3038⟩,(R Z4667 u126 126)⟩,⟨⟨(R Z1407 u92 92),(R (R (R Z5365 u20 20) u32 32) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2395 45),(R Z5800 u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R Z6975 u108 108),Z3375,Z3375⟩,(R Z4820 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4844 u27 27) u72 72),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u93 Z1490 93),(R (R Z5401 u20 20) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5841 u126 126),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3488,(R Z7110 u40 40),Z3488,Z3488⟩⟩,⟨⟨Z466,(R Z5088 u78 78),Z466,Z466⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5488,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2673,Z6134,Z2673,Z2673⟩,⟨Z3762,(R Z7663 u40 40),Z3762,Z3762⟩⟩,⟨⟨Z967,(R (R Z5167 u78 78) u103 103),Z967,Z967⟩,⟨Z2068,(R (R Z5601 u26 26) u32 32),Z2068,Z2068⟩,⟨Z2853,Z6470,Z2853,Z2853⟩,(R (R Z4183 u78 78) u126 126)⟩,⟨⟨Z1198,Z5281,Z1198,Z1198⟩,⟨(R u12 Z2255 12),(R Z5708 u32 32),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z6740 u40 40),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩,(R (R (R Z4766 u72 72) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4866 u72 72) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5425,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R Z7249 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5107 u78 78) u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R Z1843 u40 40),(R Z5515 u26 26),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2736,Z6210,Z2736,Z2736⟩,⟨Z3820,(R Z7748 u108 108),Z3820,Z3820⟩⟩,⟨⟨Z1034,(R Z5189 u78 78),Z1034,Z1034⟩,⟨Z2136,(R Z5624 u26 26),Z2136,Z2136⟩,⟨(R u128 Z2883 128),Z6556,(R u128 Z2883 128),(R u128 Z2883 128)⟩,Z4365⟩,⟨⟨Z1234,(R Z5322 u20 20),Z1234,Z1234⟩,⟨(R u109 Z2318 109),(R (R Z5726 u32 32) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3242 128),(R Z6821 u40 40),(R u128 Z3242 128),(R u128 Z3242 128)⟩,(R (R (R Z4786 u20 20) u26 26) u72 72)⟩⟩,⟨⟨⟨Z262,(R Z4890 u72 72),Z262,Z262⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5445 u27 27),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2576 49),Z6010,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3656,(R Z7355 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5125 u26 26) u78 78) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1871,(R Z5535 u32 32),Z1871,Z1871⟩,⟨(R Z2781 u126 126),Z6354,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3877,(R (R Z7801 u40 40) u108 108),Z3877,Z3877⟩⟩,⟨⟨Z1111,Z5216,Z1111,Z1111⟩,⟨(R Z2185 u108 108),(R Z5643 u26 26),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z2958 60),(R (R Z6601 u40 40) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4559 u103 103)⟩,⟨⟨Z1353,(R (R Z5348 u20 20) u26 26),Z1353,Z1353⟩,⟨(R u45 Z2337 45),(R Z5767 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,Z6869,Z3327,Z3327⟩,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z5069 u78 78),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u66 Z1753 66),(R Z5465 u103 103),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u113 Z2614 113),Z6068,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7597 u40 40),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z904 u2 2) u20 20) u26 26),(R (R Z5142 u32 32) u78 78),(R (R (R Z904 u2 2) u20 20) u26 26),(R (R (R Z904 u2 2) u20 20) u26 26)⟩,⟨Z1965,(R Z5570 u126 126),Z1965,Z1965⟩,⟨Z2806,(R Z6418 u40 40),Z2806,Z2806⟩,(R Z4027 u72 72)⟩,⟨⟨Z1155,(R Z5252 u27 27),Z1155,Z1155⟩,⟨(R Z2236 u108 108),(R Z5671 u27 27),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,(R Z6638 u108 108),Z3044,Z3044⟩,(R Z4715 u126 126)⟩,⟨⟨(R Z1411 u92 92),(R (R Z5369 u20 20) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2409 109),Z5806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3394,(R (R Z7009 u40 40) u108 108),Z3394,Z3394⟩,(R (R (R Z4827 u26 26) u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4849 u32 32) u72 72),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u93 Z1494 93),(R Z5408 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z5852 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R Z7146 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z512,(R Z5093 u78 78),Z512,Z512⟩,⟨Z1820,Z5495,Z1820,Z1820⟩,⟨(R Z2678 u124 124),Z6150,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3767,(R Z7668 u108 108),Z3767,Z3767⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z5173 u78 78),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5607 u26 26) u32 32),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6488,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(R Z4203 u26 26)⟩,⟨⟨Z1204,Z5293,Z1204,Z1204⟩,⟨(R u12 Z2260 12),(R Z5712 u32 32),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6756 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4771 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4874 u72 72) u126 126),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1569 29),Z5430,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z5982,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z7273 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5111 u78 78),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1850,(R Z5520 u26 26),Z1850,Z1850⟩,⟨Z2750,Z6220,Z2750,Z2750⟩,⟨Z3829,(R (R Z7769 u40 40) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5197 u20 20) u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2151,(R (R Z5628 u26 26) u103 103),Z2151,Z2151⟩,⟨Z2889,(R Z6572 u40 40),Z2889,Z2889⟩,(R Z4467 u26 26)⟩,⟨⟨Z1242,(R (R Z5329 u20 20) u32 32),Z1242,Z1242⟩,⟨(R u109 Z2322 109),(R Z5732 u32 32),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3300 128),(R Z6841 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩,(R (R Z4792 u20 20) u72 72)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4896 u72 72) u126 126),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5449 u27 27),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6020,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3672,Z7383,Z3672,Z3672⟩⟩,⟨⟨Z776,(R (R Z5129 u27 27) u78 78),Z776,Z776⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z5549 u126 126),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R Z2785 u126 126),(R Z6374 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3881,(R Z7806 u40 40),Z3881,Z3881⟩⟩,⟨⟨Z1122,Z5229,Z1122,Z1122⟩,⟨Z2189,(R Z5649 u26 26),Z2189,Z2189⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6606 u40 40),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4587⟩,⟨⟨(R Z1357 u92 92),(R (R Z5354 u20 20) u27 27),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2357 109),Z5782,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,(R Z6894 u108 108),Z3335,Z3335⟩,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z5075 u20 20) u26 26) u78 78),(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R Z1759 u97 97),(R Z5473 u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2626,(R Z6076 u108 108),Z2626,Z2626⟩,⟨Z3719,(R Z7609 u40 40),Z3719,Z3719⟩⟩,⟨⟨(R u66 Z921 66),(R (R Z5149 u78 78) u103 103),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1972,Z5576,Z1972,Z1972⟩,⟨Z2820,Z6430,Z2820,Z2820⟩,(R Z4047 u72 72)⟩,⟨⟨Z1171,(R Z5259 u32 32),Z1171,Z1171⟩,⟨(R Z2240 u108 108),(R Z5679 u27 27),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3048 u124 124),Z6654,(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R (R Z4753 u72 72) u78 78)⟩,⟨⟨(R u29 Z1471 29),(R Z5375 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R Z5816 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R Z7017 u108 108),Z3451,Z3451⟩,(R (R Z4831 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R Z4853 u32 32) u72 72),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u93 Z1498 93),(R (R Z5417 u20 20) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z5862 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7154 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z5098 u78 78),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨Z1827,(R Z5501 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z6182,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,(R Z7733 u40 40),Z3774,Z3774⟩⟩,⟨⟨Z1018,(R Z5178 u78 78),Z1018,Z1018⟩,⟨Z2083,(R Z5612 u26 26),Z2083,Z2083⟩,⟨(R u128 Z2871 128),(R Z6540 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩,(R Z4223 u103 103)⟩,⟨⟨(R (R Z1223 u20 20) u32 32),(R Z5301 u126 126),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R u45 Z2298 45),(R (R Z5717 u32 32) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),Z6767,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4776 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),(R (R Z4879 u72 72) u103 103),(R (R (R Z192 u67 67) u72 72) u76 76),(R (R (R Z192 u67 67) u72 72) u76 76)⟩,⟨(R u93 Z1583 93),(R Z5436 u26 26),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z5994,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7311,Z3641,Z3641⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5116 u26 26) u32 32) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1860,(R Z5525 u27 27),Z1860,Z1860⟩,⟨Z2757,Z6255,Z2757,Z2757⟩,⟨Z3860,(R Z7773 u40 40),Z3860,Z3860⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5201 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2158,(R Z5633 u26 26),Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4515 u32 32)⟩,⟨⟨(R u93 Z1281 93),(R Z5336 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2326 109),(R Z5739 u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z6849 u108 108),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,(R (R Z4798 u20 20) u72 72)⟩⟩,⟨⟨⟨Z307,(R (R Z5057 u20 20) u78 78),Z307,Z307⟩,⟨(R Z1734 u2 2),(R Z5455 u32 32),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2590 49),Z6034,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3680,Z7537,Z3680,Z3680⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5133 u27 27) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1945 u40 40),(R Z5557 u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2795,Z6384,Z2795,Z2795⟩,⟨(R Z3983 u72 72),(R Z7818 u108 108),(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩,⟨⟨Z1142,(R Z5240 u26 26),Z1142,Z1142⟩,⟨Z2203,(R (R (R Z5655 u27 27) u32 32) u103 103),Z2203,Z2203⟩,⟨Z2999,(R Z6614 u40 40),Z2999,Z2999⟩,(R Z4627 u103 103)⟩,⟨⟨Z1401,(R (R (R Z5361 u20 20) u27 27) u126 126),Z1401,Z1401⟩,⟨(R u45 Z2385 45),(R Z5790 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩,(R Z4816 u72 72)⟩⟩,⟨⟨⟨Z365,(R (R Z5079 u20 20) u78 78),Z365,Z365⟩,⟨Z1782,(R Z5479 u126 126),Z1782,Z1782⟩,⟨(R u60 Z2645 60),Z6086,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3735,(R Z7644 u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u66 Z925 66),(R Z5156 u78 78),(R u66 Z925 66),(R u66 Z925 66)⟩,⟨Z1976,(R (R (R Z5587 u26 26) u27 27) u32 32),Z1976,Z1976⟩,⟨(R Z2834 u103 103),Z6444,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4143 u27 27) u78 78)⟩,⟨⟨Z1181,(R (R Z5266 u32 32) u126 126),Z1181,Z1181⟩,⟨(R u60 Z2245 60),(R Z5694 u27 27),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),Z6668,(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R (R (R Z4757 u32 32) u72 72) u78 78)⟩,⟨⟨(R u29 Z1476 29),(R Z5385 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5822 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3456,(R Z7045 u40 40),Z3456,Z3456⟩,(R (R (R Z4836 u26 26) u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z4841 u27 27) u72 72) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u93 Z1487 93),(R (R (R Z5395 u20 20) u103 103) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u128 Z2469 128),(R (R Z5833 u103 103) u126 126),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3464,Z7064,Z3464,Z3464⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5084 u20 20) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1799,(R Z5484 u103 103),Z1799,Z1799⟩,⟨Z2666,Z6118,Z2666,Z2666⟩,⟨Z3759,(R (R Z7660 u40 40) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5163 u78 78) u126 126),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R Z2001 u40 40),(R (R Z5598 u26 26) u32 32),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2841,(R Z6464 u40 40),Z2841,Z2841⟩,(R Z4167 u78 78)⟩,⟨⟨Z1195,(R Z5275 u126 126),Z1195,Z1195⟩,⟨(R u12 Z2251 12),(R Z5701 u27 27),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3066 60),Z6704,(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R (R Z4762 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4860 u72 72) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1527 93),Z5422,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z5956,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7207 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5104 u32 32) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1838,(R Z5512 u26 26),Z1838,Z1838⟩,⟨(R u113 Z2726 113),(R Z6204 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3810,(R Z7743 u40 40),Z3810,Z3810⟩⟩,⟨⟨Z1027,(R (R Z5185 u78 78) u126 126),Z1027,Z1027⟩,⟨(R u109 Z2110 109),(R Z5620 u26 26),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,Z6550,Z2879,Z2879⟩,Z4251⟩,⟨⟨Z1229,(R Z5317 u20 20),Z1229,Z1229⟩,⟨(R u109 Z2315 109),(R (R Z5723 u32 32) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z6798 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4783 u72 72)⟩⟩,⟨⟨⟨Z255,(R (R Z4887 u72 72) u126 126),Z255,Z255⟩,⟨(R u93 Z1594 93),(R Z5442 u26 26),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z6004 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3652,Z7328,Z3652,Z3652⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5121 u26 26) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1868 u108 108),(R Z5531 u27 27),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2773,Z6288,Z2773,Z2773⟩,⟨Z3874,(R (R Z7798 u40 40) u108 108),Z3874,Z3874⟩⟩,⟨⟨Z1095,Z5212,Z1095,Z1095⟩,⟨Z2182,(R Z5639 u26 26),Z2182,Z2182⟩,⟨Z2942,Z6590,Z2942,Z2942⟩,(R Z4539 u32 32)⟩,⟨⟨Z1343,(R (R Z5342 u20 20) u26 26),Z1343,Z1343⟩,⟨(R u45 Z2333 45),(R (R Z5752 u32 32) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,(R Z6861 u40 40),Z3320,Z3320⟩,(R Z4803 u72 72)⟩⟩,⟨⟨⟨Z320,(R Z5063 u78 78),Z320,Z320⟩,⟨Z1750,(R (R Z5462 u32 32) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z6056,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3703,(R Z7570 u40 40),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5139 u32 32) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,(R (R Z5564 u103 103) u126 126),Z1956,Z1956⟩,⟨Z2803,Z6412,Z2803,Z2803⟩,⟨(R (R Z4017 u72 72) u103 103),Z7844,(R (R Z4017 u72 72) u103 103),(R (R Z4017 u72 72) u103 103)⟩⟩,⟨⟨Z1147,(R (R Z5247 u27 27) u32 32),Z1147,Z1147⟩,⟨Z2214,(R (R Z5664 u27 27) u103 103),Z2214,Z2214⟩,⟨Z3041,(R Z6632 u108 108),Z3041,Z3041⟩,(R Z4687 u126 126)⟩,⟨⟨(R Z1408 u92 92),(R (R Z5366 u20 20) u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2396 45),Z5801,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3385,Z6977,Z3385,Z3385⟩,(R Z4822 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4845 u27 27) u72 72),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u93 Z1491 93),(R Z5403 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5845 u126 126),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3489,(R Z7111 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5089 u26 26) u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5490,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R Z2675 u124 124),(R Z6138 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3763,(R Z7664 u40 40),Z3763,Z3763⟩⟩,⟨⟨Z969,(R (R Z5168 u78 78) u103 103),Z969,Z969⟩,⟨Z2070,(R (R Z5602 u26 26) u32 32),Z2070,Z2070⟩,⟨(R (R Z2861 u40 40) u64 64),Z6474,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,(R Z4187 u78 78)⟩,⟨⟨Z1199,(R Z5283 u126 126),Z1199,Z1199⟩,⟨(R u12 Z2257 12),(R (R Z5709 u32 32) u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6741 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4867 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z5976,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R (R Z7265 u40 40) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5108 u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1844 u40 40),(R Z5516 u26 26),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2743,Z6212,Z2743,Z2743⟩,⟨Z3823,(R Z7749 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5192 u78 78) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2144,(R (R Z5625 u26 26) u103 103),Z2144,Z2144⟩,⟨(R u128 Z2884 128),Z6562,(R u128 Z2884 128),(R u128 Z2884 128)⟩,(R Z4369 u26 26)⟩,⟨⟨Z1236,(R Z5323 u20 20),Z1236,Z1236⟩,⟨(R u109 Z2319 109),(R (R Z5728 u32 32) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z6822 u108 108),Z3263,Z3263⟩,(R (R (R Z4788 u20 20) u32 32) u72 72)⟩⟩,⟨⟨⟨Z263,(R (R Z4892 u72 72) u126 126),Z263,Z263⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5446 u27 27) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2577 49),Z6012,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3661,(R (R Z7370 u40 40) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5126 u26 26) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1873 45),(R Z5536 u32 32),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u126 126),Z6356,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3878,(R Z7803 u40 40),Z3878,Z3878⟩⟩,⟨⟨Z1114,(R Z5224 u32 32),Z1114,Z1114⟩,⟨(R Z2186 u108 108),(R (R Z5645 u26 26) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,(R (R Z6602 u40 40) u108 108),Z2982,Z2982⟩,Z4567⟩,⟨⟨(R Z1354 u92 92),(R (R (R Z5350 u20 20) u26 26) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2338 45),(R Z5772 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z6875,Z3328,Z3328⟩,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R Z5071 u78 78) u126 126),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u66 Z1754 66),Z5466,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2615 113),(R Z6070 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3710,(R (R Z7605 u40 40) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R (R Z5144 u32 32) u78 78),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨Z1966,Z5571,Z1966,Z1966⟩,⟨Z2807,(R Z6422 u108 108),Z2807,Z2807⟩,(R Z4031 u72 72)⟩,⟨⟨Z1158,(R Z5254 u27 27),Z1158,Z1158⟩,⟨(R Z2237 u108 108),(R Z5674 u27 27),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R Z6640 u108 108),Z3045,Z3045⟩,(R Z4731 u126 126)⟩,⟨⟨Z1412,(R (R (R Z5371 u20 20) u32 32) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2411 109),Z5807,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3395,(R Z7010 u40 40),Z3395,Z3395⟩,(R (R Z4828 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4850 u32 32) u72 72),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u93 Z1495 93),(R (R Z5410 u20 20) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z5855 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7148 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5094 u78 78) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1821,(R Z5497 u126 126),Z1821,Z1821⟩,⟨(R Z2679 u124 124),Z6154,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3769,(R Z7669 u108 108),Z3769,Z3769⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5174 u78 78),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5609 u26 26) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2867,Z6534,Z2867,Z2867⟩,(R Z4211 u32 32)⟩,⟨⟨Z1205,Z5294,Z1205,Z1205⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5713 u32 32),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6757 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4772 u27 27) u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4875 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1580 93),(R Z5433 u26 26),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z5984,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,(R Z7275 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5113 u78 78) u126 126),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1851,(R Z5522 u27 27),Z1851,Z1851⟩,⟨Z2752,Z6244,Z2752,Z2752⟩,⟨Z3830,(R Z7770 u40 40),Z3830,Z3830⟩⟩,⟨⟨(R Z1040 u92 92),(R Z5198 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2152,(R (R (R Z5630 u26 26) u103 103) u126 126),Z2152,Z2152⟩,⟨(R u49 Z2895 49),(R Z6574 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4471 u27 27) u32 32)⟩,⟨⟨(R Z1250 u72 72),(R Z5330 u20 20),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u109 Z2323 109),(R Z5734 u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3310 128),Z6842,(R u128 Z3310 128),(R u128 Z3310 128)⟩,(R (R Z4793 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z4899 u72 72) u126 126),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5450 u27 27),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6022,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3675,Z7503,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z5130 u27 27) u78 78) u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨(R Z2786 u126 126),(R Z6376 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3882,(R Z7808 u40 40),Z3882,Z3882⟩⟩,⟨⟨Z1127,(R (R Z5235 u26 26) u27 27),Z1127,Z1127⟩,⟨Z2197,(R (R Z5652 u26 26) u126 126),Z2197,Z2197⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6608 u40 40),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩,(R Z4591 u103 103)⟩,⟨⟨Z1358,(R (R Z5356 u20 20) u27 27),Z1358,Z1358⟩,⟨(R u109 Z2360 109),(R Z5784 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩,(R (R Z4813 u26 26) u72 72)⟩⟩,⟨⟨⟨Z354,(R (R (R Z5076 u20 20) u27 27) u78 78),Z354,Z354⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨Z2628,Z6078,Z2628,Z2628⟩,⟨Z3721,(R Z7610 u40 40),Z3721,Z3721⟩⟩,⟨⟨Z922,(R Z5150 u78 78),Z922,Z922⟩,⟨Z1973,(R Z5579 u126 126),Z1973,Z1973⟩,⟨Z2822,Z6432,Z2822,Z2822⟩,(R Z4123 u78 78)⟩,⟨⟨Z1172,(R (R Z5260 u32 32) u103 103),Z1172,Z1172⟩,⟨Z2241,(R (R Z5680 u27 27) u103 103),Z2241,Z2241⟩,⟨(R Z3049 u124 124),Z6656,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4754 u72 72) u78 78)⟩,⟨⟨(R u29 Z1472 29),(R (R Z5380 u20 20) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2424 109),(R Z5817 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,Z7025,Z3452,Z3452⟩,(R (R Z4832 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4855 u32 32) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1499 93),(R Z5418 u26 26),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z5864 u126 126),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z5100 u78 78) u126 126),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨Z1828,Z5502,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6186,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,(R Z7734 u108 108),Z3793,Z3793⟩⟩,⟨⟨Z1019,(R Z5179 u78 78),Z1019,Z1019⟩,⟨(R u45 Z2084 45),(R Z5613 u26 26),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,(R Z6542 u108 108),Z2872,Z2872⟩,Z4227⟩,⟨⟨(R Z1224 u20 20),(R Z5308 u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2299 45),(R Z5718 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),Z6770,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4881 u72 72) u103 103) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1590 93),(R Z5437 u26 26),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z5996,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7313 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5117 u26 26) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,(R Z5526 u27 27),Z1863,Z1863⟩,⟨Z2763,(R Z6266 u108 108),Z2763,Z2763⟩,⟨Z3861,(R Z7774 u40 40),Z3861,Z3861⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5206 u20 20) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2159,(R Z5634 u26 26),Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6582,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4519 u32 32)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5338 u20 20) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2328 109),(R (R Z5741 u32 32) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z6856 u40 40) u108 108),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,(R Z4799 u72 72)⟩⟩,⟨⟨⟨Z308,(R Z5058 u78 78),Z308,Z308⟩,⟨(R Z1735 u2 2),(R (R Z5456 u32 32) u103 103),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2591 49),Z6046,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3682,(R (R Z7539 u40 40) u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5134 u27 27) u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1946 u40 40),Z5558,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2796,Z6386,Z2796,Z2796⟩,⟨(R Z3991 u72 72),(R Z7819 u108 108),(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩,⟨⟨Z1143,(R Z5241 u26 26),Z1143,Z1143⟩,⟨Z2209,(R (R Z5656 u27 27) u32 32),Z2209,Z2209⟩,⟨(R u60 Z3000 60),(R Z6616 u40 40),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R (R Z4643 u103 103) u126 126)⟩,⟨⟨Z1402,(R (R Z5362 u20 20) u27 27),Z1402,Z1402⟩,⟨(R u45 Z2386 45),(R Z5792 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,Z6966,Z3357,Z3357⟩,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z5080 u20 20) u78 78) u103 103),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1783,Z5480,Z1783,Z1783⟩,⟨(R Z2651 u20 20),Z6090,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3737,(R Z7645 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u66 Z926 66),(R (R Z5157 u78 78) u103 103),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1990,(R (R Z5589 u26 26) u27 27),Z1990,Z1990⟩,⟨(R Z2836 u103 103),Z6454,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4147 u32 32) u78 78)⟩,⟨⟨Z1186,(R Z5269 u103 103),Z1186,Z1186⟩,⟨(R u12 Z2246 12),(R (R Z5696 u27 27) u126 126),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3055 60),Z6674,(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R (R Z4758 u72 72) u78 78)⟩,⟨⟨(R u29 Z1483 29),(R (R Z5388 u20 20) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5824 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3458,(R Z7046 u108 108),Z3458,Z3458⟩,(R (R Z4837 u26 26) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4842 u27 27) u72 72),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u93 Z1488 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5834 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3465,(R Z7099 u40 40),Z3465,Z3465⟩⟩,⟨⟨Z459,(R (R (R Z5086 u20 20) u78 78) u126 126),Z459,Z459⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5486 u103 103) u126 126),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2667,Z6122,Z2667,Z2667⟩,⟨Z3760,(R Z7661 u40 40),Z3760,Z3760⟩⟩,⟨⟨(R Z959 u20 20),(R Z5164 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z5599 u26 26) u32 32),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2844,(R Z6466 u108 108),Z2844,Z2844⟩,(R Z4171 u78 78)⟩,⟨⟨Z1196,Z5276,Z1196,Z1196⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z5703 u27 27) u126 126),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z6723 u40 40),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩,(R (R Z4763 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4861 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1528 93),(R Z5423 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),Z5958,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R Z7230 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5105 u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R Z1839 u40 40),(R (R Z5513 u26 26) u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2731,(R Z6206 u108 108),Z2731,Z2731⟩,⟨Z3813,(R Z7745 u40 40),Z3813,Z3813⟩⟩,⟨⟨Z1028,(R Z5186 u78 78),Z1028,Z1028⟩,⟨(R u109 Z2115 109),(R Z5621 u26 26),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 Z2880 128),Z6552,(R u128 Z2880 128),(R u128 Z2880 128)⟩,(R Z4277 u20 20)⟩,⟨⟨Z1231,(R Z5318 u20 20),Z1231,Z1231⟩,⟨(R u109 Z2316 109),(R Z5724 u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z6809,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4784 u20 20) u72 72)⟩⟩,⟨⟨⟨Z256,(R Z4888 u72 72),Z256,Z256⟩,⟨(R u93 Z1595 93),(R (R Z5443 u27 27) u32 32),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),Z6006,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3653,(R Z7336 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z724,(R (R Z5122 u26 26) u78 78),Z724,Z724⟩,⟨(R Z1869 u108 108),(R Z5533 u32 32),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2776,Z6350,Z2776,Z2776⟩,⟨Z3875,(R (R Z7799 u40 40) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z1107,Z5213,Z1107,Z1107⟩,⟨(R Z2183 u108 108),(R (R Z5641 u26 26) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,Z6592,Z2946,Z2946⟩,(R (R Z4547 u32 32) u126 126)⟩,⟨⟨Z1350,(R (R Z5343 u20 20) u26 26),Z1350,Z1350⟩,⟨(R u45 Z2335 45),Z5754,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3321,(R Z6863 u108 108),Z3321,Z3321⟩,(R Z4804 u72 72)⟩⟩,⟨⟨⟨Z321,(R Z5066 u78 78),Z321,Z321⟩,⟨(R u66 Z1751 66),(R Z5463 u32 32),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3706,(R Z7571 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5140 u32 32) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1957,(R Z5565 u103 103),Z1957,Z1957⟩,⟨Z2804,Z6414,Z2804,Z2804⟩,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨Z1148,(R Z5248 u27 27),Z1148,Z1148⟩,⟨Z2230,(R Z5667 u27 27),Z2230,Z2230⟩,⟨Z3042,(R Z6634 u108 108),Z3042,Z3042⟩,Z4691⟩,⟨⟨(R Z1409 u92 92),(R (R Z5367 u20 20) u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2397 45),Z5803,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3392,(R Z6993 u40 40),Z3392,Z3392⟩,(R (R Z4824 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z4847 u27 27) u72 72) u126 126),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u93 Z1492 93),(R (R Z5406 u20 20) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z5848 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,(R Z7129 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R u66 Z505 66),(R (R Z5090 u27 27) u78 78),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5493,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R Z2676 u124 124),(R Z6142 u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3764,(R Z7665 u40 40),Z3764,Z3764⟩⟩,⟨⟨Z971,(R (R (R Z5170 u78 78) u103 103) u126 126),Z971,Z971⟩,⟨Z2073,(R (R Z5604 u26 26) u32 32),Z2073,Z2073⟩,⟨(R (R Z2864 u40 40) u64 64),Z6476,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4195⟩,⟨⟨Z1200,(R Z5286 u103 103),Z1200,Z1200⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5710 u32 32),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6748,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R Z4768 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4868 u72 72) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,(R Z7266 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z580 12),(R Z5109 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1845,(R Z5517 u26 26),Z1845,Z1845⟩,⟨Z2748,Z6214,Z2748,Z2748⟩,⟨Z3826,Z7754,Z3826,Z3826⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5194 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2145,(R (R Z5626 u26 26) u103 103),Z2145,Z2145⟩,⟨Z2885,Z6564,Z2885,Z2885⟩,(R Z4441 u26 26)⟩,⟨⟨Z1238,(R (R Z5325 u20 20) u126 126),Z1238,Z1238⟩,⟨(R u109 Z2320 109),(R (R (R Z5730 u32 32) u103 103) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3298 128),Z6839,(R u128 Z3298 128),(R u128 Z3298 128)⟩,(R (R Z4790 u20 20) u72 72)⟩⟩,⟨⟨⟨Z267,(R Z4893 u72 72),Z267,Z267⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5447 u27 27),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6014,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3665,(R Z7375 u40 40),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5127 u27 27) u32 32) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1894,(R (R Z5540 u32 32) u126 126),Z1894,Z1894⟩,⟨Z2783,Z6362,Z2783,Z2783⟩,⟨Z3879,(R Z7804 u40 40),Z3879,Z3879⟩⟩,⟨⟨Z1116,Z5225,Z1116,Z1116⟩,⟨Z2187,(R Z5646 u26 26),Z2187,Z2187⟩,⟨Z2992,(R (R Z6603 u40 40) u108 108),Z2992,Z2992⟩,Z4575⟩,⟨⟨(R Z1355 u92 92),(R (R (R Z5352 u20 20) u27 27) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2339 45),Z5773,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,Z6876,Z3331,Z3331⟩,(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R Z5073 u20 20) u78 78),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z1755,(R Z5471 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z6072 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3715,(R Z7607 u40 40),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z907 u2 2) u20 20) u26 26),(R (R (R Z5146 u32 32) u78 78) u126 126),(R (R (R Z907 u2 2) u20 20) u26 26),(R (R (R Z907 u2 2) u20 20) u26 26)⟩,⟨Z1967,Z5573,Z1967,Z1967⟩,⟨Z2810,(R Z6424 u108 108),Z2810,Z2810⟩,(R Z4035 u72 72)⟩,⟨⟨Z1167,(R (R Z5256 u27 27) u126 126),Z1167,Z1167⟩,⟨(R Z2238 u108 108),(R Z5676 u27 27),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3046 u124 124),(R Z6644 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R (R Z4751 u72 72) u78 78)⟩,⟨⟨(R u29 Z1468 29),(R (R Z5372 u20 20) u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R Z5812 u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3399,(R Z7011 u40 40),Z3399,Z3399⟩,(R (R Z4829 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R Z4851 u32 32) u72 72) u103 103),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u93 Z1496 93),(R Z5411 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z5858 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7149 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z557,(R Z5096 u78 78),Z557,Z557⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨(R Z2680 u124 124),Z6156,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3771,(R Z7671 u108 108),Z3771,Z3771⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z5176 u78 78) u126 126),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5610 u26 26),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u128 Z2868 128),Z6536,(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z4215⟩,⟨⟨Z1211,(R Z5296 u126 126),Z1211,Z1211⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z5715 u32 32) u126 126),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6759,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R (R Z4876 u72 72) u103 103),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u93 Z1581 93),(R Z5434 u26 26),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z5990,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7278,Z3635,Z3635⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5114 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1854,(R Z5523 u27 27),Z1854,Z1854⟩,⟨Z2754,Z6248,Z2754,Z2754⟩,⟨Z3832,(R Z7771 u40 40),Z3832,Z3832⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5199 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2156,(R (R Z5631 u26 26) u103 103),Z2156,Z2156⟩,⟨(R u49 Z2908 49),(R Z6576 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R Z4507 u27 27) u126 126)⟩,⟨⟨(R Z1253 u72 72),(R (R Z5332 u20 20) u103 103),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 Z2324 109),(R (R Z5736 u32 32) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),Z6843,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,(R (R Z4794 u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4900 u72 72),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1712,(R (R Z5452 u27 27) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6024,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3677,(R Z7505 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z5131 u27 27) u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1931,(R Z5551 u103 103),Z1931,Z1931⟩,⟨Z2787,Z6378,Z2787,Z2787⟩,⟨Z3884,(R Z7809 u40 40),Z3884,Z3884⟩⟩,⟨⟨Z1138,(R Z5237 u26 26),Z1138,Z1138⟩,⟨Z2198,(R (R Z5653 u27 27) u32 32),Z2198,Z2198⟩,⟨(R Z2997 u126 126),(R Z6610 u40 40),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R Z4615 u126 126)⟩,⟨⟨(R Z1359 u92 92),(R (R Z5357 u20 20) u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),Z5785,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,(R Z6909 u40 40),Z3341,Z3341⟩,(R (R Z4814 u27 27) u72 72)⟩⟩,⟨⟨⟨Z356,(R (R (R Z5077 u20 20) u32 32) u78 78),Z356,Z356⟩,⟨Z1770,Z5475,Z1770,Z1770⟩,⟨(R u60 Z2633 60),Z6082,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3722,(R Z7614 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u66 Z923 66),(R Z5152 u78 78),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1974,(R Z5582 u126 126),Z1974,Z1974⟩,⟨Z2828,Z6434,Z2828,Z2828⟩,(R (R Z4137 u26 26) u78 78)⟩,⟨⟨Z1173,(R Z5261 u32 32),Z1173,Z1173⟩,⟨Z2243,(R (R Z5683 u27 27) u103 103),Z2243,Z2243⟩,⟨(R Z3050 u124 124),Z6658,(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R (R (R Z4755 u26 26) u72 72) u78 78)⟩,⟨⟨(R u29 Z1474 29),(R Z5381 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z5819 u103 103),Z2435,Z2435⟩,⟨Z3454,Z7029,Z3454,Z3454⟩,(R (R Z4833 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R (R Z4857 u32 32) u72 72) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1508 29),(R Z5419 u27 27),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R Z5868 u126 126),Z2522,Z2522⟩,⟨Z3531,Z7176,Z3531,Z3531⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R Z5101 u78 78),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1832,(R Z5504 u126 126),Z1832,Z1832⟩,⟨(R u113 Z2714 113),Z6194,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3794,Z7735,Z3794,Z3794⟩⟩,⟨⟨Z1021,(R (R Z5181 u78 78) u126 126),Z1021,Z1021⟩,⟨(R u45 Z2095 45),(R (R Z5615 u26 26) u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u128 Z2874 128),(R Z6544 u108 108),(R u128 Z2874 128),(R u128 Z2874 128)⟩,Z4231⟩,⟨⟨(R (R Z1226 u20 20) u32 32),(R (R Z5314 u20 20) u26 26),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨(R u45 Z2303 45),(R Z5719 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,(R Z6771 u40 40),Z3183,Z3183⟩,(R Z4778 u72 72)⟩⟩,⟨⟨⟨Z218,(R (R Z4882 u72 72) u103 103),Z218,Z218⟩,⟨(R u93 Z1591 93),(R Z5438 u26 26),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z5998 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7318,Z3644,Z3644⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5118 u26 26) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1865 u108 108),(R Z5527 u27 27),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2764,(R Z6268 u108 108),Z2764,Z2764⟩,⟨Z3866,(R Z7776 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5207 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2161,(R (R Z5636 u26 26) u126 126),Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z6584,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨(R u93 Z1293 93),(R Z5339 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2330 45),(R Z5742 u32 32),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z6857 u40 40),Z3317,Z3317⟩,(R (R Z4800 u26 26) u72 72)⟩⟩,⟨⟨⟨Z309,(R (R Z5060 u26 26) u78 78),Z309,Z309⟩,⟨(R Z1736 u2 2),(R Z5457 u32 32),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,(R Z7547 u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R (R Z5136 u27 27) u78 78) u126 126),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1948 u40 40),(R Z5559 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2797,Z6390,Z2797,Z2797⟩,⟨(R (R Z4007 u32 32) u72 72),(R Z7823 u108 108),(R (R Z4007 u32 32) u72 72),(R (R Z4007 u32 32) u72 72)⟩⟩,⟨⟨Z1144,(R Z5242 u26 26),Z1144,Z1144⟩,⟨Z2210,(R (R Z5657 u27 27) u32 32),Z2210,Z2210⟩,⟨(R u60 Z3005 60),(R Z6620 u40 40),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4647 u103 103)⟩,⟨⟨Z1404,(R (R Z5363 u20 20) u32 32),Z1404,Z1404⟩,⟨(R u45 Z2393 45),(R (R Z5794 u103 103) u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3359,Z6973,Z3359,Z3359⟩,(R (R Z4818 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5081 u20 20) u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1788,(R Z5481 u103 103),Z1788,Z1788⟩,⟨Z2660,Z6096,Z2660,Z2660⟩,⟨Z3741,(R Z7652 u40 40),Z3741,Z3741⟩⟩,⟨⟨Z927,(R Z5158 u78 78),Z927,Z927⟩,⟨Z1996,(R (R Z5593 u26 26) u27 27),Z1996,Z1996⟩,⟨(R Z2837 u103 103),Z6458,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4151 u78 78)⟩,⟨⟨Z1187,Z5270,Z1187,Z1187⟩,⟨(R u60 Z2248 60),(R Z5697 u27 27),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6676,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,(R (R Z4759 u72 72) u78 78)⟩,⟨⟨(R u93 Z1484 93),(R Z5389 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5826 u103 103) u126 126),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩,(R (R (R Z4838 u27 27) u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4843 u27 27) u72 72),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u93 Z1489 93),(R Z5399 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2476 80),(R (R Z5837 u103 103) u126 126),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3467,(R Z7100 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5087 u20 20) u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z5487 u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2670,Z6130,Z2670,Z2670⟩,⟨Z3761,(R Z7662 u40 40),Z3761,Z3761⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5166 u78 78) u103 103),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2067,(R (R (R Z5600 u26 26) u32 32) u103 103),Z2067,Z2067⟩,⟨Z2847,(R Z6468 u108 108),Z2847,Z2847⟩,(R Z4175 u78 78)⟩,⟨⟨Z1197,Z5279,Z1197,Z1197⟩,⟨(R u60 Z2254 60),(R (R Z5707 u27 27) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z6724 u108 108),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩,(R (R Z4764 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4863 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z5962,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,(R Z7231 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z574 12),(R Z5106 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1840 u40 40),(R Z5514 u26 26),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2734,(R Z6208 u108 108),Z2734,Z2734⟩,⟨Z3816,(R Z7746 u40 40),Z3816,Z3816⟩⟩,⟨⟨Z1031,(R (R Z5188 u78 78) u126 126),Z1031,Z1031⟩,⟨(R u109 Z2121 109),(R (R Z5623 u26 26) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2881 128),Z6554,(R u128 Z2881 128),(R u128 Z2881 128)⟩,Z4333⟩,⟨⟨Z1232,(R Z5320 u20 20),Z1232,Z1232⟩,⟨(R u109 Z2317 109),(R (R Z5725 u32 32) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z6810 u40 40),Z3237,Z3237⟩,(R (R Z4785 u20 20) u72 72)⟩⟩,⟨⟨⟨Z261,(R Z4889 u72 72),Z261,Z261⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5444 u27 27),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2575,Z6008,Z2575,Z2575⟩,⟨Z3654,Z7339,Z3654,Z3654⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5123 u26 26) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1870 u108 108),(R (R Z5534 u32 32) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2779,Z6352,Z2779,Z2779⟩,⟨Z3876,(R (R Z7800 u40 40) u108 108),Z3876,Z3876⟩⟩,⟨⟨Z1108,Z5215,Z1108,Z1108⟩,⟨(R Z2184 u108 108),(R Z5642 u26 26),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2947 60),Z6596,(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4551 u32 32)⟩,⟨⟨Z1352,(R (R Z5347 u20 20) u26 26),Z1352,Z1352⟩,⟨(R u45 Z2336 45),(R (R Z5766 u103 103) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z6864 u108 108),Z3325,Z3325⟩,(R (R Z4805 u72 72) u103 103)⟩⟩,⟨⟨⟨Z323,(R Z5067 u78 78),Z323,Z323⟩,⟨Z1752,Z5464,Z1752,Z1752⟩,⟨(R u113 Z2613 113),Z6066,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,(R Z7589 u40 40),Z3707,Z3707⟩⟩,⟨⟨Z883,(R (R Z5141 u32 32) u78 78),Z883,Z883⟩,⟨Z1962,Z5566,Z1962,Z1962⟩,⟨Z2805,Z6416,Z2805,Z2805⟩,(R Z4023 u72 72)⟩,⟨⟨Z1154,(R Z5251 u27 27),Z1154,Z1154⟩,⟨Z2235,(R (R Z5670 u27 27) u126 126),Z2235,Z2235⟩,⟨Z3043,(R Z6636 u108 108),Z3043,Z3043⟩,(R Z4713 u126 126)⟩,⟨⟨(R Z1410 u92 92),(R (R Z5368 u20 20) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2398 45),(R Z5805 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3393,(R Z7001 u40 40),Z3393,Z3393⟩,(R Z4825 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z4848 u27 27) u72 72),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u93 Z1493 93),(R Z5407 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z5849,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R (R Z7145 u40 40) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z508 u73 73) u76 76) u78 78),(R (R Z5091 u32 32) u78 78),(R (R (R Z508 u73 73) u76 76) u78 78),(R (R (R Z508 u73 73) u76 76) u78 78)⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨Z2677,Z6146,Z2677,Z2677⟩,⟨Z3765,(R Z7667 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z980,(R (R Z5171 u78 78) u103 103),Z980,Z980⟩,⟨(R Z2077 u103 103),(R (R (R Z5606 u26 26) u32 32) u126 126),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6478,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4199⟩,⟨⟨Z1201,Z5292,Z1201,Z1201⟩,⟨(R u60 Z2259 60),(R Z5711 u32 32),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6752,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4769 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4872 u72 72),Z141,Z141⟩,⟨(R u29 Z1568 29),(R Z5429 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,(R Z7267 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5110 u78 78),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1847,(R (R Z5519 u26 26) u126 126),Z1847,Z1847⟩,⟨Z2749,Z6218,Z2749,Z2749⟩,⟨Z3827,Z7761,Z3827,Z3827⟩⟩,⟨⟨Z1038,(R (R Z5196 u20 20) u27 27),Z1038,Z1038⟩,⟨Z2150,(R (R Z5627 u26 26) u103 103),Z2150,Z2150⟩,⟨(R u128 Z2886 128),(R Z6570 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩,(R Z4451 u26 26)⟩,⟨⟨Z1240,(R (R Z5327 u20 20) u26 26),Z1240,Z1240⟩,⟨(R u109 Z2321 109),(R (R Z5731 u32 32) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3299 128),(R Z6840 u40 40),(R u128 Z3299 128),(R u128 Z3299 128)⟩,(R (R (R Z4791 u20 20) u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z4894 u72 72),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5448 u27 27),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R Z7378 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5128 u27 27) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u109 Z1905 109),Z5544,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u126 126),Z6364,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3880,(R Z7805 u40 40),Z3880,Z3880⟩⟩,⟨⟨Z1119,Z5226,Z1119,Z1119⟩,⟨(R Z2188 u108 108),(R (R Z5648 u26 26) u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6604 u40 40) u108 108),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4583 u126 126)⟩,⟨⟨(R Z1356 u92 92),(R (R Z5353 u20 20) u27 27),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2356 109),Z5778,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,(R Z6893 u40 40),Z3333,Z3333⟩,(R (R Z4811 u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z5074 u20 20) u78 78),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u66 Z1756 66),Z5472,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2617 113),(R Z6074 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3716,(R Z7608 u40 40),Z3716,Z3716⟩⟩,⟨⟨Z920,(R (R Z5147 u32 32) u78 78),Z920,Z920⟩,⟨Z1971,(R Z5575 u126 126),Z1971,Z1971⟩,⟨Z2817,Z6426,Z2817,Z2817⟩,(R (R Z4043 u72 72) u126 126)⟩,⟨⟨Z1169,(R Z5257 u27 27),Z1169,Z1169⟩,⟨(R Z2239 u108 108),(R (R Z5678 u27 27) u126 126),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3047 u124 124),(R Z6648 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R (R (R Z4752 u20 20) u72 72) u78 78)⟩,⟨⟨(R u29 Z1470 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),Z5813,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R Z7012 u40 40),Z3434,Z3434⟩,(R (R (R Z4830 u26 26) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z4852 u32 32) u72 72),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u93 Z1497 93),(R (R Z5413 u20 20) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z5859,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7150 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z5097 u78 78),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨Z1826,Z5499,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6172,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3773,Z7680,Z3773,Z3773⟩⟩,⟨⟨Z1016,(R Z5177 u78 78),Z1016,Z1016⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5611 u26 26),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2869,(R Z6538 u40 40),Z2869,Z2869⟩,Z4219⟩,⟨⟨Z1217,Z5299,Z1217,Z1217⟩,⟨(R u45 Z2297 45),(R Z5716 u32 32),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),Z6766,(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R Z4877 u72 72) u103 103),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u93 Z1582 93),(R (R Z5435 u26 26) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z5992,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,Z7285,Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5115 u26 26) u27 27) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1856,(R (R Z5524 u27 27) u103 103),Z1856,Z1856⟩,⟨Z2755,Z6254,Z2755,Z2755⟩,⟨Z3854,(R Z7772 u40 40),Z3854,Z3854⟩⟩,⟨⟨Z1042,(R (R Z5200 u20 20) u103 103),Z1042,Z1042⟩,⟨Z2157,(R Z5632 u26 26),Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4511 u27 27)⟩,⟨⟨Z1254,(R Z5335 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2325 109),(R Z5737 u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z6848 u40 40),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,(R (R (R Z4797 u20 20) u72 72) u126 126)⟩⟩,⟨⟨⟨Z300,(R (R Z4903 u72 72) u126 126),Z300,Z300⟩,⟨Z1723,(R Z5454 u32 32),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6030,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3679,(R Z7532 u108 108),Z3679,Z3679⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z5132 u27 27) u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1943,Z5553,Z1943,Z1943⟩,⟨Z2794,Z6382,Z2794,Z2794⟩,⟨Z3885,(R Z7810 u40 40),Z3885,Z3885⟩⟩,⟨⟨Z1140,(R Z5238 u26 26),Z1140,Z1140⟩,⟨Z2199,(R (R Z5654 u27 27) u32 32),Z2199,Z2199⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6612 u40 40),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩,(R Z4623 u103 103)⟩,⟨⟨Z1400,(R (R Z5358 u20 20) u27 27),Z1400,Z1400⟩,⟨(R u45 Z2384 45),(R Z5788 u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z6952 u108 108),Z3351,Z3351⟩,(R (R Z4815 u32 32) u72 72)⟩⟩,⟨⟨⟨Z359,(R (R Z5078 u20 20) u78 78),Z359,Z359⟩,⟨Z1772,Z5477,Z1772,Z1772⟩,⟨(R u60 Z2639 60),Z6084,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3733,Z7625,Z3733,Z3733⟩⟩,⟨⟨Z924,(R Z5153 u78 78),Z924,Z924⟩,⟨Z1975,(R Z5586 u126 126),Z1975,Z1975⟩,⟨Z2831,Z6436,Z2831,Z2831⟩,(R (R Z4139 u26 26) u78 78)⟩,⟨⟨Z1180,(R Z5264 u32 32),Z1180,Z1180⟩,⟨Z2244,(R (R (R Z5685 u27 27) u103 103) u126 126),Z2244,Z2244⟩,⟨Z3051,Z6664,Z3051,Z3051⟩,(R (R (R Z4756 u27 27) u72 72) u78 78)⟩,⟨⟨(R u29 Z1475 29),(R Z5383 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5821 u103 103) u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3455,Z7037,Z3455,Z3455⟩,(R (R Z4834 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4858 u32 32) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1509 29),(R Z5420 u32 32),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z5871 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,(R Z7180 u40 40),Z3536,Z3536⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5102 u26 26) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1833,(R Z5508 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6198,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3799,(R (R Z7741 u40 40) u108 108),Z3799,Z3799⟩⟩,⟨⟨Z1022,(R Z5182 u78 78),Z1022,Z1022⟩,⟨(R u45 Z2096 45),(R Z5616 u26 26),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u128 Z2877 128),Z6546,(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z4239⟩,⟨⟨(R (R Z1227 u20 20) u32 32),(R (R Z5315 u20 20) u27 27),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨(R u45 Z2312 45),(R Z5720 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z6772 u108 108),Z3211,Z3211⟩,(R Z4780 u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4884 u72 72),Z247,Z247⟩,⟨(R u93 Z1592 93),(R Z5439 u26 26),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R Z6000 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,Z7320,Z3645,Z3645⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5119 u26 26) u78 78) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1866 u108 108),(R Z5528 u27 27),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,Z6272,Z2770,Z2770⟩,⟨Z3868,Z7789,Z3868,Z3868⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5210 u27 27),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,(R Z5637 u26 26),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6586,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4527 u32 32)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z5340 u20 20) u26 26) u27 27),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u45 Z2331 45),(R (R Z5745 u32 32) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z6858 u40 40),Z3318,Z3318⟩,(R (R Z4801 u27 27) u72 72)⟩⟩,⟨⟨⟨Z310,(R (R Z5061 u27 27) u78 78),Z310,Z310⟩,⟨(R Z1737 u2 2),(R Z5458 u32 32),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u113 Z2603 113),Z6050,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3688,(R Z7550 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5137 u27 27) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1951,(R Z5560 u103 103),Z1951,Z1951⟩,⟨Z2801,Z6392,Z2801,Z2801⟩,⟨(R Z4009 u72 72),(R Z7825 u108 108),(R Z4009 u72 72),(R Z4009 u72 72)⟩⟩,⟨⟨Z1145,(R Z5243 u26 26),Z1145,Z1145⟩,⟨Z2211,(R (R Z5659 u27 27) u32 32),Z2211,Z2211⟩,⟨Z3037,(R Z6624 u40 40),Z3037,Z3037⟩,Z4657⟩,⟨⟨Z1406,(R (R Z5364 u20 20) u32 32),Z1406,Z1406⟩,⟨(R u45 Z2394 45),(R Z5795 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3370,(R Z6974 u40 40),Z3370,Z3370⟩,(R Z4819 u72 72)⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5082 u20 20) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1789,(R Z5482 u103 103),Z1789,Z1789⟩,⟨Z2661,Z6102,Z2661,Z2661⟩,⟨Z3756,(R Z7653 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u66 Z929 66),(R Z5159 u78 78),(R u66 Z929 66),(R u66 Z929 66)⟩,⟨(R Z1998 u40 40),(R (R Z5594 u26 26) u27 27),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2838 u103 103),Z6460,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4159 u78 78) u103 103)⟩,⟨⟨Z1190,Z5271,Z1190,Z1190⟩,⟨(R u12 Z2249 12),(R Z5698 u27 27),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z6680,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩,(R (R (R Z4760 u72 72) u78 78) u103 103)⟩,⟨⟨(R u93 Z1485 93),(R (R Z5390 u20 20) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5827 u103 103),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3462,Z7056,Z3462,Z3462⟩,(R (R Z4839 u27 27) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24857 ok24857)
