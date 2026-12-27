import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24699 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105563719991326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 85222083821588) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 101166210383910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9408965512754617893054)) (node (node (lf 2885787659) (lf 14228652096) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 1044931880975925296) (lf 64324987297813) (lf 64324987297813)) (lf 6375989279) (lf 3244337)) (node (node (lf 954848892909928580) (lf 112163608428584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548459) (lf 1130534363923857512) (lf 1548459) (lf 1548459)) (lf 860201) (lf 3539327)) (node (node (lf 1466531) (lf 792718755695558664) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 8781587005880947834894) (lf 12953575601) (lf 12953575601)) (lf 16577896691) (lf 112155286634531))) (node (node (node (lf 1409359877) (lf 1753128) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 1062934734277804054) (lf 61026049810471) (lf 61026049810471)) (node (lf 134155184283858) (lf 129754720993348) (lf 134155184283858) (lf 134155184283858)) (lf 3326211)) (node (node (lf 95118293049483) (lf 138552156323916) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 138002669437008) (lf 134702322458773) (lf 134702322458773)) (lf 1892581) (lf 3547567)) (node (node (lf 819742003734659206) (lf 963870387358580780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 1130538762373087342) (lf 4362575917) (lf 4362575917)) (lf 68726792478765) (lf 12215148598)) (node (node (lf 88858040197222780681601030) (lf 1107970729612066824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 7674584207470803320854) (lf 1663171) (lf 1663171)) (lf 1135041812513980628) (lf 1135001675037114412))) (node (node (node (lf 1105927) (lf 98967723868206) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1130531060825522212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1007711) (lf 9076861048134287851600) (lf 1007711) (lf 1007711)) (lf 3244303)) (node (node (lf 9961448981879698046982) (lf 139654889193596) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957911) (lf 138004547862596) (lf 101717107957911) (lf 101717107957911)) (lf 7047258181) (lf 3539279)) (node (node (lf 1286173) (lf 963882482120884270) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1098979473275912200) (lf 12684992669) (lf 12684992669)) (lf 9298226494919463764140) (lf 1753123)) (node (node (lf 57727649128487) (lf 936833944040112140) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 8560081973902582349860) (lf 128106595147913) (lf 128106595147913)) (lf 135805189939383) (lf 112163608428579))) (node (node (node (lf 11208351879) (lf 14362771508) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 1130517866820010022) (lf 106114751783085) (lf 106114751783085)) (lf 9224371956932425629850) (lf 3326245)) (node (node (lf 12013723795) (lf 116561655611422) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1130537660177088582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047274535) (lf 3449251)) (node (node (lf 12953313437) (lf 14363033800) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 9076861010750892507148) (lf 17114341567) (lf 17114341567)) (lf 1144045712696983726) (lf 116559172567068)) (node (node (lf 8633859947400709554314) (lf 891797947900542990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1107975676206022692) (lf 59928820162573) (lf 59928820162573)) (lf 14020088513050675347516) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 14228373534) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1044920335634071572) (lf 130303739076749) (lf 130303739076749)) (node (lf 184723389923404) (lf 1071957877524906022) (lf 184723389923404) (lf 184723389923404)) (lf 16980385985)) (node (node (lf 13624254603) (lf 139650862661696) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 1071953478740197424) (lf 101716973740197) (lf 101716973740197)) (lf 15101321375) (lf 3359031)) (node (node (lf 1237015) (lf 138551887888424) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1130538761970434152) (lf 1564843) (lf 1564843)) (lf 15638249672) (lf 10940039198)) (node (node (lf 88255274414891845003001860) (lf 137997836648456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 828752501322055700) (lf 12953559225) (lf 12953559225)) (lf 16309182643) (lf 138551552344104))) (node (node (node (lf 2483134469) (lf 95669054717996) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510375) (lf 1130494776941264932) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269653364884) (lf 1071971072872398928) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3514795)) (node (node (lf 112710479093893) (lf 1835086) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 138004548485228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876131) (lf 3293509)) (node (node (lf 963870386419851398) (lf 954875282731925548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 828744803935240200) (lf 4094074909) (lf 4094074909)) (lf 68726792233005) (lf 1638435)) (node (node (lf 100617059360903) (lf 698140415009931276) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 1062950677196406806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1135041811574325428) (lf 107214061289518))) (node (node (node (lf 4764803079) (lf 11677581358) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1098968479434702884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810635) (lf 3440925)) (node (node (lf 96217938911371) (lf 783712102304301084) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 138005084799044) (lf 135802505339063) (lf 135802505339063)) (lf 7852564549) (lf 3318163)) (node (node (lf 10537312397) (lf 918844287226576948) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 6125057699778824273932) (lf 4362592303) (lf 4362592303)) (lf 8523735119) (lf 1835075)) (node (node (lf 57727112224777) (lf 1062934733606715404) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 101166076166180) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986913385) (lf 1144026468625399884))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (node (lf 12886352046) (lf 1130533259983028262) (lf 12886352046) (lf 12886352046)) (lf 15101305045) (lf 3326247)) (node (node (lf 1220629) (lf 1144024267119116318) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 1130531063778312272) (lf 105565532897460) (lf 105565532897460)) (lf 6912794663) (lf 3391869)) (node (node (lf 12886196380) (lf 1144052857240010876) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 6493992582353198022670) (lf 12819226783) (lf 12819226783)) (lf 7449944145) (lf 1144000075715338268)) (node (node (lf 59926672416805) (lf 1044920335231418382) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 8781541981979301953572) (lf 130306155323533) (lf 130306155323533)) (lf 16980549869) (lf 112160655638556)))) (node (node (node (node (lf 1335431) (lf 139648580960286) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 1130534358286712852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 936849889374634032) (lf 1728595) (lf 1728595)) (lf 139654889996480)) (node (node (lf 7453250302387237781643) (lf 1753288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1130538758212337712) (lf 134702322573461) (lf 134702322573461)) (lf 1843423) (lf 3391803)) (node (node (lf 30238650327059) (lf 1135019264605519912) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 1130537662727225452) (lf 1466523) (lf 1466523)) (lf 15906726091) (lf 11544059948)) (node (node (lf 125906229436549) (lf 1130517864806744072) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 828759098391920660) (lf 12953526449) (lf 12953526449)) (lf 8389566517) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 13423181868) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 138001058660388) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804116066455) (lf 1071984267011932264) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 918820095354028164) (lf 1835220) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 138005219573878) (lf 65424633159703) (lf 65424633159703)) (lf 1892515) (lf 3227975)) (node (node (lf 172041) (lf 123159530799148) (lf 172041) (lf 172041)) (node (lf 8389107741) (lf 6494001586253917896712) (lf 8389107741) (lf 8389107741)) (lf 139104127590605) (lf 13690830883)) (node (node (lf 1035927981531652258) (lf 792718755963994124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1468229558381068294) (lf 747687702660694052) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 69826975260727) (lf 116560313475124))) (node (node (node (lf 2617434119) (lf 138550143057966) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622121) (lf 1130500274633703462) (lf 35737416622121) (lf 35737416622121)) (lf 1827019) (lf 3359007)) (node (node (lf 95667109314694) (lf 774706000279437342) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 1130517868967493702) (lf 100617327796375) (lf 100617327796375)) (lf 16443580645) (lf 3309923)) (node (node (lf 8117414155484147122316) (lf 117661167435830) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 8560027917512914272268) (lf 4228309023) (lf 4228309023)) (lf 69826438094895) (lf 17046986878)) (node (node (lf 1400875) (lf 1098963530625744908) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1062950678135930916) (lf 1663051) (lf 1663051)) (lf 206716105818216) (lf 138552693514364))) (node (node (node (lf 1188972292462395396) (lf 14228570166) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12282405043) (lf 1107976778201088038) (lf 12282405043) (lf 12282405043)) (lf 14832804045) (lf 3375405)) (node (node (lf 99516339626131) (lf 918828887084204072) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 1130534362313244752) (lf 12886417588) (lf 12886417588)) (lf 15638257831) (lf 3506557)) (node (node (lf 15033958556) (lf 130852286586990) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702576) (lf 7674584203072756809742) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315726385) (lf 819744752982736926)) (node (node (lf 90671650296583557193433100) (lf 1071941932995690510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 8781587017975575740452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089087) (lf 15033663516)))) (node (node (node (node (lf 1335443) (lf 1638440) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 101165472858134) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 9003056039848619868208) (lf 16309215443) (lf 16309215443)) (lf 3187075)) (node (node (lf 42334217805837) (lf 13690847308) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 138001998348358) (lf 101716973625493) (lf 101716973625493)) (lf 942181) (lf 3408193)) (node (node (lf 100615985488007) (lf 139652339056680) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 1130538762238869612) (lf 2056347) (lf 2056347)) (lf 15772246187) (lf 11677491246)) (node (node (lf 1026919682161262724) (lf 1071941932593037320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 1098979474081218580) (lf 581699) (lf 581699)) (lf 139104664461525) (lf 94568939372588))) (node (node (node (lf 10000375941) (lf 14362705964) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1130512369127571492) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108003719927611542) (lf 1108015263054217324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244301)) (node (node (lf 918828892453707908) (lf 16913186940) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11437512780695877238806) (lf 138002668585028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1990819) (lf 3457357)) (node (node (lf 1286299) (lf 109962840358958) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 936849886690279432) (lf 16980123837) (lf 16980123837)) (lf 1135037413930598604) (lf 639043)) (node (node (lf 26940786663461) (lf 85221546950668) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 8781397866791225835556) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 135805995245751) (lf 1144014369366499382))) (node (node (node (lf 10134560903) (lf 13423247412) (lf 10134560903) (lf 10134560903)) (node (lf 3288703017) (lf 137999849914406) (lf 3288703017) (lf 3288703017)) (lf 2056403) (lf 3490079)) (node (node (lf 1204243) (lf 900815593589293086) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 1130533262130511942) (lf 135801968320663) (lf 135801968320663)) (lf 16443547813) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 116561924390988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 936849886958714892) (lf 8523341855) (lf 8523341855)) (lf 1144045712696983726) (lf 89620666974236)) (node (node (lf 11611234443) (lf 747682759824424974) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 891802890871013412) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2089211) (lf 86871887822876))) (node (node (node (lf 13422895238) (lf 139650191573046) (lf 13422895238) (lf 13422895238)) (node (lf 16308953267) (lf 891809493645049904) (lf 16308953267) (lf 16308953267)) (lf 14832738461) (lf 3408175)) (node (node (lf 117108525670533) (lf 116559909863464) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 1130538760359821392) (lf 417835) (lf 417835)) (lf 16577781959) (lf 3408255)) (node (node (lf 417827) (lf 698140414741495816) (lf 417827) (lf 417827)) (node (lf 175926223028272) (lf 9076536752677232869390) (lf 175926223028272) (lf 175926223028272)) (lf 1657385143260479536) (lf 95660598951971)) (node (node (lf 97318390292621) (lf 747682760227078164) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 9076861023945032040484) (lf 44535523106831) (lf 44535523106831)) (lf 14093884496544365527102) (lf 94568603549726))))) (node (node (node (node (node (lf 1106053) (lf 13423067166) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 891797948303196180) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 936849888703545382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114833121)) (node (node (lf 2885804043) (lf 14362869824) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950764785700) (lf 1130531061630828592) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 8523603999) (lf 3375413)) (node (node (lf 954862087519248530) (lf 13422411816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548443) (lf 1099005862830047336) (lf 1548443) (lf 1548443)) (lf 15638249700) (lf 14228676643)) (node (node (lf 1351717) (lf 1130500272620437512) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 9076861011850404134926) (lf 1581247) (lf 1581247)) (lf 16443662515) (lf 112163272884264))) (node (node (node (lf 2483101701) (lf 1835048) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 1071941933532561430) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960574963860) (lf 134152767569988) (lf 120960574963860) (lf 120960574963860)) (lf 3350935)) (node (node (lf 112710479093899) (lf 139651667968076) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 127555698122856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925349) (lf 3178821)) (node (node (lf 963857191810515078) (lf 918844286689706028) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 6493920521460625080328) (lf 4362575901) (lf 4362575901)) (lf 8389501005) (lf 12214362166)) (node (node (lf 88859811084653856798556166) (lf 698136016963354636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 8560027923010472411158) (lf 1728707) (lf 1728707)) (lf 1135041812513980596) (lf 1135014320024813612))) (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1062939682415673380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 778267) (lf 9076861061328427384936) (lf 778267) (lf 778267)) (lf 3293455)) (node (node (lf 9961593097067773902854) (lf 109961632088092) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802102669491) (lf 130852286480452) (lf 135802102669491) (lf 135802102669491)) (lf 7047258149) (lf 3244369)) (node (node (lf 10478020865789331144716) (lf 116559910125614) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 9076861008551869251592) (lf 16980091053) (lf 16980091053)) (lf 1135037413527748780) (lf 1753251)) (node (node (lf 57727112241161) (lf 1130517865075179532) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 8781442902787499622436) (lf 128107132035209) (lf 128107132035209)) (lf 1144050111280365782) (lf 112163609403468))) (node (node (node (lf 13355835527) (lf 15033860148) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961004) (lf 1044926383417786406) (lf 105564995961004) (lf 105564995961004)) (lf 8389369933) (lf 3162407)) (node (node (lf 14161207443) (lf 117661167239198) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1107994370387132486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927751) (lf 3187075)) (node (node (lf 15100797085) (lf 138552693817468) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 6051198666989325418510) (lf 12819292335) (lf 12819292335)) (lf 7449976937) (lf 116558702075932)) (node (node (lf 1417261) (lf 1130512367651176462) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7674737337554715590692) (lf 59928551661581) (lf 59928551661581)) (lf 14020088513050675216444) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 14362591262) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1062934734143586324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 1098979475289178150) (lf 123709085556937) (lf 123709085556937)) (lf 17047716064)) (node (node (lf 11476787339) (lf 13691846732) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1130534360165761072) (lf 101716973740181) (lf 101716973740181)) (lf 17114587351) (lf 3408183)) (node (node (lf 2080563219) (lf 139651399532584) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 1071986464089030764) (lf 1564827) (lf 1564827)) (lf 15638233288) (lf 10603749406)) (node (node (lf 88255274414894044026257412) (lf 891797947497889800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 738671707312914452) (lf 12953559217) (lf 12953559217)) (lf 9224480056519836713138) (lf 139648916504616))) (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155303) (lf 792723704772952100) (lf 105015240155303) (lf 105015240155303)) (node (lf 134155184283796) (lf 1098992670636671056) (lf 134155184283796) (lf 134155184283796)) (lf 3547567)) (node (node (lf 112711552835717) (lf 16912449614) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 130854233006190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925351) (lf 3342661)) (node (node (lf 1543675913) (lf 963882481986666540) (lf 1543675913) (lf 1543675913)) (node (lf 8389107765) (lf 6493992579054663139336) (lf 8389107765) (lf 8389107765)) (lf 139104127639757) (lf 1638563)) (node (node (lf 127005875364007) (lf 738675560435449868) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221259480481796) (lf 9076861016248450646038) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2023543) (lf 819754099167117364))) (node (node (node (lf 1543626759) (lf 14228504622) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 1130537657895387172) (lf 1450033) (lf 1450033)) (lf 2056413) (lf 3473693)) (node (node (lf 96217938911367) (lf 918844285615964188) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 135250333057092) (lf 101717107859607) (lf 101717107859607)) (lf 7852564517) (lf 3514795)) (node (node (lf 12684861589) (lf 116561655791668) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 828752500785184780) (lf 4362592287) (lf 4362592287)) (lf 8523735087) (lf 1835203)) (node (node (lf 57727649128457) (lf 1130533258238197772) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839325832) (lf 891813892295540772) (lf 127556839325832) (lf 127556839325832)) (lf 974965) (lf 14361935907))) (node (node (node (lf 7305658333200028598407) (lf 13423263798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886352044) (lf 1071947981182058534) (lf 12886352044) (lf 12886352044)) (lf 15101305037) (lf 3424553)) (node (node (lf 1946329107) (lf 117658348011550) (lf 1946329107) (lf 1946329107)) (node (lf 105565532897460) (lf 1062963871671484496) (lf 105565532897460) (lf 105565532897460)) (lf 16040927463) (lf 3416479)) (node (node (lf 15033680028) (lf 1135019264605536332) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 828752500919402510) (lf 17114325167) (lf 17114325167)) (lf 7449944113) (lf 774708756708950046)) (node (node (lf 59926672416781) (lf 1130531059349127182) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298815690) (lf 9076689887159191650340) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16980549821) (lf 10469621788)))) (node (node (node (node (lf 1597575) (lf 11543085096) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1107970730417373204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1044936280431722544) (lf 14430150867) (lf 14430150867)) (lf 17047486656)) (node (node (lf 1155085) (lf 1835208) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 12349300804) (lf 103916265447589) (lf 103916265447589)) (lf 1843421) (lf 3473723)) (node (node (lf 100615985488019) (lf 1144026463994478632) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 1108015258624950299) (lf 2056371) (lf 2056371)) (lf 15906726059) (lf 11543273516)) (node (node (lf 810742502000967812) (lf 1044920334828765192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581241) (lf 936849887495585812) (lf 1581241) (lf 1581241)) (lf 139104664576213) (lf 819749701120606252))) (node (node (node (lf 9463472261) (lf 112161729380396) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 90170355908644) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951430) (lf 1099005864776204392) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217)) (node (node (lf 918828891447050372) (lf 16913170556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437260579116744491030) (lf 108862053597252) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1990891) (lf 3293511)) (node (node (lf 1269787) (lf 1144037462198173740) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 828753600028393480) (lf 12953559221) (lf 12953559221)) (lf 139104127590573) (lf 13691543628)) (node (node (lf 1035923583015338118) (lf 1130500272888872972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 7305658340891777351716) (lf 127008023060679) (lf 127008023060679)) (lf 13798732086116386390070) (lf 1144013269854871604))) (node (node (node (lf 4764917767) (lf 139649654702126) (lf 4764917767) (lf 4764917767)) (node (lf 3288719401) (lf 101166211096614) (lf 3288719401) (lf 3288719401)) (lf 2056415) (lf 3408159)) (node (node (lf 95668115988618) (lf 109961766305822) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418983) (lf 1044943975603830854) (lf 135801968418983) (lf 135801968418983)) (lf 15638241445) (lf 3375473)) (node (node (lf 1302559) (lf 123158725574710) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9076536751577721241612) (lf 8523341879) (lf 8523341879)) (lf 140203773485231) (lf 17046683715)) (node (node (lf 3154485291) (lf 1107970729880502284) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1071957877390688292) (lf 5302231115) (lf 5302231115)) (lf 1024123) (lf 138552693776508))) (node (node (node (lf 9195012228) (lf 14362787894) (lf 9195012228) (lf 9195012228)) (node (lf 12148170899) (lf 101166882185264) (lf 12148170899) (lf 12148170899)) (lf 16980353237) (lf 3391789)) (node (node (lf 117108525670547) (lf 123156845396008) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 1098992668690514000) (lf 516157) (lf 516157)) (lf 16577847527) (lf 3539325)) (node (node (lf 303139) (lf 698134917183275016) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 8560027918612425900046) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315529777) (lf 1134996726899245086)) (node (node (lf 90673421238059478307651620) (lf 1130534357884059662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 9002947946860493013028) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 14093884496544902529118) (lf 138548935098396)))) (node (node (node (node (lf 7158066364012550996100) (lf 13690830888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 891797948437413910) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 9076861030542101807152) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 9887652997285959254020) (lf 14228750412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 114361557975067) (lf 134702591025317) (lf 134702591025317)) (lf 843843) (lf 3440961)) (node (node (lf 118208171532423) (lf 783720898397323308) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 1099009161364930670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 9224444023324234301610) (lf 13087653934)) (node (node (lf 8412526040113556504708) (lf 1130534357481406472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9076861015148939018260) (lf 614467) (lf 614467)) (lf 139104664461493) (lf 107213927071788))) (node (node (node (lf 11074117765) (lf 15033794604) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 936838892849070116) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108007568553853078) (lf 1108019661100728436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453)) (node (node (lf 1171471) (lf 17047404670) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 127553751547972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 8929278100447367282850) (lf 3490125)) (node (node (lf 1302683) (lf 117661167370286) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 1044936277747367944) (lf 12685058221) (lf 12685058221)) (lf 1135037413930598572) (lf 1597518)) (node (node (lf 22542605918217) (lf 137998105083916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 828759099465662500) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140204310323415) (lf 116561117995072))) (node (node (node (lf 11208302727) (lf 112162266251316) (lf 11208302727) (lf 11208302727)) (node (lf 4362477613) (lf 891803996086911014) (lf 4362477613) (lf 4362477613)) (lf 1728667) (lf 3178789)) (node (node (lf 1543675923) (lf 900818892124225566) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1071965573368102982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 3252619)) (node (node (lf 10671546511) (lf 1135019269706186828) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 1044936278015803404) (lf 12953575607) (lf 12953575607)) (lf 131407344877742) (lf 864780749122306076)) (node (node (lf 15772000427) (lf 792718756098211854) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 936838887815807012) (lf 1679437) (lf 1679437)) (lf 2056435) (lf 10469310492))) (node (node (node (lf 13422895236) (lf 13423345728) (lf 13422895236) (lf 13422895236)) (node (lf 16308920467) (lf 1130512369932877872) (lf 16308920467) (lf 16308920467)) (lf 16980353181) (lf 3457327)) (node (node (lf 117110136348821) (lf 1144009971319816232) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 1062977065811017832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16577781927) (lf 3441023)) (node (node (lf 1351843) (lf 738675560167014408) (lf 1351843) (lf 1351843)) (node (lf 175926223011888) (lf 828759097989267470) (lf 175926223011888) (lf 175926223011888)) (lf 1657385143260282928) (lf 95668450738216)) (node (node (lf 130303739125925) (lf 792718756500865044) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 9076870031144286797860) (lf 61028331806735) (lf 61028331806735)) (lf 17114783983) (lf 95668115193886))))) (node (node (node (node (node (lf 1138821) (lf 112160789856286) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1130512368053829652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1044936279760633894) (lf 1712209) (lf 1712209)) (lf 17114833089)) (node (node (lf 9597722763) (lf 15033958464) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950764785684) (lf 1062946279485440048) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 15101321431) (lf 3391797)) (node (node (lf 954862087049461892) (lf 14228717608) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 1130537662458789992) (lf 2056381) (lf 2056381)) (lf 128108541542600) (lf 10940022812)) (node (node (lf 29140078370853) (lf 101165472743432) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171377) (lf 6493929535256949604372) (lf 106115557171377) (lf 106115557171377)) (lf 16577880275) (lf 14228676648))) (node (node (node (lf 4630585349) (lf 16912449576) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1130534358420930582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 1044949475108126800) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3449251)) (node (node (lf 112711552835723) (lf 1736782) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 138004280049768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990885) (lf 3195205)) (node (node (lf 963870386419851410) (lf 116561655726124) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389140541) (lf 828743704423596040) (lf 8389140541) (lf 8389140541)) (lf 8389500973) (lf 12886237248)) (node (node (lf 88859811120682653817520134) (lf 698139315498287116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259950268482) (lf 828759098526138390) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 1135041812513849524) (lf 918841538044854318))) (node (node (node (lf 1543577607) (lf 13423198254) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1130533259848810532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 104576584825608356753915930) (lf 9076870070726705397868) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375389)) (node (node (lf 9961593105863866925062) (lf 918820090991149084) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 138004682096708) (lf 105015777091751) (lf 105015777091751)) (lf 7315693637) (lf 3359067)) (node (node (lf 10478164998020038606868) (lf 117659421753390) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 6051171644292049518604) (lf 16980091037) (lf 16980091037)) (lf 1957999) (lf 1753155)) (node (node (lf 26940786647049) (lf 1044920335097200652) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557309112518) (lf 9002803831672416895012) (lf 127557309112518) (lf 127557309112518)) (lf 1144050111280365750) (lf 112163272900684))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (node (lf 11879694508) (lf 1130531060959739942) (lf 11879694508) (lf 11879694508)) (lf 6241755165) (lf 3227943)) (node (node (lf 14161436819) (lf 123158725378078) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1130538759688732742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927719) (lf 3219847)) (node (node (lf 15101075615) (lf 139652205445246) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 6051207674188580175886) (lf 12819292319) (lf 12819292319)) (lf 7449976913) (lf 117658213703708)) (node (node (lf 24741897609229) (lf 936833944174329870) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8560181053094384680996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14020088513050138345532) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 15033679902) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1130533258775068692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 8560181054193896308774) (lf 14027423944) (lf 14027423944)) (lf 17047716032)) (node (node (lf 13624270987) (lf 1638478) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 1130537658700693552) (lf 99517816152213) (lf 99517816152213)) (lf 14967038111) (lf 3424567)) (node (node (lf 2080563207) (lf 116561923375144) (lf 2080563207) (lf 2080563207)) (node (lf 2056383) (lf 1130534364192292972) (lf 2056383) (lf 2056383)) (lf 7449976939) (lf 1335336)) (node (node (lf 99517413499013) (lf 1130512367248523272) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 7674584206371291693076) (lf 1581245) (lf 1581245)) (lf 2007157) (lf 783720904101576748))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 1130500274499485732) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116164807) (lf 1107999869891428432) (lf 135804116164807) (lf 135804116164807)) (lf 3178761)) (node (node (lf 112711552966797) (lf 17046683726) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 138004682702958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1990887) (lf 3162439)) (node (node (lf 188437) (lf 117659287535660) (lf 188437) (lf 188437)) (node (lf 4094009373) (lf 828752500516749320) (lf 4094009373) (lf 4094009373)) (lf 139104127639725) (lf 1638467)) (node (node (lf 127005338427527) (lf 1130493675819008012) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 6494001601647080685604) (lf 1630279) (lf 1630279)) (lf 8523800691) (lf 864790095440904244))) (node (node (node (lf 2617368583) (lf 14362722350) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1107975678689460260) (lf 35737416622125) (lf 35737416622125)) (lf 1810587) (lf 3490077)) (node (node (lf 783713206178758790) (lf 116561655595036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 138005219033156) (lf 135802102669479) (lf 135802102669479)) (lf 6778560549) (lf 3162467)) (node (node (lf 12684861581) (lf 117661167419444) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 7305649320498383061004) (lf 8523358271) (lf 8523358271)) (lf 7449731119) (lf 16912769148)) (node (node (lf 10920940892388331929636) (lf 1071941932861472780) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044949476249747592) (lf 936849888569327652) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 974953) (lf 138549404860494))) (node (node (node (lf 1122313) (lf 112162400469046) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1098969578946330662) (lf 1466419) (lf 1466419)) (lf 16980386013) (lf 3457321)) (node (node (lf 29139004465171) (lf 783720896249823272) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416630964) (lf 1130533262801600592) (lf 12416630964) (lf 12416630964)) (lf 16577798375) (lf 3441021)) (node (node (lf 123158188507292) (lf 1135023668021133388) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 738668408778031118) (lf 17114325151) (lf 17114325151)) (lf 7449747505) (lf 878296495940796446)) (node (node (lf 33538124849165) (lf 1062934733740933134) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989769868) (lf 8560226089090658467876) (lf 990906280989769868) (lf 990906280989769868)) (lf 16980484285) (lf 14228357148)))) (node (node (node (node (lf 1204363) (lf 11677319208) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 738675561106538518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309199059) (lf 1062950678941237296) (lf 16309199059) (lf 16309199059)) (lf 16913268928)) (node (node (lf 42333143932939) (lf 16913072252) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447573) (lf 16845832260) (lf 103916265447573) (lf 103916265447573)) (lf 1843409) (lf 3350935)) (node (node (lf 118208171532435) (lf 15034122280) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 1108015261108060268) (lf 1400987) (lf 1400987)) (lf 16040943819) (lf 13087637548)) (node (node (lf 1026919682631049378) (lf 1130531058946473992) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581233) (lf 1062950677062189076) (lf 1581233) (lf 1581233)) (lf 139104664576181) (lf 918828892922937388))) (node (node (node (lf 10000343173) (lf 11543363628) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 137999715696676) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 1108013064030961768) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178765)) (node (node (lf 918828892453707914) (lf 17047388286) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11437512784544503578662) (lf 138001997414468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1925315) (lf 3342663)) (node (node (lf 237595) (lf 963870387492798510) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 828759097586614280) (lf 12953559213) (lf 12953559213)) (lf 130307497500845) (lf 13690830915)) (node (node (lf 1035927981061849222) (lf 101165472776204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 7674593222366639472676) (lf 118210990497927) (lf 118210990497927)) (lf 140204310421719) (lf 1135007172595253302))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (node (lf 4362477615) (lf 138001058676774) (lf 4362477615) (lf 4362477615)) (lf 1826971) (lf 3440927)) (node (node (lf 95668115988614) (lf 900814494077648926) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418967) (lf 1130531063107223622) (lf 135801968418967) (lf 135801968418967)) (lf 16443613413) (lf 3408241)) (node (node (lf 10551816850382935736334) (lf 117659958624310) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 828759097855049740) (lf 4228243487) (lf 4228243487)) (lf 140203773452463) (lf 17047249022)) (node (node (lf 90068884478223274941366282) (lf 738675560569667598) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 1098979475154960420) (lf 15772262603) (lf 15772262603)) (lf 1040507) (lf 138552827732092))) (node (node (node (lf 109960357789828) (lf 15033876534) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 96767425675312) (lf 16308936883) (lf 16308936883)) (lf 14832803997) (lf 3457325)) (node (node (lf 117110136283283) (lf 918829986595848232) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 1130537660848177232) (lf 516147) (lf 516147)) (lf 16040911047) (lf 3359103)) (node (node (lf 319523) (lf 698136016694919176) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 8707601871202370748430) (lf 175926223028284) (lf 175926223028284)) (lf 7047094321) (lf 1144003926154002462)) (node (node (lf 90673421238059478307651596) (lf 1107970730014720014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298815628) (lf 9076734923155465437220) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 14093884496544902529086) (lf 139648446742556)))) (node (node (node (node (lf 1089541) (lf 639016) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 936833944711200790) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 9003083061446384140336) (lf 16309182611) (lf 16309182611)) (lf 3219847)) (node (node (lf 9887797121270128132100) (lf 14362968140) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 114361558589520) (lf 134702591025301) (lf 134702591025301)) (lf 843811) (lf 3473729)) (node (node (lf 118209782210711) (lf 7527082324569524437036) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 1130537662861443182) (lf 1548349) (lf 1548349)) (lf 1941613) (lf 12080930868)) (node (node (lf 1368103) (lf 1098963530357309448) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 738672806824542230) (lf 680003) (lf 680003)) (lf 139104664330421) (lf 116559776604204))) (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 1130517866685792292) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1108015258624950340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 43432789794827) (lf 16913268860) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730988573316399126) (lf 138004279394372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1876069) (lf 3359055)) (node (node (lf 1269907) (lf 918829986730311726) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 1062950676256882696) (lf 12685058205) (lf 12685058205)) (lf 1067481769849749676) (lf 1736867)) (node (node (lf 57727112241189) (lf 891797947766325260) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 7305703376888051138596) (lf 128107132035271) (lf 128107132035271)) (lf 140204310323383) (lf 117660629622848))) (node (node (node (lf 13355786375) (lf 12080234548) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 1130512369261789222) (lf 4362477609) (lf 4362477609)) (lf 2056395) (lf 3195173)) (node (node (lf 10134659219) (lf 900819991635869726) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1130534361642156102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449944167) (lf 3309943)) (node (node (lf 12819095703) (lf 14362935374) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 1062950676525318156) (lf 12953575599) (lf 12953575599)) (lf 139654017663150) (lf 864776894858919964)) (node (node (lf 11745452171) (lf 101165472792590) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1044925280483311652) (lf 59928820162629) (lf 59928820162629)) (lf 2056427) (lf 94568469331996))) (node (node (node (lf 1138699) (lf 112163071557696) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 936845489918836784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826911) (lf 3522863)) (node (node (lf 117110136283269) (lf 918833285130780712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 1130533264412213352) (lf 1564861) (lf 1564861)) (lf 15503777959) (lf 3473791)) (node (node (lf 1368227) (lf 747682759421771784) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 8560081961807954444302) (lf 106115691389105) (lf 106115691389105)) (lf 1657384043480219696) (lf 107214061027368)) (node (node (lf 103915728511141) (lf 101165472841748) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197523471) (lf 828759099599880230) (lf 61028197523471) (lf 61028197523471)) (lf 17114783935) (lf 98966650126366))))) (node (node (node (node (node (lf 1204357) (lf 10603839518) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 1130517865612050452) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1062950678270148646) (lf 5436465229) (lf 5436465229)) (lf 17114603713)) (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764670996) (lf 1130533260654116912) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 17114603743) (lf 3424565)) (node (node (lf 954862087519248516) (lf 14362935336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 1108013062084804712) (lf 1564851) (lf 1564851)) (lf 128108541542600) (lf 10469531676)) (node (node (lf 88255274378863047984037892) (lf 85221278515208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 828744804740546580) (lf 12953559225) (lf 12953559225)) (lf 16577880243) (lf 138549404860456))) (node (node (node (lf 1409392645) (lf 17046683688) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 747687708499165220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154714497172) (lf 1062963873617641552) (lf 134154714497172) (lf 134154714497172)) (lf 3482023)) (node (node (lf 95118293049477) (lf 1753166) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 129754721378412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876163) (lf 3227973)) (node (node (lf 963870385950048390) (lf 117661167353900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 6493929528659879837704) (lf 4094074925) (lf 4094074925)) (lf 7315497005) (lf 12885450816)) (node (node (lf 88859811120685952352403462) (lf 1130484879725854732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459208065340948484) (lf 936849887629803542) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9298262528114529304756) (lf 95662746656814))) (node (node (node (lf 2617319431) (lf 112161863598126) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1071946881670430756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810643) (lf 9076897092324469669996) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 9961593105864873598982) (lf 7527046286976412385308) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015777091735) (lf 134150821412932) (lf 105015777091735) (lf 105015777091735)) (lf 7315693605) (lf 3391835)) (node (node (lf 10478164998020038606860) (lf 117661972676654) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 6051198665889813790732) (lf 4362592311) (lf 4362592311)) (lf 8523735147) (lf 1835171)) (node (node (lf 57727649128485) (lf 1130531059214909452) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362699792520) (lf 9076590807967389319204) (lf 114362699792520) (lf 114362699792520)) (lf 1112522164304265398) (lf 116561923375139))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961004) (lf 1062940781927301158) (lf 105564995961004) (lf 105564995961004)) (lf 8389369885) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1135017067864358942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1044949473161969744) (lf 106115288719541) (lf 106115288719541)) (lf 7986798663) (lf 3375485)) (node (node (lf 15101075613) (lf 139653010751614) (lf 15101075613) (lf 15101075613)) (node (lf 17114325175) (lf 6125057700878335901710) (lf 17114325175) (lf 17114325175)) (lf 7449976881) (lf 1144003926019784732)) (node (node (lf 26941055082509) (lf 1130517865209397262) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 8707755005684329529380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 114852565098911132447113276) (lf 13423050780)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1071941933398343700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15034097868) (lf 9076861025044543668262) (lf 15034097868) (lf 15034097868)) (lf 139654889996480)) (node (node (lf 13624500363) (lf 1736904) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 1107982275759226928) (lf 134702322573477) (lf 134702322573477)) (lf 17114587295) (lf 3359035)) (node (node (lf 3691241495) (lf 117661435002920) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 1099008061853302892) (lf 1466539) (lf 1466539)) (lf 16040960235) (lf 1597480)) (node (node (lf 125906229502117) (lf 936833943771676680) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 8560027921910960783380) (lf 12953526449) (lf 12953526449)) (lf 8389566579) (lf 878297596391964716))) (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 101166076878884) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804653068487) (lf 1062977067757174888) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 774704907278172292) (lf 1753300) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 138005085356148) (lf 1499191) (lf 1499191)) (lf 1892547) (lf 3211591)) (node (node (lf 188425) (lf 123156845674540) (lf 188425) (lf 188425)) (node (lf 8389107757) (lf 7674584199774221926408) (lf 8389107757) (lf 8389107757)) (lf 130307900154029) (lf 1638595)) (node (node (lf 819750800901554310) (lf 747682759690207244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 828753601907441700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523800631) (lf 918833290969448500))) (node (node (node (lf 4764852231) (lf 15033810990) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 792724804284579878) (lf 3288719405) (lf 3288719405)) (lf 1827027) (lf 3522845)) (node (node (lf 86871016292486) (lf 1135017067730141212) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 936857584546742342) (lf 135802102669463) (lf 135802102669463)) (lf 15906709733) (lf 3195235)) (node (node (lf 14832345229) (lf 1135017069340753972) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 7674584201973245181964) (lf 4228309039) (lf 4228309039)) (lf 69826438291535) (lf 16912449603)) (node (node (lf 10920940892388331913224) (lf 1130534357749841932) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 127557309112456) (lf 1044936279626416164) (lf 127557309112456) (lf 127557309112456)) (lf 958569) (lf 139646433083459))) (node (node (node (lf 2751537159) (lf 12214452278) (lf 2751537159) (lf 2751537159)) (node (lf 3691421747) (lf 1130537658029604902) (lf 3691421747) (lf 3691421747)) (lf 15101304989) (lf 3309867)) (node (node (lf 3557007381) (lf 109962705862696) (lf 3557007381) (lf 3557007381)) (node (lf 12886417590) (lf 1071971070926241872) (lf 12886417590) (lf 12886417590)) (lf 15638257863) (lf 3473789)) (node (node (lf 15033958558) (lf 129752774959212) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 7305649321597894688782) (lf 1581121) (lf 1581121)) (lf 7315726417) (lf 810737553727979550)) (node (node (lf 59926403915789) (lf 1130533258372415502) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 8707800041680603316260) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9335178535360133824700) (lf 14362574876)))) (node (node (node (node (lf 1335435) (lf 12885426216) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 792718756635082774) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1071957878195994672) (lf 14295916691) (lf 14295916691)) (lf 3162371)) (node (node (lf 42333143932933) (lf 17047289982) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702859493557) (lf 108864000450630) (lf 134702859493557) (lf 134702859493557)) (lf 843877) (lf 3375425)) (node (node (lf 118209782145171) (lf 138552693194792) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 1108015258960576620) (lf 2056363) (lf 2056363)) (lf 16040943787) (lf 11678277678)) (node (node (lf 1026915284114751620) (lf 1062934733338279944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 1071957876316946452) (lf 565315) (lf 565315)) (lf 134706483601589) (lf 918841537910636588))) (node (node (node (lf 11074084997) (lf 14228488236) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 891802896575283236) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 1071986466035187820) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 1835222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 114359611818052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925283) (lf 3375437)) (node (node (lf 253979) (lf 918844286823923758) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 8560081958509419560968) (lf 12953559197) (lf 12953559197)) (lf 139104127393965) (lf 13691805772)) (node (node (lf 8486322024707295297670) (lf 138001058463756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 8560036937906308562980) (lf 127007083520135) (lf 127007083520135)) (lf 140204310421687) (lf 1144014371850010678))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 91269867536422) (lf 35737416605737) (lf 35737416605737)) (lf 1728715) (lf 3473695)) (node (node (lf 783713206178758790) (lf 963864888860835870) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322647) (lf 1062958374113345606) (lf 135802505322647) (lf 135802505322647)) (lf 15906676901) (lf 3457393)) (node (node (lf 10551960982613777399830) (lf 1144031965311123510) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 101164465553420) (lf 8523341871) (lf 8523341871)) (lf 139654017663206) (lf 734173611149213724)) (node (node (lf 11745468587) (lf 1130493675953225742) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1107986674409717796) (lf 13758980235) (lf 13758980235)) (lf 2072827) (lf 1144052854756982908))) (node (node (node (lf 109960357789828) (lf 138550679928886) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 138000521003056) (lf 12282388627) (lf 12282388627)) (lf 16980353229) (lf 3359023)) (node (node (lf 99516339626117) (lf 95662746484776) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 1107999867945271376) (lf 516139) (lf 516139)) (lf 16040911015) (lf 3383707)) (node (node (lf 352291) (lf 698139315229851656) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 8781388847497343172622) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1657385143260479568) (lf 94568939094056)) (node (node (lf 97318390292645) (lf 738675560972320788) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806791) (lf 8781695104366632828964) (lf 61028331806791) (lf 61028331806791)) (lf 14093884496544902398014) (lf 10603528222)))) (node (node (node (node (lf 872488965) (lf 1736744) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 1044920335768289302) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 114361557975108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3227907)) (node (node (lf 81000834017453136196747268) (lf 15034056780) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915996881045) (lf 114361558327376) (lf 103915996881045) (lf 103915996881045)) (lf 106994141370981130044981282) (lf 3522881)) (node (node (lf 118209782145159) (lf 954862088592195628) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 1108016360619688046) (lf 4362575925) (lf 4362575925)) (lf 8389501035) (lf 12080144436)) (node (node (lf 30239724216359) (lf 1130537656016338952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 7305649325995941199894) (lf 1630403) (lf 1630403)) (lf 134705544077493) (lf 117659288231980))) (node (node (node (lf 738671712145571973) (lf 139649520484396) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7010555477762724118670) (lf 1044925283906158628) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 778333) (lf 9076861042636729712710) (lf 778333) (lf 778333)) (lf 3211535)) (node (node (lf 43433863667727) (lf 17047486590) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 129752774836292) (lf 101717107957927) (lf 101717107957927)) (lf 7852597349) (lf 3457359)) (node (node (lf 1269899) (lf 954875282866143278) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 1071957875511640072) (lf 16980091061) (lf 16980091061)) (lf 1135037413930401964) (lf 1736771)) (node (node (lf 26940786663433) (lf 1130512367516958732) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 7674638258362913259556) (lf 114912455614601) (lf 114912455614601)) (lf 140204310192311) (lf 1135012670153392192))) (node (node (node (lf 10134610055) (lf 14228553780) (lf 10134610055) (lf 10134610055)) (node (lf 11215908654132681343016) (lf 936839992360697894) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1663131) (lf 3309861)) (node (node (lf 12013707411) (lf 109961766617118) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1098987171132375110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274567) (lf 3424633)) (node (node (lf 8191210140077751713934) (lf 138551887888462) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1071957875780075532) (lf 12953575583) (lf 12953575583)) (lf 139654017630382) (lf 85767142006812)) (node (node (lf 15772016811) (lf 85221681168398) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1098968476817063972) (lf 44535388872717) (lf 44535388872717)) (lf 2072701) (lf 95667980976156))) (node (node (node (lf 1006739467) (lf 12885540928) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1130517867491098672) (lf 1482805) (lf 1482805)) (lf 8523604047) (lf 3211569)) (node (node (lf 810733704834072708) (lf 116560312565800) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 1071984265065775208) (lf 1548467) (lf 1548467)) (lf 1908841) (lf 3506559)) (node (node (lf 1400995) (lf 1130494775062216712) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 8781442890692871716878) (lf 12953575609) (lf 12953575609)) (lf 7986913395) (lf 100066497314856)) (node (node (lf 97318390243469) (lf 138001058529300) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 8560081975002093977638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718399) (lf 100066161770526))))))
set_option maxRecDepth 524288 in
private def p24699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ec16782c305922e840958b8d071e0bc414a831b03f22d3c5ed83e307521a8c3718d0283f300e40a4808703f202ba6c8c049073205f427881b5059a2fd431886af0dca1a941cc8d909b4b0e540b74da389de368626785029b3f143c29e4d9d89de05f45e68d9b859a06d26ccc50f0ab5365e27685029b2b133c6c9c4f10a0536062c08d738bd216826b6cbed1b0235b45da80471ae618bc37286a517b60e5c6c74d9197b6363e01283aa9b1b17ec06a4d6d89de35b45e64d8b83be0c6a686cd0d0d4936065f68d8117c536260ba84e90349361e2788ce29b0301246b880710c661a5435a83991b0218c45fa4d819b022ed46c382cd1799361e2788d8582fa06d26bbcd7700e1360e275855a9b0301246bb8d729aff358c5df4d7d8432068a6bdc39909d20ec26bcc21701ad35de27483990c6635d634a86b5076135ce0388d71804a2f6a6b7c6b31ac2068a6b6cce31ad704bc5d04d69873218c26b3c22f19c1080e10181f9063535960988b8c9ac70e3c1774d618d92199a6afc4f30bf634c42598558889f086c0d1443b872e13241d544398872113c21d4d5d80d232f26adc413086d356601c81491a59355e15882fe9aab0e3c0b44d538b9e2f3414e8bf29aa3008c00f8b4e8c63139c1d842e38d9218c2170c2e1060e0b8a6a7c4d10a0d3536025807f00010bfe0ba82fe9a9719946a4c6db0c81351e003800302410bfe270805103490ab603183b885530ab417f82a8993f01a464f4129806601cc00680b2824b04a400781248b5305ec01d81928b4b037407f45438b5212942d2453f8a86128c29f4d45881611ac1fa46758db219d26a1c085015d35062c085a29a7f0b24161831a9a7b0d8c16d4d3b984a30a42b18c26830f05cc01481ef030d34e62c08d309a6f03740824d35810a02ca0dbc4fb036d18761ae861c9a671bec346c6e10d1934c627985fb0b8934be2e285c305b210d2696c085016134ae09f8139016134a620a858a9a4f02140674d2582fe076400d4d238b962672688c0491a21348610b855a9a3f13a41d7c399075d30ee2e78c3a9a3b09c418d4d1b82fa13dc25d4c0d808e01246064d198abe18b268bc4f700b606ca68ac2191091344e42f859111651976038865d1a1b1b9431746818db61a02682cd051a1a01c2688c399075e343e03886ad1a1b1b8c3164d0b8b922be2684c1d7047d341e25d85db0b0a1182682c3991a071ab41d84d0189d6140a36fc34906e5189631286de99ff0e5c1d44cfd8dc61ab267dc44d08be0fb267cc173030d17862e985e099ef08fc2ad4cf58ba60cac2f04cf3872e13041d440b98ab6075c18d40b5816a001405c4cf188e20fb2677c13706a2043c0ab4ced826e0d5405f815899b30d2466c46d58b32164c25d4529865e14a42f2461d83ae0984122410788c6148c36a41038206001c083407b82f600dc26c829b033101e603d800300f1186e000861d0c3533ae28a83d88777019c1cf843109f20eea674c36b0c01339e269850499cb130c0c34ce382fa0b2c0da4ce182fa13c40d94cdf89a2140a66ec2790635336e13882dc99b30c941bb4cd781ba049a66ac395092a05ba300c5d90c01334e209846093e327cc4f8846099a31b243544ccf8dca1972666c15b01a5332e2c085c699930ef4663c4ef1985316e06f831a8cc3056c62d46238c461982048c13f012108a611582290635331604680ce99870e7c1dc4cbd873e32f2660c5450489195e313865698b7033c00a81208d7f316c35f4cbf8bb206dc27b84fb0c0132f627e83b8997713ec0da4cb982fa06da65bc0e1024132d606e8120996703e4079801a996311c42114caf89f232b61cf83ba99570e7c27e83ba995305f427e81b6994f11ac20583ec994b1a9c31cc6db0c711af637b86bc994711ac1f64ca18dca1a9264fc4fd0369189e31386be8ce71bac3394c9d8d521b2432f4c9b866a31f2324c6870dc2192264cc13b027e033a64bc255108932562c8832b0bc51b4e287853a8af71b4c2bd4c938d0e1b84376450b83ae0902284c5090942142a648c4ad0966155a647c4a10946155a646c3790de1322e049851d18f91bd627985c48da71bd437b86d299130d6446e46d78c4e1b5a633c32d18cd321e62686e6990b175423f85490be531d61948c7499070b94640c30f049131fe0bf8181063531ee2ea847f069a152463d837498fb075c10846298baa18a263dc37b0bf118a62a4862898f30f5c2304c778bae0d0c29b85ee8d3f174c34f4c758ba6119c2c885e298e71b341ba4c718d32191e375864698df1b341b94c6d8676082a342c6eb0d091cae397872b003531ae1448c6298d303a42c6842498cf119c29285e498cb09c463148cf864a0c8c4674c6383ae0cec18d4c61826a119c0a24c5f84b620c262ec5d30b220dcc2f086cd8dd21a6234fc4670bc5198e32d855f8dc6198a2aec37b05e503562ae84ab0abd034e069800d01a918ae315869e8cfb18ac33e46198c321b3424f4c5b8db21bf233dc6d90cf531661b5835d0c1919de37b867698af037400d4c558826109236ac57b0bca1b54374c6eb0dd131462ea8c5098a71a5c328c6f70ca1314624081370a920d642fc8159189f1bfc32cc6cb0cb1313637b86f48c9b0cec1064629869a11fc2fc837706f71bd437b869686f318a432642f386f60bcc1bc4c4b87aa0faa624c34706f1) (q (ReplayFast.packedGroup 6 0x54609c8150833705ec0cd419982f606620cac17b0329065e0bd8196835f05f40d7441f8bba146a13ec18104f90e8e1d1841e832705ec0c9415f8276057a2f7c5d70bdd1a7e198869e85b3019416c4b7180ca361a51ec0611b551a3e0348ca8858711dc63b40c7809e01545b3405185862f8c51e80c700a201640278b710d1e01ca218c63d0d450b0e02882c30b9a173c5e68bf517e610c410ac4f9059e332a107c20f06020852028c0c700a2016c6e28ba080a32e845da812d171a014451e80c71b0300d402e80729aa700bc1d54cbd829203fc00a80ae97df13d46614bbf80ba32f251ecbbf05862f342e685cf17ea2fcc167858114792efe5d08bbf025a2e325dfcbef177e0b0c6a98b4f179935fe02d807297df2e846bf8bb517c60b0c0e0863117de2fd26bfcbcd018e2fc46eb42d785ae05740904d1785e2335e1348c6304d532ee02c807298cb0d8c63241b580b605f468b84f7046e08ec0da4bf180b62f6a5f7c2c30ad62fc42798bee8cd31a543344b4f87220bc2597c3d707e106d60da82bf063528f61618d3117e215ac6bf4a3b80ae01d2356c073000a0342320c4f31b010b660be82d91975031e5978bcd018e01246e88be287630f3c66140c7965e0b0c3528bcd0d5a2efc51d8a3d03862ed4063806909fa35441c28c9f174204ac6da8b8c818f2cbc16186a5179a031c5c681c3176a1ab45df838f1b362fd46ea8bcc818f2cbc1618be309be0e641d886b10db6190435281c3176a05f45e686ad177e28f451d8cd717420b2c0328ce3035e13dc10b822b045a2fc45b883fd018e03140a9807d00fe0e3c6a38cb7169e0ba41148203067a02ba6cdc2cd05dd363e0be82cd09f606c26b2c10b018535460be81b503660afc1144cd782562cba5edc17d1b351a963528cd71aa22cba1d5c39709820eaa352cb2f05862f8c1cc84df00920ec435786e50d4a0b0c5ed84c11b1d335e5e68b2f058617342e78bf517e616046ed8bb509c2011c0978ba1059e332c69884f917e22f8c6b78b7100be335c6b24ddd87320ec26edc4fb059a332a6ecc397075506960ba81a49adf05d436e82251add36062fd85c29ae712b46b941b780ca05f416c81b6920f13546c046ad965e241c3568be31aa30b0c0978ba108623762356c2c303960e6426f804907621ab4371862d0b9e35445f9490785862cbc4838bcd025e2e840338131171a335c1678dd98b9a2fd264fc17d193d241e1618b2f09fe0f3416181cb120d113e0ba844e9ba3011c6e8817d1769375e5fa8dd5858617245f9829d1ba70e4c1784dd1808e01145da8ba1193f0b2c64f4dcf89c235da6e6c0631959366e27d8d9a97df0b0c2b8856b17de2fc46e5c50f0bf6155a6d6c51108c110be0348caa885b10bc2164d7186de05a26b5c153024518f6371863c9ac7056c091468f800a36b21d2c6f70d1e0bea161c2c3074a017459780671ad50e96161804117c60e645e68d7100b62ed427483a51ac60ec21d2c05b176a015c5b88bbf0432010402c8ba109d205d41cc8003001a0ec435786b30dca1b243528667034e0abc1768bdb025a2e3414e8bf30876132401583a5169e36c61ed8db09b9312ac2814d719ae20b0a6bec33b055535de0ba81bf1af935c65978bcd1ae237245f18bb509d205d41cc80411aee06fc5df838f05de0abc1d886b30d92199c0d3821704d1372659780651ad5371e1fe8dbf0db92fb62678d9e8dbb138c1fe83ae8b6712cc2ad4499806a01d2161c2c3165e2fb424c83b9873e13bc1e083b8885705f464f4427884e111c215449997c60e641618b2f17da2f346e28ba11b0e2ed402a84e917b601cc00e8033169e0ec435786b30d621b9436486db0d4a1b74320843b07562fcc24c84c517de16cc6a382ef02a6056c1c78b71177e01fc10c80c08b670abc1678bf50b6617c41c98da89b8b04b46e24d758d621b6c32080c09a9b13a402a8175073235346ba86209b8b2e346e1c03500e537061d78dbf818a35243584dbd8946156a6ddc45708a210ca6dcc03300e536de0198074870f0e1c6dac29505e136ce1c781f9029205a417882ef06ca0a2e14a828b063536c60a480b09b5f05240b44dad82b6033a6d5c22d19c1368e25784b1003518c61cc82b10c6236246b0cd610d6536460ad8d26885b10b42304d6d842e0342161cbed058612f46d38dab17ea35b46d18bb5037e2efc5e68047092e36445f14dab897a365a6d1c4bd1b2536760248d689adb36746d18d6c9b5317a43064d6d892e2f8c0248d6c9b3b2fbc2628bda9adb35c46824d5180e204bc098801d1aa22f345d08b8d02920a742d242c397da35b416184cf1b3a369e27785029b3b0b0c1d48bf517c601242738da109e22ed40df8bcd177e36466b48d638d661b243338d631a4305d415781a71a07085c367c38f04d10ea62678d9685870b0c27786cf17ea140c26883a88d9f36745da81bf179a2efc0978ba10d530b3c6b142c397c601241cc8bef179a36445da817509d206fc5df82c309d613b45f88bf50a1a35a409886af171a1b941c786cf05e2127c14e857f17e50b0e6c88bb5037e0b0c5df43a98b962fca161cd6317de35c46c88bb509d205d40248399055e0b0c5fa8503094613445ed8bf30afe340c35486c90da2199c24f81a70a1a0ea2681c39907550ea66908bf08593021406842c39ae213a40248399147a) (ReplayFast.packedGroup 6 0x15c002801d006e2fe426681bd18860f041e18c3f188237643518cfd176a0fdc068823318891ab602b822d0d592d8e5b28b9b16de310c51e8c0f187a00bc3638005006e2fe4266807900ae0f046ec8b63187d2dbe61c8c3d16ca2e6c5a88b61004e13046a986c70d5600dc3118bf919f22dae1c881e304d52d9602b8dc296c70e2c3514b5180661b1a5a6c6cf1871275e6208c3d13ae01cc0198b6107de2d261ef881a93af06f45fc86eb806e01ca1fac4e10386068a1f7c3ef08920fd2371c5fb19291aa6274805504360fdc3754431805e0e9a1c5c4e900aa157c6b681a2870f08f427b8cb8836b08f4371405380a6377206cc43101b20e2c5b78b4916ca2d3435489d713aa06d4096838716c52d362188b6a969310c406c8b4916e22daa5a4c43101b20b645bc85cd16e51aa60288c67114d10c665f80d91692016c6dc8079078201445ec8b4d07be10c43548b5088630f042188bd88d53359c5de8a390d5110c602d8db9169a00ac02884f10366085c5ba8b9f009610c25bbc0351afd2dd65b88bca886301fc1ef843096db013c36e821d1b7d2da613882a29693036402d8b4900f12d9e13c8bcc96a7077c25d4b5199562fa25a4ccab07892d1e10e8848968b12ac29c438b81b2016c655438987120bc206cc38b00a203645b485750ae615b45b98b75034e2dda1c5ccbf07151b86085861a8717036403c805107162eb45d983c10aea2eda1c5c0d900f201441c58bbd0dc2229c5f481a70ae62f9a51cc4c500fe00ac0f5809d194a33fa354c1a717cd0e2e1e0805d1b7201741c58575043201345fb8bdd16a201fc01583df018a18fc650863719fe027424b82591b890e2e5e085cd0b9e2f0a10acc8f1a01069e2758da081b301e406c8b67034e2dbc0638079034e2dbc27489d713aa01445b583c516da0e2c5b28ddd0d5e32840968b631b6635ac5a241a7878201745b985cd195e2de206cc0d9197e01e41e08051146e28e45e5838f05de0bc413888a717d209a41188d1681b301e406c83ad0789049e69082ee81b3014406c8bb7176601745a440d9809a05d402880d917ca01745fb8db900e62f745a88b9d003a00d403f83df17462f5c5c740d980a201e406c8127078a0e3c17782af09c2013402e8db900e600d45c58b470d46157c68181a6824f2e246c08bca81b31734026817500b22fcc65d86a9042a001c01a8bc9024e2e2416780d916a52e260268bcb0a022e225f5c3dd19e52f261fd8bf7195a173427c84f517f5085608486a917ba17342e7821517911aa65f285cd17961aa45f54d6b80560f7c1d3438b89d201645f98cbb168a001c00e83df024e0abc1d386a30abe33f40d38bb5042e319c275855b1b3209a413285170716084a675c4d11a0132fe0288ca987f2229a5dcc36706352ec61ca826a96932ee46dc8bb1169233ac6b74be189ea32b25a3cd53168d2f7e14e8420973b2e745a840d9872e01fc4a8802b01b21a8a5cec02b072e01fc1ef80d917392f5e1cb80db0c2e2e7635183a681b318f430b80c301b235aa5c5cb9d025a2e2a5a3c951168d2f1e2348422978b01346544bc38ad215d45e18bc7197e2f1210acb9d17c208545ef4b89979e13845e48b8917ae354c27c86a30b9e157c5ea81a50b020abc2e34dd188d60faa5dcc3fb195a13d45dc4bf787f632b427a8bf68863031421883a6997b03d40734951805632f2471c8e3021e25426e7c2190345000600080c49b8b086437b4dab84e6039a03bc05b00ed366e5e78baf03822eea6c4c49719fd00066a480009b0f108c6bdc45707d935de02d86e49adf00ac65e84090d221a9a6b0c25b0c512fa61fd83f917d12f5e5eb85cd179d352e247815e81230f5c0484d2f946e28e42304c8386c6320a694c3df19fd347e0b187e681d703ac30d4ced8c2e1a8a675cb4907be2ec2673c65102ad3396026821909c2068a671cd6117c532fe2c08640997b0f7c67946eb8dd62ed2654cbf509d208643754c9599221902633c3f907ee2dda37bc0c51a96068a375c6b50cd2068a372c22f0dc713dc0d946e1977a15d45f246db80aa35ea36cc4fb1a5d041e2e981068da300e465e46cb89c635ba330c05f0cc11b260be8cbe8d8f015c03946c58086373a361c0471aed18c602a86308d7705cc67245298ba614a20a2c1350289055609b815482b304dc0ac45e78ba6179a0c5c173031506260b98188828f04d40a34143826a050a1d3c397074d055e09b8156834f05d40d341a182ea06820d1c175034517d62ea85f48bef17542fb45f38baa17ca35cc5d318cd1a862e98c948bc7174c2f145e58ba617922fcc5d50bf1193e350864e8d2b1b2c35d46218d2a1882319c6950c651ace36486b28c871b24321463b8d9218ea349c6d90d7119b636c866c8d0f1b84343466b8dc219aa337c6eb0cdd187e375861e888b1bdc22246898dee1a22348c6db0d8518de37286368c2f1b8c30b449f8da2127a222c6c5088919be363844485f71a4c17d461f8d220bea0eac66f03a9000630f80008c2f185c00046218c42000263bc4b30a752fd6274805507f20eba36ec04f0db92fce02c8db897c701546c442ad873e0ab25e6c5db1a51061e2638186976b015468f43a1874233aa5d0c48119d92e360328ce28b1713c467340e7827a039a28dc5db0b1507860bf81e0836705f40d941b182fa06c21ecc3a107b1))) (q (ReplayFast.packedGroup 6 0x33fc6d88b9a97bb01245ee86a297cb0cdc0a8407d987a311403e8c3f09c600b45a1804900de00946824bdd99fa3772227c02518790b1e272844e80fb0b1c60d8c4500fa0ab42b68c40977b05246a1407d858e306c622802d16862e0c021821d18722f742af8cfd0c7a2ef460784f117ca031403e807f16c21b7461f8069085606cc162824503ae2f9c0a48039015d2f9e5c18c39005a2d0c62282c718362f742af8bbd181e2dc42834be587f60ff46208c3f00d233225eecc3917b200b45a1804300de18b40384bd9805a2d0c00e802300422fe45cd8bd789a62f2e14c8198977b13943614bb787b62e3e2668cfe855b13bc15641f789ca007c0fb42c78a122ef45fc82c7176e3102163c02d16860b1c5b0801f171e01bc038862f19422f2661e8bc3899a34a25dbc3bd176e30fa5dec02d16860b1c5b0801f171e01bc62284d3187a2efc26d84ef09e230fc60786cb17062ef4351813108762e6c6238c39007a0a740cc4bbf89a6140a5dec55f19fa068c0298217199a2eaa5dbcc4509c600b45a182c716c2007c5c7806f00e2344431683fd0abe2e0c51e8c0f0a9a068a5d9c4e3003e0fdc688441f87aa107a5cec27105bd2e3e0168b43008e010c6078a3d17050b1e1638c389717056c5d542c7871e0b1c5ce8c0e858f00b45a1826b03fe2fe4011806f188a2c6458a89d7170602145c78bab02b6017c17782f1019a0b1c1608c6293af139402381f7844a01c40b9cd19034501be622806f02e6310c0168b4303ee306c0df81c5181e30e45fc8b71007a141e5c48baa83ef05cc6218003005a2d0c0fb8c0f03762fe401e829385262e6a1becca1074d0ab61de82ac852700b40988b4283ef13c40168b4316322c544eb8bab025630e45cd8d51071e36d20b9c003005a2d0c0e181cb0392303c61c8c1b17f200f401d8b9b16c205cc61f804903ee2eac16581af042e08b45c1807f1b8d07de016812b168505ce0168b431872070c6078c9f02562eaa037cc45171601bc5b0409b89e2141a037c02d1686007c58c8b1500de026c62181f717f205cc0dd81c5181e306c61c84f1147a2dc45c18bab00fe04ac5cd838f187a0bc41cb82951aa201a461f83fd0dba1abc358861b1a9235920fbc02d16862c6458a84d30332065c19d822917560df460781bf1872306c0fb829286fb01945b5429384522eac58c8b1505120c6c1be82c705dd08a60168b43025630e414c8b9a813700b45a1801f16322c540e181cb0392303c61c8c1b17f208a4007806900ca018461f8bab170604ac03f86dd17361abc14c8637032603fc0f18141013508a61498d51094206640cb828903ee08a418d82c5035d0a4e0fe829303252e8e27e81b2973f06640cb829303ee0c6a5c5c02d16862e2c5fc81c9037607146218c0f183630e45cecb7117562e3e0168b4316322c540958db317352e2e0168b4318722e2c60781c3037e306c62181ff040d2e2e0168b4316322c540938b8b1835049e09381ff032e16a425084a305123544114800d03620784162831a9717072c62184d316e206645d58299171304ac5cd41278526049a5bcc6170c6a02721c5c057010a0e2a014c02903ce33e25bac4d903312d4619d8c7c840f134c0cb404d8d56188c0c4402d805a306c0268b5116ea2fe4103801d006630f45b081e70e612dde0f386ac96eb2dd40264b51805a306c5a88bf916eb00dc65d4b51838e06e46218c0f13af2dc461c46ad838e1cc2103ccbb0099049e1038192809b049c61f805d009a275a093c127075a10e403c8bab1706012c0168c1b0d5a310c26f8ddd0d6a19a45a88c0f0382373a5a8cbab1706012c3568c4309be37743578ca100b630f46a98dc317351ab65c183c319523102093c04d16a22d82026cbab024e2e0c02686ac96e700dc03a46ad80ae1ab2398c4cd19f232746ec404d805a306c0268c3f07820efc6218575188101361d6843910421cc40268c428e63024c1e18c3d18820fbc1ef889c809b00b460d81c7009a30e2093cbab00fe1cc40a981271b86012c0168c1b00ba016c61f8c0f09d208645b7cd751bb9049e0938baa96d713c42698d850366066463281968e6301e403f8bab00961cc461f8439101604b40858b9b16d635345bb8c0e96d700ac61e473181260f041df8c3d188631041f7839700560f7c4a88731100a1a8c08586168d5b01d401a8127825a2e6a016c02d181e35dc622805b0d5a2e0c5b58c3f009e1b741fe86af0d6232846a48b6f16c201fc0938c41018a085c6708c4312a230f2093c02d181e30f40938b9b16de2d8401386ad170635dc6228b6b187e1b743578ca10756376462184bd09e20f0c2824b6f805a303c02d8db896d72dac1df807896d700b46078d77188a31045df83c10ad2310a016c12717361ab45c1802d188630f4017807907860f046208c3f17ea1abc6508dd9074e12f426683df17f22d8401b8b4d83fe065a1dcc05d077100b60938b9b005a06f45fc8037197604b45d5402d98721ab45c18127173600b4026cbf900f6173c623402d809a00b45a686bb16d630e25a6c4e10cb6157c0d1821716992d960c48bf896c700dc0c949d79b722d82093c035024e32ec5d54127806a35fc6078127187e017403a83c1077e275c6214127806a35fc60784e91872014c35a8669071e1ab45c1804b024d1ab661e805700e61ab4607807916c6) (q (ReplayFast.packedGroup 6 0x6a469e4c43869a17da5ecc47f17b13106240835917b130fe2a585f8987b31bc2f14c3989061a5260dc3730cf31b342f243e58cf20f92607c2b717f734cc2fb4bf987a60f925fbc26f06562c642f14be980c209125eec1bb17fd2f662a485f897af1ba42f14bc98416135c0cc4bab882610d25cfc58d054d2e6e1e98400971303a41544b838a0217425bbc061003515ee2bd85f891b30d5c1ac88d896cb0d642fb8b61989e05625a7c6bf07fd15462a885f8968703bc0a24b1999260a1258bc5f90d7e1002589c30f04191b061ae82448d2b0d4c2d785f68cfb19f4360467b8d26192a33cc6950de119c61ec84608b671bbc34983e68b4b082c0ed85388b0700f40c9450789a60652261c4cd00510e1e2698385806e065a17dc05f18ad0bb627481a285931974014429381be09f20fec061070d07b602f8d6280df130c011862f0c5a333c2af86bb03120fd419381d300dd0796011865d03f9049e1c3823d023a035a059c04700e101be270804707ea0bec0d2402d8526049c05d806f0a8a00b45a18b13162e06d4607804705da2fe4011850700c601c4317862d199e157c059838505922d842c18c4309c2130c35d83f5034a06240f681e505f709bc1a782270cf60bea2c1c06f024e141c059806305922d840168b43036a303c023829305da2fe401180710c5e328426583bd179231021c2c02d168601bc09381b5181e011c14982ed17f2008c038862f199e160c5b083850051160e05981270a0e018c16440b3805a2d0c0378127036a303c023829305da2fe401180710c5a157c3178ccf1942085c11981a31836125c0148cf916c230f40f18085089e33fc5cd83db007202ca283cc3f0a0e01bc09381b5181e13a40168b4305da2fe40118047052602ec2a28b13162e01c4317862d199e157c67c818917c6068c193826f069e074c30f8679049e089a28bc023008e0b7a283c2ed070a2fe2265c06317dd0bb661c802d1686374c14c813117350a4e093806f005a2d0c0da8c0f03760a4c5fc41b580c206d2149c06f005a2d0c0e1823b1885049e0168b4300fa303c14981270376132c01e8bf8824f30e40168b431706010c61e802500e218b42af807d181e049c6e781a518360abc1768c430982141c1c782ea8a0f30e40168b431706010c61e802500e218bc667829304fe0a645b242ed80fa303c0168b431706010c61e802500e218b42af8127034a0abc61c862f199e0a4c1c48bf905da133413f8188824f30e40168b431706010c61e802500e218bc667829300fa303c24b84e118860e245fc818904fe0bb40168b43187a00945c1804300e201f460784e11886136c316855f00de0abc0d08217024d088e261802309c2010c317862d199e157c35d81890d8a0fd40d2826f064e087c11183a50ce207d2265c29300fa303c0168b430376070c5fc8c3917ae310a25fc4ad0b65113e0108dd8874300ec0cb4385899a30f211dc4d31a0101f60168b430476310c61c8b7117562e2411d8c43187201f460d802d16860e245fc81c5070a30f21c4c03d17ad0e16037823b188630e46758c4709962f640168b4317060e0602182df80e20b163178ca11bb10afe2c1827c84c706cc6328d84847701bc27b8263005a2d0c283806f09ee08ec131c0651b0a0b2c61c423b805a2d0c227802d16862e0c021807d1836072c038862f194208ec62384bf1bb230f211dc23b053a30e211dcb8300fa306c14f8bf9057e08ec13142bf805a2d0c0e5803916c207f432f82e31715098e0168b43004603fc0a48c3d16ee2d8211dc06f09ee2c6458a800f01be06cc6c2823b046e0b7c18d829d071107f62618028811302241d041b18d320dd203ec1b100f907e628b81e0836301bc11784f71b7a01bc11784f70366000c0d8802d16862c6458a81f91886072461c8bf9058a0afc5cf41f99a0201ba03ec06f045e13dc03e8c43024f34046de806e80fb2e0c03e802d1686010c5c58b61024e2fe40118070824f2c6458a803b024d01f6037822f09ee2c6458a807d17f206cc0d8800301aa156c1b384a30a2e065c0cc81fd1a3901f661c862f199e00b45a180230d76078c037822f09ee2c6458a81b1058a0afc2ad82630a2e0e1418d406f805a2d0c622806f00fa310c0fc8b6107022eac2b58c1b17ba303c2d28b83171618b461c8cfd193e2d3a2d2c07d188631142b585a518352f760168b43188a01bc02381f916c207dc5c185a5988a01f4621856918820e042d28baa9717007c0218070969f1b7461f45a582b633521c0c02d025e2d0a14fc03d05422dd2114c3db19fd07e603e8c4303f22fe42618bf7188a01bc14f82290c5e333c0c4827f0ad6306c5a78c38853f00b45a18041008a010c5d58d91170508a65fb806f005a01c45a1404d807205242d2827f009a37620fccbf700de00b45a181f91706010c03881f91706311403e8c4317d215ac60d41f983f22e6c5ee8c3f00c6349c0168b4302562e2a0fcc22903f2306a114cc4500fa15ac62141f996322c540ff814903f21b4414f828d04520c6c5d5838102ba05a25f4c02d1686010c01d807d18863114316855f17d2303c11283f497ef00b42278b4297cf0a6407f4bdd97ba00e41494bdd97ba2f9a5f4cb19162a049e0938c3897cf31145c183fd00de20725eec02d1686113c61e808500fa310c2608c4509ba00b45a18bdd1aa6) (ReplayFast.packedGroup 6 0x274650b812f130125862608a74923b07245398bcb14551cde1ef873680ab015435688c79b4200a23ccc3ed0a791ab609e813f1b45015601489b100aa26042678503062a0c2c27584f109de2a24527824114f2011c3ca89db00fe08946e34055805229d401a89b1089a116c211805514fa33ec1ef889a80ab133c22a845b0786141427784ed0866258201fc423121900a60148a75005226c45428055007e07bc5158037007a260411dc13113f500fe226845f07e600a44d88a8507c601541818315042200fc01e8a73047627ec14d8dd7123908ee226845b085224a201fc44d08be0fcc01489b1150a0f8c2628055003a0c0c18a8211145608ec4c0803f14e60f8c09d84c519fe1aac31181870376293c65c812f142d08ee5158139118e007401a89fb01de062e0c5865f19a233fa014c055003a0c0c18a821108be113401489c907e62afc11d8997006e35d452188310ace2bac1e186ad15f5159e1ef8832898f32644f6423b8052015455f801d139208ec52182ad807a0a060988a0a84770714261865f05c60a0457d823b15ae01240384281838a130c32f82e3171601c42b589ed008e2c2c3ca823d14cd08ee0e284c30cbe33441718b8b178627b41568aea8053015418183150422117c226856700520a040f589d107e61e64263823b0786377a3ccc44d08be0fcc14081eb081a1e644914a3980fe02724e8c0550ace00a4181831504220a0464c89751472261a263c1eb1b690a0622f844d12e600dc01a83f31aea15c44e28281098e1e64226845b084624a2263c4eb0786353a140c9a513560c0c226831108b627441558429050100a60148d910052131c4de8cc90ae62702263c0290ace01542b889c509d62efc00e804900e218bc6508ccf1bc626ac2638dda9bc700f44dc89a5098a113a5dfc9c5038a2efc4d54ddb9aea33e44d5402986060c5410880291bb5378664c89e89bb7117c22683f31bc232646ed4de19472377e2b88aba9bb707ac6da89de805300a422f844d07e207ac1818315042208ee3cc8832805308ec0e284c70052197c171856700aa007409f813b19920b245c58049008e374e4f08dd314b5375e09c80ef118d28566868070847728540f5806d06060c54108823b1b62204a11dc23b0acd375609f813b1ba708f406b4a158ace13ac5df8a1494730f8c51c4a15945e2dc40978a149b7f0c4422d8bdb032a146a48fc0cf04890a06140891e8cff333c33f4db587c620ca2b3c3150616159c670cc9904891e3e1658d468edb04e409d816d892a05b238ac9a5025626a22b3c303062a08443b685671aea117c22689cd148e0fcc56183e311e2071c0dc87148f1b035c4f8476d80aa0c0c18a821108be113401b83f30ace2b0c4e6899907c607ac47881bf03961c565358ce115fd0156181831504221dac02a8303062a084409e830b027e1e3c6df876d048205f400d8d750e291db66ba813f02761e343b68b0b043a03344f6476d8f1a04fc09d80d7027a04fc3cd817d0eda006a6bacdb51aea27226dfc45f089a0fca6dac1e703d6290a3cdc79b043a0864535479b88be1154226845b13b2086c4f84795827e04ec06b478f86060c54108845f089a2a143ca89b080ab0c0c18a821108be113402a8a8513621e3c3cac3f3145607bc3ca83e314e91e3e4d88a8508be04f4226813f02f6006c1f98a7507c61cda3b5c13d027e1e6a02ac05506060c54108878f027a04fc3b581e903d626ac0bd8db5003535be1fc8d6e9b6b326425a84af19ef0c541858cf69b673464038479b832e05ec253801a8ed70c0c18a82110f1e0154226845f07e632643b5479786960dd23cac13d027e1e543cb801a8f331e641f083dd13711e664e083e3156d1dae18a813d061604fc09d823f0f1a1db400d87990ed636cc3ca476d82761e6c3cb876d1b6702fc4ef83e3134536c66d881b9038a25f26d8ca27037e25ea6c0cd81038e07045134d81947e06e45314d798ab61e8e64c823e80ab04f409f89c900aa006c0bd8a4303ce0c0c18a82110e210156181831504221e3c53389c9027e04ec1cf8abf15ae00ac27480551af2290c0f384cd037233e43d1865a9af3129c0cb47a38abe373c0d18d7913d91e3e09e813f02fa006c253878f13921e8c0cb8a428f47079c38a478f889a117c1f9878f03d21e5c6c087a31b2315c44e247a3889a117c1f981e90f2e0c0c29187a319d617ba6c0c4a707c615c46808aba8f1f129c3c781eb0e291e3e0cb89aa8f1b04f409f878f0f1a006a6bac1e9135535be64c89a2832b0a6c0ca4d6d8132051a6b3c4d50841359608e84369ac7177428a84609aa7045408d801a9aa3104c211459b8b2a166c25d4d4d879e0f1c2778cac9a870ecc1e24d3381520542690c45708a210da68bc51107b10c260448460848f0c841268d168487091c18482429a2f074c0fa457b84b6149c203857a992b164419785250bc21bb437786870cea3252681c59112c5039e20d80e699ab152c666c359090617e2660c327030a0a1a33ec4d7032d100605f82270cfa10025cfc0e9173d32fe23185e48b0b0a742d143a38b0a0e8a65cc2cb00ca32d2657c587052532a605d8cc0994b135c0ca4c9584b206140f9828385f20a0a649c54b0be931be0ca8c6789b2135c2f7452988c614a21f3c3d307cd15ee1a6854908fe15ea62bc4870c01311e28e85ee988b)))) (q (q (ReplayFast.packedGroup 6 0x5ec09c83a711e223143c1801b007a063450180ef11f90e9e0df88fb14b50df62c2801f00aa01241be86af0d621ad465086370d2218cc51c8071037e10241fb83a71586232c4ef437d8136161402a80b3007e10c41be8028919706d452b437d8092007c1be88cb1b2a251c5da83af1b12295a4a3c3f707f2069c3c6c45f062a1154185844d08b604fc09d82410f19232e1c480490d5618cc03881bf1b2a241a1bec049003e0df40df8a5311961a9c31c8a3913ba06d42b68aaa91970e9c549437d952601c41be862e8b0b007c02a809b005202cc01f8431099e117c22681e303ce232c317862d194233f42c283ed17da15b45618aab0876065458d458588be1154226845b1a5e28bc024858517b635a45264585944e2fd42c2493f993227c2465c055013602cc01f843111960124023804514b6286c5b88a969197007c465807091f72a5c5b88389143604ac50148cb84b201523e1ca4715560e24507443188be04f4226813f027627144c98ae715a6007c02484311196079c51f817b07da0f2455d87c3003600f4504837d0c5e01c40df812b14c61e3c55148cb938a264c5738ad30862117c09e8139089a04fc47d8a3f02f60fb41e488cb12461f0c00d803d031a2824077894891f710c4024801f038a01c4317863714723782218c3df157500fe02a80b3013610c45738993138a04fc09e839f007e05f400d801d15761e6451f803d141223d464f8aa291eb04ac50f479991f62a3a218c03f09fa231a171c20b0a7d00fe49f809b0862263c4b9839f08be04f4226845b027e0b8c0bd801b07da261c01e83df007d0b8e01482e311ea143c04d84cf08be0c54181844d04161e6247ac93f086225f404d8055062a0c2c12089990436263c4b9845f089a0fb44c383df11e924fe218897d0136263c4b982e30052015422f83150616113422d8db1130a0e241f6898708460f7c0d382411332086c49f443185c6015421881bf1b62294c1c48906886301541718029086226bc0238cc900e218b42af82c7034e273247cc56d156d10c602a809b05c600a40d3801f073e04f409f88f902f6006c01e8947008e01c4317862d1942157c1638aef1586283c1ef8430928f23e409f813d073e05ec00d803d120f04c44fc48f9803e23e452f8a57144e130c47dcc9d178523e600f804700e218bc3168ccf0abe0b1c52384c3158523de52f8a57144e0f7c0f3892285c7026c0598055138a264c5738a631576011c0df801f07be01c4317862d1942157c67f84970d86068c48389e8813702cc02a84c90136271457f8993003e23dc47c82e314c606fc023865f9b660b1a171c39f027a04fc0be801b007a2aec51f81c50986197c1718b8b1bc123e6059809b132604c450448f78166026c264831506162b4c67088f68f1f1e3c50f48f78166026c2648aff138a015409f813b0756035c4f4409b8992015401483150606133c04d820b11ee140c4cc8315061613c427784ed0d5a25f4120803d04361154226845b0866108c4a348f780aa326418a84c906160914664845f08aa113422d88f909b613c427784ed0f36353c30081bf160623ec47b854913e123e602a8c99062a13241858245027e04f4181809b041605ec01484cf089a116c28281b30f36343c00d803d0846353c0df88f89a9f26bc5358a5b07562762687c79b0efa1ea40df8a6b14b60ff44ec4505877a14123cac2410f29332600f80251371026e26483150616338426480291992343c26780550f2a026c3cd88449a1f117c6538139027605aa664c029099e372429e4c0d838a28ba581c043159736cc36144c98052069c2644ac78046007c4d54a8f838a130a264c029151e02cc02a89c513262aec00f8ac7099228fc26184cd0cbe0b8c1648b8b008e27a46ea8a628993264c56384c909b613d427b8c0d14c601c43168c99197113262878acb0992010c6ea89e88993135c6cf83db0a1e14ec5638abb00e218bc6508cff099217a45814cb98abe1b0c4f44ac78a1e06fc0e28a63147e2a8c0be84f709ae1dac6df800b09752a3e01480b300aa0c54181820b158e2a3c4e28cb9037e298c55184f7171a04bc50f4cb9803e049c09f813d02f6113422d8b0716da2b4c1cf801b007a108c40f4b6d8092343c6ce4adf89d6155a547c4eb00520c0c18a8a8f04152b2e18a830b1af12b1e059802906060c54105899309d62a3e26b850293eb15ac561499d8ad62b6a483c2170f29161664c89d4859f0fe416743ab80fe0ff45b6412789e6372a059c0b3024d0b3e64c89de824f00a42e785cd024d0b161678120824f113422d8a93158e049c56540b380aa00a42e785cd058a072c05942c5889a116c4c2899d1342049e26a89070b0217a42c28422816700a402a85cd0b9e009416283ab0d4633f42b58a8f0166049c4fa8cb915bd049e09384f509f22c7a547c05500520b142b585cd0b9e113422d84db09be13845478421024e32e622a845b15b62b8c52d85fb0b021b62547c029024e2a3a162c02509820b124fac0491bb9049e22a845b027e32b465c8a71086e2c7c4e98127171627d265cc3bb1b962f7e0978a22875700941d54bbf8a1e346a547cae3120e2b7a02ac05514e5274624a816a80ab0154540813d0276274409082cf0b9a2a3a4e8ca1713a22efc5e5c13d0272113422d810117be03fa4e8ca1713a200d45dfc12d13f5) (q (ReplayFast.packedGroup 6 0x2fd456b80670241126e11284e507f61bda075ca6702ea007c021807f01760c5409c830b0f2a06ec5538a430712134c505849b0342031431f8d01049223243d380ea834308940d0449b87f606866808b0a822305d431e855f03460684060849b0222185a31ac3f90c691ea60de8a428f4b120c0ac479594ce070c57d476b80ae326239bca7d15de0b1c52f471588ce0cc42f246b397421a4662983748d0316141fd83f915b5199e0348ba28ccb119c2f246358fd620d404c88988b0b117c22a844d08b627944f883f713c1159e09c813b02d110962128a4f0396298a212c1bf03862a020d6c13b0fee117c18a84550616113422d8245103a205405f89db13ca27c43cd83f700d227820c3c4831872313c677416d807e000c4c081ad12ea01840b68303062a10941088567132e25cc0f58063131625f402f897902762344103897b030e196c2af810f17c5159e1038db0884b05b401f81ad12ea018c030805f099e25f44c083150616069c4cc82410436365c212416d807e06b44ba897302da085c264416d92ea26040b68992884b25e44be845506160c4422d89a105ca10f4158893482db01844be81c10082018c4c584e9034619943408571132e000c09c813b084a097c2ba836f02da263a264c13b01a506b64c0803f062a0c2c05d81ad131601a411f8567132615c426489968acf260401f81ad131601a4033830b01760c5411f897d043226144bc897300060c0c2c284250ace082c1c4812d12ed159e10385668b0b260401f81ad131601a44be8219061602ec18a823f12e6000c1818211132e081c0f585679b6223b2264c56b133210c627a8d98884b078c2b341ad807e10944be806508aa116c1d6843512e6260418a8303027606b410b821d133210c4108899703d6235c05f892c886313dc6cc41ad807e10944be806512f2115422d83ad086a10c40d481ad12e6260418a8303027608444cb81eb1242043c46b41ad862a02ec1858245007e01944b989810082000c0d684c90acf079c33e897a8993115422d83ad086a249c2648bed079506b618a80bb06160914287803f035a25cc02080110006004c181831108b6078c10584d71a36066426485390b36372c28d44c987b6261c0158a390c6a18e467e86a71b123772218c03f00ca115422d83ad086a2132212c0bb130200fc00183150616113422d819d043208fc2188db10382264c4c284d30712066414d8425109510c605d803f033a0c2c18a823f130213a44b9807f0082373c6e2866707fa1acc4cc8d691b1a2682204c12f1351026e09e813900422b1c5f389a480ab04e409d8054807f00fc09c813b13a101561c98168807f00a42048431007e069c573403f807e026c2188055153a2f6c03d8af70b922bca02ac4311382015422f844d07da0c541818139041601440e382ce886301542ba80290136117c226803f02fa0fb420481a7036a01542188315027a0c0c09f8abb07be13241cf801b006e082c51f81e7106513264f48ad307f22262218c409005210c40d389c4886315d402a4409899201542048aef0ad62b9a204c03f01360c54185813f0276102401b86ad0861102602a803f0992102422f844d07da0c54181820b0d22159c47c8ac28813078c38a858508111c5601b876a8d2315d44e245858b0a27142b489cc8b0b079c2b68a468993026c18a830b027e04ec2788431923e06ca204c9c103ce014204dcc9901350e9e22f8455089a116c4de81e71a5d031e513821913a902ce2878d8281370154063831501360c0c059820b007e117c09c8455089a116c1f682cf1b0210241e083a714b510266c0845f08aa113422d8cc711ee0e9e0dc8d2e818f0c2c18a823f016601544d789a3135606e410c88148137026c02a83150616326411f80c7135e268c1fc8d14818f0c2c18a8c99047e117c18180b30416026c02a844d07da0e9c06381e70acd031e51380c713aa13a41fc807f043237021d3ca3313be295c0f383f90432246a1bec88b0fce026441842cf8fb6206c04c881281af0c5418587948167026c01f80550052117c18a813d0616113409f817b006e0fb4356801b0166326411f80d7059e36643cd42cf8f4a1ea41ef83f913bd035e4d789a307f208643d440b3873e26f439b8ab28137326452f89c1007e015418a813d06060c2c09f823f13ca086438d8717003600dc105805103ce20a201fc055062a0c2c09f813b013600fc1678acf09922bbc059824114be035c10d89e507fa2122059c055013602cc01f843109e2231a167c3a719920df401f8409059e0f7c6b789bc859f0b3c5594409874e00fc20489bd00aa026c01480b30862161426d84e309ce27346e589d28b0b34440df81c5135e26ac4da838916e21c52204c0550166026c01f843106fa0f7c01480550ada069c56143a786fa25cc1ef898686fb00a402a80b3013600fc218837d034e15b44cc437d80aa026c01480b3007e10c4267837d137a0e9c0df8d93135d0e9e0248cc9137201c43178ca119fe125c6b78d1086fb0154059809b007e10c4014845f062a0c0c226801f06fa060c0e2879904160fb45598bed17662b0a1bec58500aa026c059803f086200a422f831506061154226845b06fa082c69783a71b6230345b88bdb087a33ec49543a79766291c67d8bec86fb161402a809b016600fc218845f089a0fb41be813f027a) (ReplayFast.packedGroup 6 0xa061c8860c81d70ea41508d95009a03ac0dd8a6d0b9629c2075ca4d0b962922026c3a9032a15146ca8201009a000c18a830b193203aa0cac1a71b2a0a842678281163e080455581950b962c6a150c4cf1b260154150897912fa133c22a830b0622116c6cb843705ca268415881a7133218044ab854912a90a8602a82a1059e0ab401e804c859f133c09e845508b604ec6cb8bcb0006048c6d38432858b019c21942a1889a116c21182a1099e35cc28142a180aa133c6cb8d23134101be014806f00aa0b141508984858b0154026803d130a04c44fe42ad855a2612140ca6b0376291a0d7c281035e264a156ca53037628ba150caa3039228ba140c28114c606ec51f42818386072451341af92fa06f44bd40cd89ae08240cb405580aa016409c813b17e60b1401f405580aa0a0401a80cd05020b3c0d78079027204f401a810100aa113422d83c30782108415081a708aa0c54185824108b610d409d80d3055a0362167c13902760b161ca8168855b29cc0dc8a528503015450c812d13f903365518055019a06bc53981c114a506be02d81ae819b01540668a2f037a35fc52941e587d234aa0d7cdb9007d033601b804c818704f409f84b5096e006a037c13902763552029c4f30ab50136100867c805303340378aeb0052265c1df8ad707862bec26f813d027601343518cfd00a617345108b1500b20b14553404d957e06bc52184cd00623762014c0c3019a01b401483cb15ae2afc0d78a43099a00c4026851716da299c16c8b14809b06bc52181bb14ce2dc45534029957e06bc52184cd006203340378aeb027204ec1de8afb039204c4505812f14422a9c0b48067009a0e3c01441af835e00dc1568996835f06bc57d81e507122a9a0f2c0cd035e2bec0378aeb07860a020d7c1af03ca265c03d8aa6854304f409c82a101fd07960bd813d027e079456b839f0036019c06141e5819a01b427f83ad0795044610b8110835f173c58741118abe068a076c1110c59033655f80ed035e2a140f2805b00ca265c51082cf0396071457d80cd14850b3e07681e500b6265c01281af150a01a456b804100060c541818139027e01c43178ca1199e0b3c24b84df19fe2bec1ed858b1486083467c80b71ae90b3e07681e500d22b5c02d8997004a0104038862d19fa01940298a2083cb06bc07681e5132e009417f8a8514ce265c1678ad685ff06bc5428a6701da0c54185806313da08fc10c8844859f06fc02084e9025e288402f8acb13d9079653381af150a03b418a84550616116c02b805d00b227b411f8435043224ea076c1e51392142457d8abf059e32644f6807f098200ac1cb844d08be0fcc18a830302720bfc4cb837d0fce1ca4109803d031a282c42c80ed1bb2010c67642ff859e113422f81e507e6272418a83030272116c01a80370846084c466895901322492167c13d027e1caa0f2c50915f6079456b8bef161601bc575856b154e2a141c7876c84cb198c67c41e58a122bec55f84c1027204fc0f282ff07b60b3c05781e303fe290c0188b8f0d56188c67c81c904c90bfe09c813f01620b3e019803905030a044cb41e5845a2afc1ed8a850a122bec0f282659b6e265a0f2c4c1039600940f28cfe845b0c541818139027e02c405a803b041907960128049142903ae124826480fb04f409f817d00d2006a037c07d00de27242028315060603ac0d7c1390276355455341a1899a00c4085c65d19f103ae106845f027211341f580b4819b2a9c1c4812b141501f603789c900761014226845f07d634aa037c09300fa27b403780cd14cd01be0758997033a01bc03e89ed02161e5455383891416068402f812b1441068603e84c68217101422f844d01260fc45a48abe80df03ac4cb801f00fa25bc0998a4302162bec0e481a114ce011c2b4807103ca01ba0d0c07d13da024c066c13f02760184014822d0199042e5218abf01d6265c00f807d13da1e645e18a850d5628f43198a67008e06ec03840eb80fa1dac4f6407d880a117c226809307e204f409f807f00fa265c0758a6702160fec1fc8b0b15ae0e7c27a805d19862afc1e0802b07be2bec4a886a70c7202740f181a10e66006a0d0c139006e1ea4167410b880a117c226809307e22afc1ef889881d701f44cb840508be113404983f100b600a455f8d7707be2c2c1fd889880fb101422f844d01260fc418a8303027203ac03e803f042201a431a8ad680fb01f455340c3825e288203ec07f01d6068400f845508b6126c03e8b0b0186327c03484fd17b610dc65640c387f6010c56b8dc70dba085c3588d8f1a92030c0858a2100ca0b2c0d7410b88aa116c084810b087a1f2c30d407d808602ec22a845b027613dc1178b8d0cce363c510843d15ae01f41fc8d690d6a23ac3e5810b0c41068602180bb0d5e0684585822f0cce363c56b8d6900f90686357863f00860fec06282170cce1b7456b40eb803e010c03f8a6702ea03ac51082ff0f2a06ec5538a430712134c50581a101b6126c30d863f1a0203141fd8b0a89370e5c55f42ff9716346403f804314ce126c58580eb1442007c5c5862f0c5a328467e811117ea2b5c30b82ff097a2bea30bc217055e0ac46af802c897b13d42818abf097a34a2075ca67003e010c0758b8b0c5e18b465086f70abe069415786168def125c6948abe8c2f18b467e813d0276))) (q (q (ReplayFast.packedGroup 6 0x7453580d709c60b3c4ec41f780a6000c022804d0052067402381f701ae1e6c1c0862d0abe0b1c0d184e915b50e0600e807083ef000c01f80090016133c099c50f09d603ae25d806b80d6372c1de406f808e0674038862d0abe33f4163873717ea2b6a029c003007e0114029804709de00ec01c801d00520134099806f13ee01c40d0862f0c5a078c650855f171e0b1c1ed8bed141d01be023801d009a01c4317862d1942157c163844f007601340148497099a068c52382170012002c267850f097601bc035c539015614ea029c13100a5015622d80030052115402a4053808a000c01f8053005200e422a845b13fa01565b881a701d610dc6554053800600fc01c8906808b013402a8a81157600940228a6303ee2b4c02984e9008e01c40768cb90c59014e02a804514c6011c029802900d6033451f41f780aa0114531804700a62a0455d8025009a00a409c813f03ee000c031806b13d201c451f862f0c5a0824650855f016e373c16fc3db1b1107de1cf805500a604f409f81f7147e08a60bd803b003507de022805514c601340238abb004a01c43178ca1099a3762022c05500a604ec114839f00fa07dc55180450f1d07de02a8053157608a41cf807d007628fc26681f6845300a409c813f15a608a451f8209007602ba114cabb099a01240fbc025009a0b7a035cabb099a00940268139027e01c40d0862f03c6328411480b680ab014c014806b00a904ce0988a0080ab04cc02a8053009a00a41c081f70006010403181e514fa0ea452f41f7870201541d381f6875327946d986c4874f00a418a830b0f4610c20fbc3810266014c02681f714fa088c01c823a8447079401441f799321e6c111804300e218b42af83f503ed088e2b582228703014c02a839f00fa00e427e8029026227ec2b58a0f0b9a372c509422388be1154226845b127d04ce2ba80530266088c001804d14ea258417f838113b50bfe09d8d26844704cc1118055073e01341d382ff00e10e9e3178ca10aea0ea217fc13d027e0104386801a844734ac029413380a600a4035c02500460334519405580a60154099806b003a00942ba82ff005101ae036804d005204e409f83a70aea02c40f280af0446078c10486ab00d61a92111c3db19e6088a1e5c209015d0e9e014804d00060e9c1e583db07e63284679857504450e9e01d8003009a117c22a844d08b6078c1f98ccf0d760e9c69743f387e618bc03843f3827e04ec02480470086374a1e5c139016904ce0268a79009204cc038862f194225846ec8a7487530f6c6798a7480d7188c35d405580aa01ac4ce83a7809a01241d3439183c602da17fcd2b04470fa455b406b804a27d202ac055009a01ac09982fe80d7018464c4055809a0c54185824100aa011c0358a7915121b2c26489da8267009453a4111841202da076c003193101ae02a8047062a0c2c120805301260134099856b12e201ac001801d007601c452382230f1901ae01481e50ad62b6c026845f08aa113422d813b15de2f1406989f080ab03b45274053807e01ac030805300aa07dc5274055809a00fc035806100a601540888cc909c200fc020804d00e218b42af83f50722086c53c854d1a210e4601f805f17bd044601f8041150227145318aff003e197a029c06b0052143c01f805f00c20154020804d02220e444de8a5b1436007c038862d0abe0fd46ab821700a62b8a1c8c04d007e010402a806b00c2017c014850f02221024026801f074d044656989c514c6287c00f84e90c6201c4583862d0222014a035c055072201ac1d48ad280df01bc1dec31108b617a428d43a993c229e402689bd00522e2c316855f19ca296c3178637003e01fc26b803f0022000c009831108b60ef44ce406b875201aa1dec50f09ee346c2ab8199032e078c04e83db0a72166c2fd851a8753332401f84df00820134682406b807e01040268a81138a27a400f80710c5a157c0358a1f00ca298c27486c280d72a044f489c5007e01540368109075201aa1d5c21700df143c03743a987562bfc27b80410052007c02680710c5a33f46b48dcb160d0e4602a803f0082013456380710c5e18b46678cfd07220ea45408a3f138a0b2424b8ddc875300fc020804d158e0e9e038862d19fa137c6ee439195a629e41d386bb146d0df64ea86dd148d0bfe53c89db15022a2426e82cf87fa3442158c4e5058e068c11289da83ef298c076c56b14d5026e4f28a1d1382297c04d801f00fe0864076409b80e22e2c04d406f8bf6156202ac06f136200fc03189db00d2293c020804d03ee0154544406f807e0c2c031831500d208fc02680550f36205202ac30b007e018c18a8069047e10c4014404d805201340378055059e135c066803f00060ab40cc8299084a019415881cb11ea2822158c06f00aa109416780cd007e019415842cf859e2a040e48a2a859f072c0e28a3e80ab01bc02a816d1302264c06681c712f50ac60378a171502072451584d7019a00fc001891d025627ea156caa3039629ca037c3a900dd06566a78a4e80df368418584f108aa13ac300806f019a01540b6819509de14241c98613054312541e3419594a606fc53940cd80760332037c0551b2a01ba075c3150616363c5f48bda80df36c45278a2b03762602026c02900aa1154185806f1b2a0ea40ca85450c02013415680eb0bd2) (ReplayFast.packedGroup 6 0x1bcc31582f283ef115c1f541f1867603ec056815083cb148c65f41d582920fba0d6c20f0426075c13441a386ae30fa0cac48316c905b61948b42826705dc0ea40b7865a02da03ec48300f90136198804c822300c45c740eb805e10ea06cc4d30331035e1928c5c818f173461d4029852200a2061c3590ca23134241807d02ae16ac084843681830a0c0f840b788ca35b204dc0f902a101f61ac85f680df0cc423386470dd205145cf869e80d7095436f405586a63222029c241048a02145bb404d88ce051a021c36d1a95010615d82f5057100a606f82be8043011c1fa401f827a04fc114401d89ea155a009c029062a0c2c009801f130201044ba801d131e010c029898b09de01544be823f043201340108938809b0fec6cc89988043004c00f805313160c2c020831500aa08fc4c0897512fa0864035804d00420ed44a2402186160c5411f802080d726044ba897d04320c2c18a823f02da113422d80390846250a02ac013003e010c029898b073e01f402a898480a7007c009801d131e01044ba804d07f20eb41e389028087007c009801d131e026c4c0401d8026007c00e816c8083004c00f816d0052010c00181e50026007c02180631316017c4bc806112fa13a40208981009a00a44c786a91bba18c44cc86b5134219a427983ab05d9010e009801f05fe05b200fc06f009a04f409f80b7003e05f4387801a803f02dc01f813b1a4e02dc01f806f00520654021813f062a04f4185823f003e031c38b871b0035007e026801f005201bc05b803f03ca065469583db027e04e405781e3008601ac02283c100a62aea05bc04d08aa116c02e8059086a208200fc01f007e017422a845b00b210d4448401f80de00a422a845b03ca065400f86ad00ba016c02b8059086a0364035c13f027202bc0f18d2b07b600a40ca804d00860114035401f80de007c03a4045899a011200fc06f1a5600a409f8139015e14bc0ca81e500ba016c02b8cf7003e010a04dc575132501be0018033007d01ae5598ab714ae2f144ef40538aea2ada022c03101d5010e5158a75006204ca00ec98700520fa4026813903ca02d400e803b03c61cc44bd401f809a007c22f8455089a116c5358aef15b62f144f8401f8f360c541858241003d008609e813f0ef61df400d401f8276034c42486810b0a0ff4567401380520114267801f002613bc282401380520114029801f0222008403584cf009a2acc111803f0026004402080710c5e18b4650855f0086018452d82c715b6143c27585570976156c11d82170a720b7c0d14043804200a40228053003e2acc11189bd00d60444026803f008201c4317862d0c7a157c1cb8315061627840d3807f15b60914158821d14b6030403287790dc2286a00fc02100a60134014813b003e01bc0668a371566026c02080431a4e278204dc02300e218bc6508139027e068406b8b8e80df007c04d82ff073e014c03e806f008e010c4ec406f86160e7c029807d062a08fc035813f027a026c00d817b0186007c02284ef009a156c037409b803e0114014839f00a601f4035804d062a0c2c0208063047e026c066806e813713bc6cc406f80de15b455b8737004a36ca037c139027e291c5618023034201c40f1862f016e32845db401f81360134029806b004200fc0378cfb008200440098029008a133c4de801f00e218b42af81ad00c2296c1638adb0a1e13ac16441ad862a0c2c4f081a715b61a041228b46813700fc0228063007e013401481a7035901be0208013159e01f4033806301362a72010c04500de007c01081f7158e26941c489b483ef01bc011802503ee28ca164c5570a7208ec25d41f78052014c0cac139027e0f2a088c023004a04e409f8cc914660fa4088406f80a600a40ca81e50592065402483ad00d6014c026802900de03340fb80710c5a33f41be82cf0b0a1a0436e8aee859f012402680710c5e328409c813f1a220b3c27181e3016e0f6c5c78ac283ef04ec0308d2680df0c54185813b0482034c0fb83ad1a221614340806f14bd0b260ca8029008a133c026850f09d60b2429c853b07b60fa40f18209070200a41f484eb0a1e0124026855b042e0e4411e81a1156e277c1fc881c872301340248071034218b452b855f05d90e06024806d0d4a28cc038862f0c5a32842af8cff092e34441fc855b13aa085c11e82ed144d0b26014819500a604e409f80b10a6e02ba11dc5fb077906560148045034e012402680710c5a157c317803f073201ac022845f08aa113422d823b032a01941c08497093a138c4e689f114460b2403f861b01b61f0a1c0c0491a0908ee02480710c5a33f401f80611bba07de27184e914d506561d681950f360bb2099c04d005204e409f80b1015e0f6c0f1820914561334075ccff193a33e2035c05300d5035e1ed839080d729cc5e5823a80a701140148d9500a601ac53c8003007e0074022804d0052293c06b8a8913ae0bfc4ed40d789de000c01f80090016133c28780ea80d7000c01f80530012002c0148045099e01340248d950266293c54480d70d96276a029c003008a0c54185805309e201ac0fb824503650b3e317862d199e33f41d7849709c633e452341f780060bfc01f406b808a014c2788003007e002c01484cf0a1e01ac68d405383ee014c001803f0012002c0148045099e0134099800314b6)) (q (ReplayFast.packedGroup 6 0x27661a583768b2f165c5e644c98992309a4bac3670b6e25d24eac05d16e5274e15c8600939b00dc51d49c98bb209c45dc41c9939227340de81c91665273659681c3175d27265e78c0503762cea4e2c30f06020aaa362cbfd0d8a2cd233ec05f00c219f24e0c65119dd26f619e8139079731fc1e5831a8cc705ec0c0866293730c9461e4663897212a433149ab966a25e60988b908d130c84192883c82ab0d5409b81548ccb02dc63883f28cb304ec4d5815e8c630cc432386e9009a1994049897885671964318421f8346321c0f241558ca21a241d28155043e0aca4dac4130185179664385e4936332bc18d499386a2264a369c4cf0da526be26c85a293570c6c16ac2d513551c3e002870e935703842c3827c85f30d0417c409b88ea0d04053809a9353019465b49a5891a356a4c7c525131d268e18f82849343149406b4443807a082a110cc4d0baa110c110499d864a17924ccc4f91a0d265e31885af132719543468632931f16442f0463384de18ca4c5c0a702a1261e369850f0ab126161a1831a9303135c29c497d811a0f62068c015001e03424bdc4a30b4525e628e820e8c9319240b649778b12106c13e44e984c20d7419a84e8919b0d64466497584f20b7240ac34d1029107620e851a92e712c425b855692e30c7c4ac496f86560792141c3310505258636f816c8ab312842ac4945928a1a5a4acc34d06e917462b185d092af16042e2461786ce185a4aac4ef09751c3e00180d084730d943874237861e08da045c239011524ee49d8934929306a411f494785a208fa06cc1d718fa083401d80d8928b19443d244e983ae249c37c865309d124fe2688503095a168a49dc64f0de631d249cc63b026524d6233816c924f0cc423386470dd2249a274c35909d10ade13786f90df61a143468285025a0ada496c03501fd24ae25085a2924f013464585e492430d4c5ec491f8c8e051248ec09307dd246e003800f00e5179e23383310bce0132483c03b16e9240e0e381c5167523f601d8039054523ee1a68bd88aa70c840f942bb8aa60aea47cc4f70aad23de0018100874f0cfc1d385ee91eb0a9c01e82a491e3120c1ac815691db0cfc2ce84730bdd01de01980768f4b0d643d248eb81fa32c246bcc4d187123462568502919b0dd4629863091970ecc1e648c983ba028c04848c581262312463c58d17111a561a6847f06ea0dec34a48c581d20542414c4131961046608c8c449037135429d4815850617e211bc5fb046d204e0bf817d04811f2e24586008f8730545dd81ef16a91ea6666835909062d823d3c1c916691e8e02b8d268f37135c29d47998bba362a11bc23705b908d611a8d3c8f2b104c3c7c47108411e3626785030efb12ac29d477b8232044c00d4779818e30ca185c5db06151db6122823f09ee36120fcc47119a5022e04581f88ed736e4019800d015d11e62c7861881ef11e419e80f68e6f370c6dc81508e63106c23043f386420dda111c27104450e9e15284d707e50c261d3831a83eb0c240fa472b869a0dda110c34f189a1a2411083a48e371b3434f422786ae152c113470f891a04740af46f789f217122f3c64f0bcd1b8622c844b0845192e275864a8dbf31c41ba46c38d862f045ee8b368d871b0c0e181c917591b2e23f8b168d93015c02d823e851f0c3c147820c8d8b070c609458b869e162a334c33b051219a2361cb2b037a2cc225ac4af096a155a35acdc3006a003c08046b189ee156231fc4ed0c7e1712356c1cb037e3012352c33118c113fe1ac848309fe3332156c2ad13091a065d38b3902562e4a31ec3590c7919f613882da86f3024c1bc44bd8662119c25e45e78de6179a263c46706620c3c10684c7041519a60fd831a8cc7168415244c78a3a131a32fc0590241197668085030c9713b430041958b5e06520f8c47503e10f0e1e185088c7f1294281437986f2013231ec1d7047e142c05d85450f4a313c66642b586d60ad231bcd47197518d61b48c628c67043c15b42c988ea0b22318c48319dd188623183e10bc9186e1a38374875303a41d441fd891e0db40fe46178b7e1802221c4430bed162e2d78c92844308842fa45558aaa33a215ac5550aa60f02123c247064219cc15a458589ae0aaa218c51d0bd207cc0c182a483fb10c40fe82ce8aa317a4154451788fe1542141c2830e0114161da843889ff313c0ab44e9999a32a43d244c987c6307a263c093097b1794646804c875f17740ed831a85f302b41d742b58d320dda110c2f904420ad224ec13d04e6318a065c467066212740a240c98196032207bc0f71a651276646869e861319d4325414f829e02b418441b380ca06ca24dc0f101ee006a24bc48119dd113e19d830f051a082a218c1b70d9201840214425894236f20fec1fd0d9201940af4409861e0c0415240c98192006a1fac2750a350fce15282a7007a065a1e5c27300350f0619d8c6318fe09d425d43bd88e207dc21043af88f205421d5c0cd05550ea62c682aa857316f415c43a787aa0f5c0f0439198fe2d4c18d43818076081a1bec0611b090c2e13a831a85ff1a4467742ed879e0f1402e8cac85bf075c19d801318d6082a167c48f06da1802164c0fb02a10aee2aa84ba857316dc25d42b1882a1082148c1db083d0a0e315837484770d2c0ac42298aa6107a111c3650635087601d8b4c8433) (ReplayFast.packedGroup 6 0x18e453081c313222a8401b85b113ce01fc04f81411976057c6aa407b8bba17641038a7f04022bb42b18af1045e29840e1807a840f072c03dc99100f62a82005ca17147e134c52184d3070e16b40178a170bba0c5c2ed830d089611640bd8aed0d522bc400584bb09e2298410389c3070207fc53f8241043606fc4c88aa10b6201ec1c489e708520ff44a14207898a27fc3518cfd0db5002e1c38a1715da1aa457885ad09a628fc2ec800b043a270c1f187c90a921f12005c00b040e0e1c50b8aed0d522bc428684e30b5a13141cc8317060a112c2eb845904222a841c48907140e10a457a80eb0fa61c0c52446a98bba13ac1fbc5d90aad0e1e2ee85d9070e2b7c1c385ad142e28fc4db83f715fa1aa42b98a828d5326dc57e85d90d5208cc06a46a98d62299426285d913d6323c5fa821d0d5e271c65089fe87ef0fdc50b8a3f136e175c2ec856f05022aa21fbc38707ee0fe62ee8317061a17642ab80d509ee08fa1fbc02f036a0fdc52881cb0b6225fa1fbc02f038607042d88982870f0fdc50b85ad147e26dc58686a916020e1c2b98a8a870f134c4db8b0d07ba1314182844b0bae08744e7802b13fe1a9c31c838713360fe44f98aad07120544508812b144a056c6aa43f987f201fc4b5852501390e1e269821d139e1174229844b08b20e1c0f185b1147227c2354c3f7142e28fc4db856f16190fde50b85ad147e0fdc2b289b70ad22bf21fbc3f70bba176c0bd84d30d5212ec3e283dd07be17742eb8539139615b410e8a868d53134c1fb85dd0bae13c429c856514d22ed435786a9194208746b589ca8d5315b454345ad942e28fc2ee85d70d522af426985ad0d522af450b8ab90bba17642b28adf15891aa60178a3d159a2a543548a531312070c52c42018bba175c26b82010a811aa603d8a2e8b6300dc36345ad8a722b02017ca17005e28fc2ee85d70b5a260456045ad942e00bc55c85ad0ade2af22d6c02f142e28fc2ee85db0bae05ec26985ad159a13b425d87890a461e0a2d6ca17005e134c55c8a3f075a16b41f089bb043a15cc53b45ad8b56114c22c8433121d00be50b8a3f073217742ed85d70bb205ec3c2802f0d5213142d884d30dc20f7448887830f02244c67f84bb0d46136c27584ed0aca147c59085ad0c311b863548785142e28fc370890585362a82370c0e90896175c22c86e08b631aa43c280e9142e28fc22585d708b216c426c86e18852245c291890c8b631aa42628785005e285c51f83990bba176c2eb85d902f61b8457483dd12221e0c3c0891319fe147c25d86a30aca136c2af8b010c32346c2798a65161216c45f146e18d5215bc26f86a9098a285c51f83990bba176c2eb85d902f61b8410e89c30ac60f8c4ff8af112221e0c3c089130d46147c25d861909e616b457c46e18d52285c2b88a7e8d53285c51f85dd0bae1aa44c08aec8d531e1407486e1142e28fc1d689a7120a0f144db86a8934f0f7c4864785889611644d3829f08421e1248dc575150d1e163c2891a9447134c521491b942e0eb41e389048f0b1e1448d89a6825307fc094491b807a246c50b8aa093ff00ac51149b78bba175c4c04785934e285c51f85dd0bae293c1ee83df136e134c29c86a989a617742ed817b139608745438785097613c42758a690d522c324dbc3df07ba27fc4db80cd155127fe50b83ad13fe2412527ca17147e24324ffca4f0791269e50b8a3f140e269c486844b08b210a414d89fe934f0f741ef8a0d019a269a52bc5d70bb2182a523c4d9148d294e2ed85d909f60b342e24a4f806e246e14c891b020929362eb85d90726125430846b18bba1764117c22f0d61292623c86a2942f175c2ec8a16948f176c2eb829f0dc21682521c5dd0bae14e251fc45d08960fb406683ea947b172454a829b159128ee2e48b1c92ab05ec2698954946f173c5574a33804a2faa4f2c5dd0bb60e7c4f24a2f8b9e2b224d7c5cf15c10a6e2ed85d7053626ba2b0c5dd062e0c342ec84f5099608fc2b04a2b99c61b6a4aac5dd0bb60e7c4aa4a27807607fc69a4a2387c633fa3cdc5dd0bae1e6a510c5dd0bb200723cdc2010f35287e2ee85d909ea158250eca8b0ad229fa50dc5dd0bb215ac00e8aac943315ac5864a17892a182a50ac5cd1561284e293852511410a4e1468292941f35ec214415586960c7c137837102aa1a5a4a3c30f128d0ad62ec82b4924f0cd449349d386c6274a0c5c4cd0315241e14d890687e30f541f84a0b808e06fc038449980b61262504c6470d49280e0c28bba8893115c2248420940312145d549fd967a2f440dd8c0691ef003c47b49fb88de05424fcc46918a925166b385390bba36b2409c94505e50fce12d83f28cf30c9412d85250cf20fca20fc52b083d145e29885990bdd107618f83748453077c114435786ae145a13dc27b08390c0e18a80130a3a0c0c10840539026014a060c32701811b7e19186de93ef005408046df8dbe051a4facc8d0a5127b6294882e93d3003400180ae93cb13f425d42d985b210ca4f0c17b13c11b1623d85ee85930cf416445978162063458988fc84e7105c139427584ea165a111c13b04451ab635686c493c305fc106472b864a1caa4efc51d0025277626884d305490af65fd82bc851f0cec14749db867e166c2f746ad8d5a276c0e08b3293b71ab459d427384e632f21c2c4d70709))))) (q (q (q (ReplayFast.packedGroup 6 0x1424272844b08ba0fac2b884f08a172be45298a6089e3002c18b824b060a08342848a4115d207a41ee892289cb2bb42ba8afc89c707ac4d644df80ba36da26ec4130841136e10e836303ae09c4632849d027e0c0c47e801b0cfa25221b0c3610f95136618783010545131610e84d7177d130e10e8975057513061ab8c4f174112d6191861a895f0c8c4ac447986b611e2253c2e719b5127e1ae82610a1511e61738b9c87fb0e541f3c39318250f8e6cd83e3038e06e460243b1862e0ec20dfcbaf177606fc59643e397fa06f4609421d843a1d2a1e1c5e519990efe1a583f28763002c106439f84c2081a1c4c32503c900be0178c24870f101c1e985b2870b101c1f343818a0230c218cc0ff172d0b1e1a2815085330ccc14c429b98e2051214cc27105ce0a9a12fc3250c350876257821d094e140a117c261193508960b3860c843b0e7c397821b892a0f12108c485086908060f382010985081e1ae8d08840319fc12f41ff891611820c5c031031504a609486a4838727d405b419782ee05e430f419384aa33620bac0e90d4905ce19886470dd218840264129991a1c52085c58d01d2032a075c0930979027e2878513048901260248023021501c6130892680db13542f48d40806f2f940b7402f838e3042015c50f0ab214e2012c33118e61c52005c00b004a2554015806d005e10141e78d5c804b00dc0058955005600bc038856f157a2a0c5328025098a0f7410e8cfe80e300dc0058955005601b40178405147e05ec0388abd14ca009426283dd02ea33fc3518aa505362c140948b0101d6139404f4129873e17742ed85d909ea323c25d40eb93d6299418b830d1602092411283fb1279027e55e84c5072e1014031809f1602143430c857f161213e41d8409f8466287a038c0370ade00ba01bc00b12aa0e7c015802f0bba176c0bd803701d62b0457e802507be272c01d809f161a13d425d84d9162204a453481c3008e15d454381ff032601c43178ca1040d04a6075800b013e2c344aa8afd005e01a4372891a813f03ac005895515fa05ec04f8a6913ca13642e78b10813f03ac017803715820f7c4e5800b12aa2bf40158025080a28fc0e189d70ad627bc5138a86806f00ac036800b12aa00bc20283cf00162554015802f080a28fc480803704022bf40e18d5d14d100de01b800b12aa00ac0bd8a83150e070c26b89e514a100de0058955005600bc2028a3f039626dc57e400b805601b40178405147e002c55a803715aa0f2404f8ad9019a08044df8a7b07be072c480409f80162ad401b8ad5098200bc202802b00da0f241cb8a3f0bba175c2ec83dd1466256c3e089010d46072c0e18a7b1532297414d822f15c22b7428684dd08f100de005802f09a600dc56c85651a022b7201bc02f080a28fc511402b801600ac4aa803714f600bc2028a3f0ae626dc56c40378056002c4aa802f080a28fc2ee85d904022b642b281728057002c04f898d15aa00dc09489bf00e6002c0758ad9006e015c01589e2825304a4108402b805e002c55a83dd0bb200ac4a8807f0d4e18e404e856503c62b746478196842300bc0058ad50aea29ea075c02f080a28fc4db409f813e08440754129805e101451f8128842300bc2028a3f148e173c4db8b1081d7027c1cf802f080a28fc2ee83170bb60c340bd8afd157a033426b8201138e279425d8a8307be299427a8b010482086c49b83b31281027e04f80eb073e17742ed817b132a266c27a84bb09b2173c4cf40eb8aca00ba04fc05d0dd500be108802f013e002c14c8ab515aa0e5c26284d3058e0e2414d8a0515c203ac351850309b613ac27684f115ba2b9452e850d0afe05d430c4299842225545528a4d005d08461088298858f002c54c429980162a64005829b135d08460178a4d042228845564211805e158c04fc00b013e2ad456c8299131a0e140f180cd137e00ac1088ad50bae17644db83db19e61a9c31c8a3913c62734205860a853303344df802b04222b543cd8a7b0bba17642b58add136e23e41ed8a5d19e608766868a0a84231e6c53d84d70bba176c2ec817b078626341088a5d09e212ec25a873b0eaa152456e42118bba17640df8047141618b42af82c702e72b7c56e409f8bba176c0bd839f12aa027c55e8afd019a135c3cd89c713ca12ec541802b14ca136c27a8b01043605cc108899482e706fc02381731415027e2ee85d9003a027c3cd85cf148e2c42108c3bf13a9081e0758a0d05322aa204fc39f0bba117418c8453089605ec04f8a190ad6135c4cc8a1b16420a6c51d409f873e177422e831908a6112c0bd8a8709ae266403dc5cd152100be0058ad112aa2ba448285cf15e9002e50b8a3f005e16b41c3800b15d201ec57a8211013e08744e1803b0b52065c5508299140e03ac3518cfd070229fc0e581c1040e26421c0c5d9144e279c36e8c8f15e1087650b8a3f005e16b41c3800b15d201ec57a8211013e2bb426f8399043a160c14c8aa0843b13044ff8cd107c62bd422585d708b210a449487c712da14842c7849e84230804108409f942e0e1c0058ae915da027c2b18af0813f0e1c50b8a3f005e002c574807b15ea027c4e181ff042329fc0e581c113222a84103ca6117e2342a04fc387142e2bb40f185ad00162ba4260802f0bba0c5c1828453061a1764049802b07c627fc10886a7045e) (q (ReplayFast.packedGroup 6 0x20f2006c00d060600ac1ae849d03ae0ccc18888fd00a60a3415382a319d6007c364844d02f6136c69c82ad1042115422d8432801b01841468071001a08242a8400d86ba0ccc03880610056319463181d70c9a0a3c2f7803b058611ec006407183ae027c326818f07fa075c04f864d031e0184015835d093a00ec02982b518ca04440ca8875117e01c4454892102c21bfc159880c832b01840eb864d00760d740158c650666059c24a800d014a0f2c364844d07990036696800d0ed901c645e8875117e22a43f8892100e21be2088c35d0666075c185802b18ca018404f864d031e127401d8053056a224c0eb835d02ce059424984951a62065411f876d0222312c006419580f208f4265866107d5027e030835d03ae0ccc185802b18fe0a3424e82090552135404f80ad014a02ac1f4852f0796014c17186c9089a07bc15a84eb0792081c1f180c90935027e146806104120aa426a858d0a3a024c1ae802b18ca075c24e85390a1e027c02980bb014e0af40b2860706fa179c4608877032a203a1bec7d90fea061c3f142bd917a179c3f840618666075c105806100562d4415e818d09ae0d745b5849f0a1e13ac17142bd8666075c10580610dd600ac1ae833318fe075c105818d093a3194030876d0192318c5a884d704da0a341d8819d06fa10ac25584fb089e14ec1e680bb0cc210e44ae889718a2015423f88dd0b5e238c15e444f8c0a181c2278538876300ac1ae833318fe075c105818d093a3194030876d01922d4426b830b093e1ab424c82b5024e048429040618666075c105818d06ba00ac5a884d7061631fc146849d0d921134030829b0a1e131415a80c900be0b8c09384eb0d5a14ec21c83cd0762234a29dc495081e113e17c816a80c31874030849e87fb364c680849e87d71ab4290428d83ae00ac199835d051a113c181831a851b0d740eb83fd0c9a0ccc015828d063604ec0a489d107d511360318069047d0fae0eb83fd0c9a0ccc1ae802b051a0c6c226853b08be0faa29dc35d03ae0ff4326833300560a3418d813f0292165a24dc53b11a50ff6015851d002631941ae814903ae126c25085351ab208fc0068d848397072c1fe87a71775072e4818bcf03962cb229dc90b121213a4461449b86ba00ac28e801303ae0ccc1858c7f0072127402982090a1e0b8c15a8111093213cc275820707c6032424d852186ba10e43fb83b18c7a2462015c3330626175c2ed800b054a00ac1d884d50b420ccc189800b05460d7418b802b0416052447e82a507621354074858d004217742ed85d70bb203d402981110c16059424a80490a42032c3b9863d0fad14863ab863d0ecd012603b849909d60f12015c3330626002c15180e9054a16342ee83170bb6175c1ae8a5702ce206c29085a101fa03d4024802b0fba032c41e452186260ccc00582a514ae059c15189dd0b3e1482024c04900a6044411f45218042175c2ec860b092a1ad41e7400d801a000c058450d8d22055a285c469194e115c211441f83be107a278c41b022a10da272c5bb0b6a01da271c32518350a6e0eb823f18fa1314105426586460a6c25741a581d22822023c31f08ce2582011c0230376011c13281a489bf13b42c380768977101c083449b810a00e410e44998a1e13d403b4453864a09744ec444b8d9a097a17dc5c71392170a10ec21d05f510ee10e89d287f308744ed43cb843a0f2a1e0c21d13790e4610e849a871708743bd42bb843a0aea064c21d01910ad610e82b485c708741e042b9843a0e42140c21d0571014e10e8052803f087400f41ef843a2efa0e3c21d1aa5070610e859a834308746594189843a3492088c21d1a3501ee10e86d480ef087425d401b843a006a024c0391779008603b8049004201ec2ed84530bb2116436c8a1480f7357403bc0490042176403b890b0bae24242e68a370b1a1834305816702ca230c469869f190e01f203bc00b146206f452a40498a12012202dc4cf0a7500ae005802b145a26cc0f78a8680932a94010ca4d0041011600581c7038228a2010c5090042016c02480451506002c5168a51037a158453d8a2b008a2a0c2ed85d9055e1bd403d405b8042142402d86b1150617345298a9080b70084024c509008a287454140458bae17641404031838e06e4532402b801600ac2718a44805707a40f389ca80431424005802114822ba455e84cd0056078c0188995038a0684024804715aa35745324031862e092c182800b0416078c52084cd006201dc53281b919f2196c02284df15a9011667e8bf5071627aa015c509004200ac0058a41038a26540dc8a650932016c2258459084624940f38db7138d00ae2848021157a002c52084cd006213942ee85db0896175c22c802b0a820f6c08886ab0c46062413f85a3084209fc2ed85d70b4e258c2c88b04805714240058a41099a00c422585d708b213546b38b0508761aac3118d0303110086272824b001615d402881c7004215ac57840219572002c02885dd0bae176417189910056078c29f898710360f6c10b8af502221a8c2af802107f100ae0058051006217742eb85d9008a1aec1ed865b005614e42af821709aa008457a83f98b92142a171c3f900160c5c22e83050896175c17143f99b6e015c1fc42e387da0b8a272c24b0a12002c18b8305041a139451a8abd158207a40e388ee89cb) (ReplayFast.packedGroup 6 0x5fc00884b90302005c022813907820ae42d1814b00c21f544fc87d080c306bc1ca80450bb20604258801906d612a425c81390572052c0bf8017002200241e085a302c601840ba879e80c30e5412585250e4a1c241a582a6808b04043924019872a06bc306824b035e099c00c822509be1d3408082f507620c941bb86970d3219443748045087e118c030873303e21cf2030c0610bc21ccc28e80ad09b901860308cef051d011619283770d321ba408084e3137214742c684dd029202b422681e50089089613383951b4a0c441a0817080330e54112801902e108961ca826702720d041128019035e184200cc6cf003108962ec836718fd006613381af0032059417a81630eb61efc22783a8803305f40088019030208941b382dc844b06bc11281af0202137a278c139068231fa26fc3950e490bd60b1810084cf0e5413342dd85ba0b6c2df812281af0c9406b8cf505ea2c6226ec17f02f60d0410942a781ae1c720d7c3950012004403987250e1a175c12584b1095205f40bd826b04d2140c1a181af18fe0bcc1b4836306d61a5c384872111ae1d420e2c369022106fe0be817b037e071415342d988560b6203fc4770bdd0006025807f0001136e13b80e689970d14362409f86960fcc04f8678805f00bc028424d821213fa11bc367046d091e1268246838b092c0e244c5827618d225bc307128d129e0c084de893300d465d43fd891a13c21fbc35b094d0fae23484dc87d311dc28b42918a5e0a420a7c139029d091e1a48246864f0c9c4c743c986a2265a1c1c25b13410bf6005866885c70d44319429584f2146a0a0c345058614dc05682f9053e06b2058c71102fe060412580b1066a278428e801302820e0c08841418282059c3a341418e9a092c0bf817b066a082c04989e10a3a12f438240b181621c9412a87168223175c4c240b185fa1c440bf817b049604440a080b1052a1efc171864f0de61c5428e864d075324ec3d642e388ce05fc0bd804d02da024c63687ac852b05f424f82950bb225ca058c5d7052a02c2088c1110e2212dc258817d05c6127c1fb829485c70bf438884b7095205fc0bd824b05c61d6a17ec71106de0bf40a080b105fa05041b7810102e10bf625b84a902fe05ec12581110e0a0b8e1a089e1041602b429c41118e0a04441b1836b06d21c843a881870e110a761b5831a844316bc11041c582fa05ec0dcc1bf03720714599429b853600fa14bc2550aba335214ac35d04c20a6a146c29d05d506f619f82228163002400b824b037a0b8c14680b0848b157447d41bd82fe05ec12581bd05c60d0c10541bd82fe05ec19c820b007d069605f854d080e2e020a2c32308ca0512080c7430e0a04043a681bd048a05f40c0817b07d20fac0d282fd05ba16fc3a841a582f606941598792834b0c8c1a3861b034a0f2a122c74d0e861c142548009003212e426541bd8e9a1d0c38284a90012006425c84cb0e9a0404227870482031d0c38284a90012006425c81010b4603fc4fc82450fa104066b887050e8604040de8751062213143a641bd837a0ea414a829713f21cf20dec5ab037a1f44104c11d134905d64fc879c82031d343a187050952002400c84b909961c143a1874d093205d4242836f0202104c21b8209098a0ff2104c347069a082408e87b682031d0c38284a90012006425c818102f604042d083c889330c8c0c0817b06ea0f2c34c858d0c8e1a9407489f9048a0f2626282aa86fb16341be41758e861c141918009003205d41e480e901fe0a5424c85bf06221ed41d88773021e12d42868699087e247a1e4c7d106de12a425c89f90b460a5c30683230b7e0c443da83b10ee6043c1e4850c82eb1d0c38284a90012006425c81750997168c07f89f9048905d6191818102f6126c2df84c506220ec41ba83cb0d32163432381750555131619d8295052e27e4159879c89370dbc30644998fae12bc34b8c4d188611fc3e6444f86760faa159c25b04321ae2122c2b3048a032a226c18102f635f21fec31102d106962c68699034a0aa21f5c18102f60a9408582a287d30d34191846707d10ea61a68323030205ec23383cb075209921f4c3cb118e09921e5c71b06e90f2624087cc862304ec18843b186960d1c3b8437d81d227e2188c5d906da31fa122c2450f610c1623f8814858f11ec16342e38e4a096c388403f870600fa147c5910f5501862c8876e808b16443d7403f807e011403084a90972175c2d1817b051e1c7452581850e1901860bd8045095212e401f85d70b4601845258a8d02fa29bc0dc8776808b011415ec4b10952140a0dec5af0f69011601f83050bae00c40de82e7008906f63c3818102f60a9415186630b1a03a407d80cb0eb101162ec878b096212e42e2877f0b5e0e4c50a8b08806305f40bd8031150628b40de8a50806305f40bd80450062290201fc38d02fe060401f831a856716443d841e797a230540f38b5c855b06fc153cb3503762ff201fc0090022005c09c80af007d0a6e0bf8181066a27844ef831a851f1d342c8871c851b14dc1a189e0848b03bc3b0420986960d343ba420784ba18a20f7c32912c1065621984350b56042460741118272175c1a28c7e813f1a5c038c43f19cd01863c885910f41014e1b181d7048a04e41a0831b04ee09e414d80a1014e006a015c4071735007e50988330a46))) (q (ReplayFast.packedGroup 6 0xa0c5ec40d781060f044054083821a0fd445c80d7010622dc0a383ed02ce220a0a3c7ef028e220c453834b01ae07340ac815700960cc40f18741017a03140d841cd86621a420a3c6070105031632386e90189035e06b810d1171035e41c814711060c841a580d707e6149434c86e9115e17842c6838310c203ec213414787b6035e06b810d8106180c45b40d78fde20e445c80d71106119c1a5867881af020c30388b6810722ec041884d0982229a062c0eb0662119c352814703ca036c0138b7881830ccc138806f0795020e45d808301820f6c06240c181820316086888281831fbc060840511710306274883904b22082041c8bb09060d640628861040e04e41fc8883063e0ddc34b86990d3a194462686730d0a19b447887a50bee17e408480bb0b56151406b88b908f60d142d78873190620840ce80c1010620e2060c185039a172466088c50181101630488b68807280c2838c1287f30f6c103c0c510c222ec3f78329080a22dc3f788bb040e182445c420789d2081a062c8bb09060d640628139067a22dc23783f91172175c0c3887306c609c46328799063620e40e881dd02ce220c17983210d2e1a6440988150a1a313433980bb0a8a04242fb85ab190606ac0d48175007e052c28e82ab0306154a1fcc48306b2059c441872b064a233434b869910e6194462686e906c609c447885f7021216ac17281a9115e0b2413980a307f1031645d87ef018a20e419688b7080622e43048405910618a44534403818a081e41c86b90dce313462088a6818b208406288830646081c45340c584c2003417380c48107175c041810d84ba2082062c18710e5020e14b884d03ae120c2ea834b026e078c409804505e621cc34b8c6506c619446268861063623c42fc88fb063e09b40868547074a020c062864302650fb61f6860311710fb61f68861064a1e5c457869903e21ba41fcc1e511390fb619287970d2e1a6432886850dd20fb21fac481114d0fb61a0832b0b221a8467a84630a3a227405682f901d2229c1438ba1030621340eb821281af21844418591065620841f6846708c61fbc44e825d192a20e405682f9068203a417980d70d32147434281ad03060a1a1f6c6a10de618ac10e43e582c61fba1edc167116d0f2e32986f900fa23c42d5810908f10f060b288b6877713e465683bb077f018c02143b186ce16dc30043ab88320fd21d4c413091e10da1d0c48d00ee057a0edc1db03b219c21cec4ed07370e6428140a3814602a4008439989a2133c265439788920fb21c8c41308ea167407d8428871711ec62a437f80ee2692078c41b022a03c46d5437d8d7e100a075c0eb0e910bd61ea801681d703ac39642cd8dd2191c352837d0d3d0af62428d5a854f167416141c188ca07ba0a9c40707fd03ae0a9840b080a07041b7839707361cd415387530c061d3c192846301d50a9e39c847f054d054e0a9870b059a070415e82f4828735443ca80e90bd224740a142f58e9e180c3a984af0d2e313447d873881d7148c1f281e48197032c2c683bd089214740758cf0857b070419281530e160af43a9834d02c61c1c233873f08d21d1413283cb082631a215ec1530e160af4166c1630e0d0af60a9870b0bb204ec0e083250e7e24ec38f82b30e260af41e580250b1a147429183bd0e690af61a383490e46319438c41c18e4e05940e042bb880e1b2a0e0c70b02a70704301875303821824393873918821c0431583bf0382182415d81530e6a1c4c0a081688577070430483db09060a9e1cc839b0e721c9c15d88fb0a922d3a0e0c74f057a0a9c0e0428f81f627e20e0c2bd06fe059c1b782cd051e1d8c17a81090eca12146ad85ab038201f21bfc2bd0e4e124416e86970ea61d144da873e86f31a5c16e43118696143217ac4ff0a921d7a16ec3250f2d0b362e98137073a0e6c2338331088a19bc32286970dce194c352816d0bc633bc074858d059a1e5c3dd89f90f790b36074812d11e21ecc14c87b8857b0af42408738857b181c3938487064a0d2c28687450e7e04240878d5b0b7e1c8a0e0c5d3026e1be40e084670e0d0aee39c84070e690a9e24084830f9d0a6e2918714851f1d74303876885030ccc68e42678292110c082408782720cf407d82c902c609c4112816104ce0cf407d82c902c609c41128161010e22da133c9c90c1d0896476859d0755022e13883a10555021e164808701f611d418b8139091a08e420984610a32089404586170c1d089617c83d8843b097417941c785960b3469041c187360e7433740cb88e2032c34f80e90de20de46c341bf8a56005a0d7c46d0bdd06861838c8083031354288801680130024272404980120122029c00900a505fe00484c282fb002410e417b801210ea0bac00907f1052e0048390820300241c540c980120aea058c009019101ee004828080ef00240e3403f80120702018c0090341006e004807a802f002403b401180360026386817b006205f400b8009002201cc15e86c2806300fc01880b0807f0024008870d002e01cc0df40318e1a005c258803f066a04044f08da10061040600b837f053502c638680b104ae1c92030c12d02622c9a022ccef18a6312200ccbd3167e06ec6044017872a005c0d78614802f0e540d7860d003217641b58017072a06bc2788044802f00641b585d9072a06bc25884a90012) (q (ReplayFast.packedGroup 6 0x6921fbc48b07ed168648b859111fd069606a840f109e227c40681a51151166e12a8850864f1ba419345978d3212d2296c5d70a6e05ac09d836303ae0cd4117831b0156029413b80b10a5a00422cac8fb1149163e05681410a6e08ba2c4c449086d00261ea80088b0f122c2df8d5a89c7138c42843f78bf610da1fac33307ed0e7e09c839e81ef167c07b43bb827a0fd20e2c13b0389039607283ba828711cc0a1426784ce040a0c5c47f031514ee29d88a28aff13e46e6457d8a92066a089c45f0225077609f81dc8a67096c12c881685cb0d8c0d482e4894706ac17240db8942128c06d41918a460e1207bc0fd0322271207ac82901ee03d40084295852a10d21c0c549070114ae033827281ef104c47540f186d203c407b80b111920e82276c5df0c1506de34781b689c702fc45544ad895a24aa1ddc58904f90c261f18b630d5909ce1dd8be1059d044e22e8308818b044c13940bd88ce19e2025c0bd00960312091c067024501860308b85025e2c8a07fc00301fd132e2998599099510c619f843087ef0b9c13889dd0a06364c27683f687330e646804441882607fa1d5c59d0f2905ee23b859d01fa283a09bc48f0a5614c409b817b019217a45b3437b8b2a0eaa0cbc5990f1d04de295853100f5036e29884e2812f1a5c22089c080770d1423d8c67007501ae191858b06f601aa000c13709060c8c1a685d5095e205434c8549032e120c1918465069a12bc36f831104ca1a5c04b80db0ca200040ac4293880e2fe20d9c0bf052505e61b38cdb173a06cc300417782ee05e41d245738a920f0a110c2210d2d0aee1e9854905750d56203848106a9104624181370baa1044061439f83ae0ce41fa839f035606a418582fb045d02de2328527013202dc33d83848ae301ec3004563868614cc26885ee87eb075c1b183f489e30f3c27783c6828b31c40a244d589e20c3c26a4561821216fc15e455f82720d0414e455982120af21b8c31f06e10ebe0a58150844b05b443241d98676088a0dac335008606361738b68820309c407d82250591010e2ec833b044607641b3827102760ebc0c7818d00f6040416781b5008507760ee850e8aa70c7c43345518a16041227fc54909fd0bfe1a582fe8a532f6444c41f58a4e096c0fa4445816e14a43f94411882211122a7c321063e20aa17bc54509b507d6190866505ee07d22a3c34d07e515064f688868a1f0d8c68e410d84b20432200c2e700190d5612781d306aa0f4c2a6840083eb02dc04c81f489ef143c1ec41b389ee06ca0dbc1b7086514ee3fa8099107d143e28c831a844b0cfc11241cb8726072a274c32909d10a061ad828087f30c846b042d185a226a2006c261001906561a9819484430d3c11041cb872a072a024c50f00910b1e06d8000833721242a588ac8077066c01e803b058d0ea601983f8860716bc3f1422d823a16fc1d44013802608b418145398fbe13043f5452f8a8611e40818d1317310a7e17c80ad053d039e185814901cd0a5614a843889ab1354155439f86b606c2029c261073e06a402944cd8356133202ac05517b1005613081d7066a0052116c51d045914b60d4839e83ff17640ff4521876613b421c429f8a6e0b0c14f820e89b7122c30b44cd8b820b8214ac4190b8901d62098423052a01d2211c03508450a5602c805d1755034620c80d0836f06dc21a420d861605240ddc11709b503462dc8294802b08bc266820c800f005400380d1074101460288b390376300a28dc26103ae0cd45e4822e8a2f12845a2445988b61162286c15b02d5142e09e8c5a89e31694107445988b225dc18d44e984de03bc1424447822a09f20fbc44703ed139e08f81170121137e2fd84de89cb167c3c744e388ee05d226fc291001113762df82e082171e540858828838b075c0e244cd807634b2261c0ab07dd12e619283230fe512c609e873081230244254c0a5002111e63f680ef10bd0a762ec81d70539113e1a5841c8173128425284a304fa02e2226c51512f9112608f81170021110e1b6848b0c2e16fc11c811d036b06d4172443b84fa12b46c2442990a2130445542e584e20b92202c5350a5e005a048c091002106265ba8420812306240484023899a008a1fcc035058d0c2e050830a87eb09dc08843ed876a0f1a1f2c3b508690f6e03180108783102c1e343bd815a14dc24a83ee8707320c0d582b88617029c00842fb8a6614b400b42938a9a00aa141c4a518ed081e20583bc839b18c434c41b18bb63372075c36b0bb2075c17c80ad068204e40758213094a0c2c01e819881d704e41a080ad05f20c6c1498212800303ac0004193878a13e4176418b8a9e17cc27383fe828f0c2c17d40c185ce0302099cc050c96140c26784d109a6301c6058c01175e148c2c8818a821b14042be40d78902153405f8ba10cae00aa041c99319dd009604188b70c060092041c8bb010611fc4534083916e009404186031175020e041880b116e0f94041880b116e05944418323102a152445340258106202c45b83e51172174c45b8083101604ec09a84670662035c44182b31072043445d85d906da051c426893b10c23194631887304da12d41a386970d32009436f83a50c8e148c28f808102661a9431d80270139051e233834904aa064c27186990a46191c44e86a5009a03a404988af0a162242086c34d114e) (ReplayFast.packedGroup 6 0x223c32882bd19de16fc435409d8102224c3018894810304a444b404d8252225c40188931a3e012c01382b31129012e3018892804f04a444b80271006224c02586031062225419287970abe09b44498603112a1a6434286e90712222c17c80ad01d2223c16488590b22268a025c8930c06009c0258699112a200c229881880971f9c44a80270e52200c446811909020d2c025823a804f085c0948893027620c444b81630bb2180c3f388cf112a04d42e9893b10b23194262886b04da0d1c12f86970d320e9432386e9009a1a941c48715004e020428f893901390466328837880fb0d3420e8697189a120c03e8119062104a640c834d043a1a5c6268bd91119048624183590ca2313447885f7023304242d582bd0049038e1a5832518be0dda020c2cb00ca36140948119004a2dc41658065033a232c27e84fb008212342198413111d0106084812101c610cc23e848511ca254c67786550d1a0d84020412980f2327c5b883c4823300941658119091601940fe81b701c6048208cc025091615545c6411386d6315a085c07300f201741e2407180e2005206cc261066a03640d384cf088d03be2128d008193208c43184031075022e26088a8802b05ac0b880150c0a022c19987f1002a0d7c09d88bd01de03a445881130252046406482cf0726003426c853f029e042c0a3411982521fc400a808b117a03bc07488b102260464064c3930552167c064411982320e541c9800d09b220ec36085250cc207a2094c7f1002a022c45e80ef01d222c408983950bb2060c094883b0d72149437686ef0cd61b5c45483930256208a064c5fb04ea0322095c501021a09642bc81cf07f604ac0984129898a0a240064113891e17641af813b109e044c0f181b510ea07f4094818f104619742808253033e04cc1c78bfe825306d40fe8875109e0ccc247835f067e131c19983930545044e42783310ba60ccc09a883b03a6093c35c852503861b9c377889f0cea07cc0c1811910ea0d3c1d2802504da044c0fc411986660632077c8bd0fe204a4458813702160092045c7f110c6022c49d88bc8117181400ac08b109e079c43a860b004a005411c40c58a02208a045c7f103ce21d4458808b10c603bc45f82170a9600941af8239000e035438783930631022e45f815b027609c419982e70116068c37c8673018a01bc45e40c585ce0ccc13885d711da167414082a503a207ec41d832d049e10c2045c0c505ce0ccc138884f0232295c30581dd011600420f3c8bf02b61fc42d783530bee1be437d86fd0dd2189436b80251152208c2a485af0a022e0c2c688b10f2a227c14d8407117a15dc19c8473188d0736233822283970cc40e6837282b711fc454413196f6056c5d24099811e0c6a041c64909d101fe2e58c2c803f11ec0e2834304fe164c01482bf070e05440078db90d01005619c8083072a0d8c2868393026206c400f852d002a0bec26681ab08aa090200fc5d70672020c28683930262143c03f850d07260ce404185d70262143c00f8395013208f4184882282630c3c11a409986720e541b181b1048206ac04c401f86722d8c6378ca50b0611dc00f813081330e4c10a8339072a026420f81bf002e079c1f4876b0396245204cc0b5081e085404c8b5916be15a45ad4215925e24cc1c088f280ff0e541b182150a0e09040d58d9319be133c03f85ef016a11cc0f3893088ab08f437182e0888f364c24f440384b2100a1efcc190ad2307215cc1eb0571079e0f387c28133227c04c87f087930bac2974387823a111a1c1c34113150d864b385af12a50cfe0f18823033e14041c78132837f14c40df420f8676083c26a820a843f251410940f78662087c07b4001852e000207bc4830baa119429183310ae603da193c50309e2142218acd3b062a30dc2b78c30862b34ec18a8569185d0c562b28d3a85fb2e9c0978b3885c714d46a242ab855609c417742c786ce15c214cc46d0ac5087e241821e850b308461383df16b9019e0338d4c8447148c1c3829a83b70c540ed41e18826106c082417b8b2205520acc3630705055619282dd0622056434c40f7826a148c07b4097821e0bcc04b815482ef1204188414f89421df2098cba9172a04ac59e40ed965204c45c3401f803e182444f85271075020e09f813d01da0044031805f08aa116c21a802480e321d44318071117a058440683c90c0a22fa038c161101a21d40878071117e13fc454407190ea218c0b0880d021e0cac13783510b22020c074828517ee01c4341408390c6164419b8161101a22c423a832b02a200940a783610b560b8c041868b02b310fc5eb414f90c60094209848b0bb222a4240814f19de20ec1938652826f22f4291889e825322f409487f081fb148c09440f786620a6c09484bd0dce009c328817702ae0b1c0ac408b800a175c19f822306ca04ec13888ed0b3a03f407b851311ea0a6415582fd03c2022c29e81370c25022e19f88ed0b3a03f407b8495011605ec29e44a386c61704251455986b2120c16686f90ca601f40ab85ab0ab116b6198832b0fc116a617683b50789169e30681670c1516262df8588849b093421b45558b7615521f6c82901ba32d432f83ec83d7176c2ee801683d32e540968ba883cf092c0f381e903d62d2a025c04b02ad031e3bc858d0b96031c61a45a58bfa16fc4d841a581a6)))) (q (q (ReplayFast.packedGroup 6 0x128c0ac814b007e161409640bf821e228c02188050ca202fc3d241478086201400a82dd028e226a087c04710b6005419e846f0272010c40285d9090e043c436827106ce009444d84130115011e0b2887d0086201400a80470fd2226c0d188a3021e21b430188a102f61584012404791360054021880502ca21f41a580471142113c34b81210256228a0b2c01502ce1fa449d8609114105563048014808700540b2816310fa1fa40aa886d034a228c02186031141069600a81630fd2059443e818f895e1a5c626834d0a51055600a816510fa055445181630fd20c8c34a889882ab063c44d410f804a04ac45080151136043c0aa817b0b1a0a3c42d40439276216c138813b06de0d9c2ec82b310663194021418f8256228400a81630fd2063c01240438086211c66b82550692072a0c7c0150c0e21f4166822d0d3212d4436414f833e20bc012818f107e20dc20980150c061a2441e814f0ff20b7434b8651106a125c240882d0622136c08483f6829f00540b1822d029e1f742cb882c831f067c4178015034a1fe40c7883d05ba051c41b418f834a1fe40cf882f004a005441b81210d2e063c3cb41a5833e20bc01281a5107a20dc41a847f0a9220540c7c54f0722063a0d2c19f105e0d3400a8025064a0dd441b814f0d31068e0a38970833f00540d18837002a00940cf8015034a00540b385590fb90696303883e8347182441e419f82ca1fe205fc899017e211a08cc3490d65022e0458118833b11ac597419b88120a0202dc08d00b60fba0c8c2ab05e1016e651851100b50266242842b05b20842045c09908c100de142808b006d063e19183210fb903ae29583bf04e5028e051816880f708a405680eb05c601ea0c6c3d500b506160eb836318ca15420bcc471072d05d624a808c82e30524062416f815a05a2040c46908262eac0408460803b17ec00e416b80ba36e20b0c4950029056e24281f882a3052447b414f82c60b343ee414782421a5a0a0c1670029042e085808c826f102c678413586860bec0d640d38fb609443ef4087810e034a099c31703b504c62458588825f01fc1d3409f88e6027a096c07f02e904ae301801481ff003c07f412989c6203a08cc4f708c103c624a805481df11ac00a40ed88d20052071c57d0336153442940d3986230942b68c12819314846a140c581da04b40978b24813f164c158409d864e02361e78026810f02340438c10811b15d42b58c2881170f8426440878ad2305a03fc46d002901c60b1801480a705940294055879a009a01bc28516ae0f745ac401f82761184046815e802b00dc00f801500aa021c458405582de014e00f8037004a015445f807f117a01c41ca80531076208c1fa82590a020f9a03fc02500aa13b2038c015004a015403888be80ab005400f803705ce0cf409c89c90b7e136c245823702f100ee2258388806f00dc458808b00aa221443a8347006e22f41928015003e22c41ba86990dd20b24049899d08c6227c0f8883b048e213c00f8015007605ba02ac393002a058440688b1072a01fc42780551151022e45e801f002a149409b81f1107501fe01b88bd003e003441d8525065e005423a80fb02c2203443a810f06a222a424081570ca61ba42f0858d18aa009201dc0f1004900de00a801f004a0e44458401f916200dc30a803702de00dc3098037110a22a40458875068e218c137801505d600ec1a0831f027205041b6889f081e101c30d8a9f15361a5c1d281d1004a044403f801f000e0afa03fc5d702720e2c61585a500fd022e0128037110a218c18f822d18f622fa040c08d07b500ee41d8037110a00ec12b88228077208c41d8037002a218c135808100760bc45014081806e1852038c16101162032029c35b002a05844068395013a213a01bc8b1002a0584406807110c622a401b889f080e020445f81a506b2152462082bb0df21bf405d86e90dae25bc45e85d700a620ec29380c50aed020601b889f002a058440688a90902218c23a83370c0a22f4195859112de118c37386ed0dde1af4343869303660644427809302a203a407c82870a36208c0c2883a806f00941ca88a9002a05844068037109e015606980bf1152213c2a6882304a614045bf80ef16f900de1c9801500e20d6c0b0833714ae00dc305829f018a032201bc41308ea04e426d81ff046e0f5c18d8587023e12dc6938036809b0cf41d74037806200da013c02710f6224c0b288930c12015402687e7010224d444a408190b2200c0408893009a1f9c303809f0182225a04fc8930c122252040c08110d6200c0c388968103181c44940559126182404f864f0de61914626889301c6181c08c812900aa020444b4055809a1f9c30388db11d21ae446a88df00aa2f6420088d88103027c3238893009a1f9c2ac80811299046608c89688253038c04f864712ca2384040894a8233038c04f8647129e020447340e382ca224a04fc64f0de619146268893009a1f9c303860918ea25a40b288e71882257a040c187010102761cf863c809b224c0b3804c81030f2c435404d804e21ea025c4131289009e0948897009622540268349004e325c0258081119e0ddc34c87e71126223c16680248103224c0b18803004e325c17986970ca201345d0888c809b2114013c09d1126020401381e3009a0d2c04f867901c60424012843f0d2e) (q (ReplayFast.packedGroup 6 0x9c0318173019a005c26b809d0b520542066c0ef019905ce03180ef09de134c00b80cd87aa312c06680f682e30ff40b441519b720232062c1510189010603080411355059e259897a82bf129446840e187ae117c031801d072a2fcc13583c7040602ac1da80e10021017e0f5813e8087017c021815f025622b20afc1670086057c02f8167100e010c0128155029605c400a839110b905c602f88a482cf00fc02f804300a6052c0b388ad02e621740b88465004a2294132859d01d2029a0b9c34d038205c603887ea82cf04ac021415f82aa05a202fc407007d010e02f803f080e059c45588070fd6057c021814b00ca22b20b3c05f007e101c455880702be05040a5415f87121bcc31582dc80bf01c4029814b007e101c45587eb02e61a6410e805e801b01ec0af400b866a09840eb820b001608bc28e835d05be00320b2c811101e011c3ec416386462052068c0d1002d03760778cb1084603740084075810203b403a415b84aa1fea00ec08108ae348428a801d0869056621488c0827f03bc09f8c78829700fc203887e8097020402541478826044a025c0ed009500560d18014826f081c00a4135833a0052096c2990029016e02d80148247280400a412184220052089cbc7002904460ad8014820b048400a407d80fa005207cc3bd002903de651801481e7374400a40e785c60052072c5590029033e0d7801481730af400a40b387d60052053c9f9002902766a280148133329c00a4081890a005203dc48900290196303801480c7102c00a403d89260052011c491002900862378014801f044c00a4005802a11ac27580b31896156a001c025002a00140a0834102c611bc00189fb070635fc00781a900ca0ba4010400f802a0c2c106841b0131000e00a8005001e000c034806503c20842007c015001e1214002814102c604e4185806300f61b941158ce9002a018c011843b04f20b440d582bd020a00f409a860c80f70d040eb808101f2099a011c1d70045018e0eb84fb1b0a0d8c16985bf00470444306400f800a0504007841b01be03742af80231b0a0eec3064023802a121427d84fd087900866d780c4800b0054002814105d6008c010834103ae058c09c860d18b21764243829d00c603140b0850b195e33a405c8d010119018e072812505aa0b1465b405d802a121423781390422018c23040238046009201ac05d17c1008e00a800500460d04237848500f600d40f0843500ba1cda03dc015000a008c0a0834103ae27ec03d8db9040a0174108843908b20dac118863f002a1254174831480f700541a089fb02c611bc3d182f9090a001401181d70272090c11f8089060e0c341b580e708c2017420c86f50871008e00a81630c6d008600a800502c6180c0118025002a12141d480790c6e01cc02e82950a420082011c023002a11bc04e80f080bf00fc203881c8047009c01183b30049008e1cd807a800b005400283bb06c6075c1a0846f0046029c4fd8383061632ec02f8249073201ea053c015000a008c2378499014e02762b184950139029e011849900f5008e00a814105e20014170839d00460ea40ba4023800a050417883410bae04e40eb83630362029c0c284cb0332008c09a84cd0049008e00a8023014f0054002814105e20b841ce83bb068227ec18580a700f2017410d40a7802a0d040b889fa800b0054002814105e20d044fd80a108de0e0c30680a708921372053c0150682001409c8163028211bc1c182f10c1a0a740eb83630362029c17080c50d8e190412440a7802a09dc65d8123092a01561e3850900a901ee0ba8014804705040b18dae804312540854005802a075c1b18341055e05040b181e305e20084002800301f2029c01e80350426008c29a80cf049205fc30640238a860bc428b8da1039216846058bd518462d0461984e1004500860a082f106c60d0409c8021030a34dc18982da804300540a082f101ee04e41a080ad00420204119813702c603cc03d82e10932048c096407b802a04e40eb8363068206c427984050b8601ec0134137802a11bc09c848503c2358c27384cd09ba155a040c1d7179231f2010c01505e20d8c0eb82490d8e020406e8d3702fa07b41eb815b026e0082040c36305c20b6c1898277030a02042bf812d821e1424078c0f10029043e1e0801481030054242808081ef00540a082f10272075c1b1834102c636bc07b82db06260614087802481ef009c00a8d3701ba12640a081631b5e075c07b810f802a0d042378139090a07840c4821e81ef00540b18123054103060dc82ac817f0234267809c80c7018c662400999d200242164095829e111401f404f8a66053a023c03f0056014c021880680570cc40f286e70d7a31341e98c41080e152423f81cd03160d5c01583ff012a013c5b7404386b203da01fc015007e21f402186071145010e0218805017e2284023818710d9011e023885b007e21f40a087e90086030440240bf807e055443e403f817e00fc0c787e8817f228c09588a1004a00fc3f48323008620143cb8699002a0b3444d403f808e216c09c8043100a043c451818710da051c45085d7007e1a5c3cb83211066319414b8846807f011c42d810f1146051c45085d7008620140c3886d04e20094241833d0272194462688f10f4a310c6668109017616ac2a2837b017e077428782e503be) (ReplayFast.packedGroup 6 0x12fc15a802e80230034020836f02dd003600b800f0bfe018c00880eb00aa0f140068045015612a2022c063034e0fba008c06300e204ec00b800f0bfe17ec095804106de011400883ef0132012400e84bf023a0ad41e440118156029400880770a09011607384250156029405883a0801f008c03180170bb201cc09f800f010e0b3c04084df01ce14d4055804500ee0f92040c02306da018c0c980eb0c96015400685031b72039a007c29100c6005c05680e7001e01f426f855f094e064a039c063002e115c0fb80f70a6a02b403982cf010d003e00b800f00fb010403888091096095417986970ca22e84452407389be0e8a022c0110122021409a401781720114063809f002e209a022c0b9008a031c020807d07f2009c0318071029e0a9c1618537098602bc0fb801b196213c407f807280fb0114063807100821fac04088350a8e1a64323832300fa0092040c04106460a9c42e89710d320094323807d8102009a022c08700820dbc03d807d115a204424080d90082031c0f8883f04b6120402288790202169a06cc1390082219c06c825b04aa20fc001885281b3008c02080c706de0dc434b80250ca2104c677815710f204246ad85c10b7218342eb819705ea044203ec0c700820364064832107f2201c03e885c8193037400180e3019103762a787f900fa20aa06cc04103e2053c2a383f90d2e041440340c7818e22d4020814f07f22292063c0d90082031c1b781690b1e183206cc0c7008222d407180d9100e056c12240d98082120c3d4829702c620543ef832501f204a2064c0c909060a5c40a831f1081032640387fd063e0c12063c071008222d445288fb0a9211fc38081630c5608743ed40b989360102043cd71008101be03887ec80b301c43f94041804a0324037805910020104444887f0a92021c00b881680b3008c064806f0082222409d811d047202ec43f85490c1a175c06380b903f2048c2d583d1075a0162063c0c900de2202020c027019201bc01280c702d20094064806f00c616fc06d80d900820ecc095888709b603dc1eb83d50042156c42b8003029e325440b40418b7e018c02040db823e141206cc0c900de009406380d90147045c05140d980460324037802501de031c26d85d9003a12c405140c7845a2202037c06500dd021e01184190b720932037c02502aa0e4c1ca816101b201bc00b83f51922021a037c155018e0e4c1ca816101b20e340a0806f01b61f6c072882481b7014c3fb406f80a6202406383cb104a09c403787da81b305042978795095a059c2ab893f010d032606c80c900ca031e0138155028223043fa80c71169032601280d91112009c0958887019201c43f280c71101032601180d91112176401380630ace05a44408795019a02e40fc8829019216040c081d481b3036443f854908fe21a41a985f90df2191c06d802700e21f942f8860d110200941d580810652215a06dc0d910d2061c40040d980a6036c06c802700c6033206dc02700a617c401280d902c2036c3ca80c912ad036e01280b901b321c40c3880880b311fc1be85f280af175c0de400d80ae016400640cd87da0492065c05901b9031e03180ca818b0c7c08c40c181da110205ac0ed1acd02be0778c4a815303b4210408180c6050a03dc07b06b20d2c444407b90020d34408407984320e22034c421084e105c496406786d201ec09d824903420c0418b808a809b0c0c3fa402180420132030c7f50a721f6202fc84b04aa2202028c40d011900ce05a89e9010200cc3688413021e03d427283b300bd00e61e98152806b023401a83c4806700e44fb80ae8033105c08940178032005c08785090032005c078402f800605a200cc025005e005c01980790032133c04e804f83ee2fcc09040198032365c5f980419b7603da019c079005e005c1e2402f80c601e200ccd970871005e01380170032033404e802f09ea13e427e83b700660f8c1ca82691762003c29b860c8067026422883d50942018c04683930066027430685ed0bd2370c0c84033858e0bba017c027002e026404e8019019a06fc2028181005e02641eb806301de0bb42d48bb107c60e4c30682ef05e2110c0268168805f026404e842f0856071c0178127018d00be0318099038e1e5422e8cfb09b618340cd8395005e344c02783de803313bc6d0809c802f009c0318017011a018c019810a802f005c066802700c60ee427780190a06133c07983d702820e4c1ca80af018200e4020804f84b2053a00cc02709de005c06685030772018c26884cf026e03cc0fb801904d603040278d4d13d205240a68190809f018c26884cf026e03cc0fb8019077209ac06083d7076a013c1778011026206ec306814901b6040a027c0390152013c13580c100c205a408e82ee80330f5c1dc842f00d210ac0e380190072013c13580408033004409881bb04ee18340a4812f0205005e066802700c603bc05580a502d613bc20280f303ee312c22f845d002e04b400c842f00d210ac333826302620364306401980c607dc07983b900ce00641c9839501810066096845d014a02ac031860d02620bbc06089fd04d20dac07080510aca0062033c4d1026e018c1dc80ad00ce35340b98393018905ce096860d01d605a20b5c16b004e018c046415181de005c20283f0819b009c0b98063019a0edc375808c819b))) (q (q (ReplayFast.packedGroup 6 0x3e0048005007e003603c88b2801300940118007000a104c0078015086617042dd88790022003400487fe8023008c0078413000a005421985c106de159c0084015876613bc03a8050801f0dbc2b3800f002a0046003800510ee00fc291804b06de010c0a380b3051a004200ac00506de003c025841301da18342ec84db0182161c1b3822d0a8a022428a844d07b2156c0478015000a00fc0b08036802b008c0848005008600fc0e382c1047e022c125831d020e22ac0bb880e801f008c2eb841301da00140078015027608241b28239023a118400f844d086a0f6468b80430a3202cc2eb81610bd634fc17e83b9062900561b7816900460dbc007812b0bae104c0768139068a0e442308015019e164c2cc801b0a32358c011836f00f6104c002803f002e03241f9857b0d2e030c4034017804604e4209881110ce22b418f80c509020c44429810906c60ae46ad805d05a6092200ac4130a2202d46d480d0801f001c00487ff001a04ac43c400d800a001c01f8001002a1f8c1c888548013001c038812b0fc621e41918c7b10dd001e002803f055e0d1c0048007001a003c095801700e2006400e85c505f600b447685af009a0704433401d80460abc012800d000e003c09580050826009c00c801d00fe005c09980430bae04ec230834309560ecc4be84330db21bd403380e30046045408d813b0bae0b5c32c859d014e05841458c28803b008c2098d5b0dee10d200cc007013e003200bc36f004a001c006800f02560abc6b8839100060354095839105d6000c002804301c60584614400f8046053c007800506de00940068413000e175c03f8009055e35c409c839108c20bac02180110a2202d429e401182c2309a007c005007e0d1c1f98697189a07d4003807102561fd447d87ea801b001c006880900e21fb425a8697025631342ca88b4801b001c0c38010800f001401f8007007622ca003c005000e00fc038803b004a0d1c002803f0fe611940f7801d10c9001e002803f0076203c0038c490d2e19440074009800a00fc291800908ca00343f98071101e061c00b400d800a00fc0048465087e149c0a7851d068e0abc1a180cf0256163400688ed0052008403887f5009a00643f04029830e154c17f4021868e20443fe85af0033310c18f82b6801b001401f812b0012119445a87ed030e0032004c005007e149c0a785230a3a0d1c00b81870b5e002419d8019019e23b42c6880900e21fb425a86970d36313431285d10be900660c3880f00e212e434a88aa8013001400b8187007e148c1a3800910ca203c0e080588013001400b8187007e149c0a7851d068e0d0c067800910be20240e0806e8013163415781870012000c00c87d901061ff200cc593038a09f40148018801300141a3803f001201c401781c101a60082017c7e100d62102010c347000a00fc18f81c104de0bcc11087de8013061c0044017800a00fc293814f068e005c010812b10ce07043fa800300e2214c4088255012d0086002803f0a4e053c291834710ca07043f9800300e2166c4288097101d005e28e8017004100760a388b3000a007401f4021800a00fc29180251166051c00ec0e901f61fcc0a284b4802f23b4008c12b1169003e24b88aa80131fec0ad855d0b15001e12e8824800b005c013806302560014003805b004a0024414814900650026013802500c6001c02a83b5002e04ac002805b00820dbc00480f3001e16fc690811d0145003e4388041000a053c12d82f30d2e19444528347092e0044006c07110110026011802700820dbc2b3801700c604ac002800700b6024c0128055011a053c2ec80ef0a3a133c36982470012212a003c025002e009c095800500820dbc00383b3076a003404e80990a3a0a0c0c083d70f2a003c0b48011068e21c42df811d1a4100460208005029e004405e87ec8023005c09588b2801f01040028017029e096c095868900e200844048d1313b21a6437485e11165003601383b51b71001e0138025002e018c0958005078a001c3c6804e800f02740c68098800b009c011801700820dbc0318007001a001400785fd0326192c66585c7082a02a2007c00700c6005c020836f001e04dc054842702f214d420a8049059e36ba007c00d000e005c031812b00820dbc00782cf00220bb400e84ac8023005c00782cf00c6001c006801100820dbc095815f0b4600760f88168801f018c0068ceb00690016002800e8023128426882ec801f008c1b38063052218041d882c70b7a064c20284d1026d00162b3806302561764077800f02d203ac08783c5000a319449f8068801f02b41648179000612b40b3855a801b008c00380170bb201041b78413105204fc00685bf045a036c0188168801b008c00380630f2a20a4209804106de00340b48daf019a0b241f7806d086d0036011804106de005c00380630f2a20a414685d90ace07e4209813f001a17ec00e837f019602fc261400d88260b3c26f80b509a20c52003c01700820dbc006800f004a176426d8011005e17f40958169000e12741e4402f859e05a2008c00d027a005c17c834100fa037c14e400f801a01041b780170bf6003c05681710049003e01180170bb204ac00685fb0bfe003c03180e702a2192c27a83c4801f12fc13d849d0a850036020801706de018c007800d00220fbc0738cfb0092) (ReplayFast.packedGroup 4 0x5540b2818710ee0094455815907a602dc208819f0c8a10041124009800e05543f94007800a000c2f8803f0bbe148c023846302ca001c2d683c30a921faa003c003000a17c42ef8165008e061c3f183cb0c8e1ba404a840100c1000e002803f0006001c0aa88c10a4605041c983950fea12f414d893b01fa024c29d86ed10ce03a4005866b041e214c413818304a614044bc81ce800f0194001c00111120094002803f000204ac44380030fca03f400080e9028e2202001c0011102001401f80010256221c231852310fe104c03888010902001c04d8003012602841c281310d6e270443440038002001401f82c90006035c4214007800201c44008413000a00fc095888708c6148c43f814b105e150419783550dda1bbc34386930dae0e14149810d01260b24059811310ae1634074828717ee080443482f709750006002803f00120044006800f0012001401f88b50002053c2bd88a48003003c00488b5000e21c42eb8011000a00fc00987ed004a119400084af04ca202434b8479027608e433b805718ca02ec0e882271095004e0078009116a001c43885d7027201c44048297109631940014011801e0024003800506de00fc125825b029e004c00885d710e2017c45a8c65069a217c00181c10fd9004624d800f801204ac007825d103d)) (q (ReplayFast.packedGroup 2 0x2c099800d0df21bf4323862702da00e442b83ad03b210d4434815d032a09b4045400d8046002c0008007001220040018c85124216ac6b288688017001c000841311010026001847f0a92001401f80070002310427f86fd0212189c01c83ad02462202003c023000a00fc02981410012119400380030be2) (ReplayFast.packedGroup 1 0x128023000e159c002803d0006000401f887f0a9211fc004880100e21f94232802b016e221c41785d70686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24699 : (runProg 6 (evenMask 217) (s24699,get4 s24699 0) p24699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24699 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4773 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z6194 u98 98),Z1134,Z1134⟩,⟨Z2001,(R (R Z7578 u28 28) u98 98),Z2001,Z2001⟩,Z3263⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4852 u8 8) u42 42) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,Z6470,Z1327,Z1327⟩,(R u45 Z2397 45),Z3547⟩,⟨⟨(R Z507 u76 76),(R (R Z5373 u36 36) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z6660,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u60 (R u56 Z2646 56) 60),Z3886⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5982,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z7148,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2921 113),(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4793 u8 8) u43 43) u72 72) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,Z6274,Z1161,Z1161⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z7692 u28 28) u98 98),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3327⟩,⟨⟨Z281,(R (R Z4874 u8 8) u72 72),Z281,Z281⟩,⟨Z1353,(R Z6504 u28 28),Z1353,Z1353⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R Z559 u76 76),(R Z5448 u43 43),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),Z6696,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2743,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z957,Z6022,Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2993 u124 124),Z4362⟩⟩,⟨⟨⟨Z88,(R (R Z4813 u8 8) u72 72),Z88,Z88⟩,⟨Z1196,Z6380,Z1196,Z1196⟩,⟨(R u45 Z2304 45),Z7810,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3385⟩,⟨⟨(R Z321 u8 8),(R (R Z4903 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1389,(R Z6552 u98 98),Z1389,Z1389⟩,(R u49 Z2525 49),Z3688⟩,⟨⟨Z671,(R Z5553 u43 43),Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z6836 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2785,(R (R (R Z4025 u8 8) u43 43) u72 72)⟩,⟨⟨Z996,Z6070,Z996,Z996⟩,⟨Z1854,Z7506,Z1854,Z1854⟩,Z3045,(R Z4553 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4832 u8 8) u43 43) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,Z6420,Z1229,Z1229⟩,(R u109 Z2328 109),Z3496⟩,⟨⟨(R u65 Z446 65),(R (R Z5270 u36 36) u42 42),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z6592,Z1410,Z1410⟩,(R u49 Z2579 49),Z3861⟩,⟨⟨(R u80 Z806 80),(R (R (R Z5768 u36 36) u42 42) u43 43),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),Z7029,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2839 u103 103),(R Z4162 u42 42)⟩,⟨⟨Z1091,Z6134,Z1091,Z1091⟩,⟨Z1940,(R Z7529 u98 98),Z1940,Z1940⟩,(R Z3180 u64 64),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4777 u8 8) u42 42) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z6210,Z1140,Z1140⟩,⟨(R (R (R Z2052 u8 8) u36 36) u48 48),(R Z7584 u28 28),(R (R (R Z2052 u8 8) u36 36) u48 48),(R (R (R Z2052 u8 8) u36 36) u48 48)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z4858 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z6478,Z1335,Z1335⟩,(R u109 Z2412 109),Z3572⟩,⟨⟨Z512,(R (R Z5380 u36 36) u84 84),Z512,Z512⟩,⟨(R u93 Z1490 93),Z6668,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z907,(R Z5992 u98 98),Z907,Z907⟩,⟨(R u128 Z1645 128),(R Z7204 u28 28),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2939 113),(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4799 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1175,Z6352,Z1175,Z1175⟩,⟨(R Z2187 u98 98),(R Z7708 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3337⟩,⟨⟨Z291,(R (R (R (R Z4878 u8 8) u48 48) u72 72) u103 103),Z291,Z291⟩,⟨Z1357,(R Z6516 u28 28),Z1357,Z1357⟩,(R u113 Z2510 113),Z3639⟩,⟨⟨(R Z563 u76 76),(R Z5474 u42 42),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1506 29),(R Z6768 u28 28),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2754,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨Z979,Z6038,Z979,Z979⟩,⟨(R Z1735 u36 36),(R Z7348 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2998 u124 124),(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z6390,Z1200,Z1200⟩,(R u109 Z2315 109),Z3454⟩,⟨⟨Z340,(R Z5107 u103 103),Z340,Z340⟩,⟨Z1393,(R Z6560 u98 98),Z1393,Z1393⟩,(R u49 Z2530 49),Z3756⟩,⟨⟨(R u80 Z708 80),(R Z5608 u36 36),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),Z6946,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2795 56),(R (R (R Z4031 u8 8) u48 48) u72 72)⟩,⟨⟨Z1005,Z6082,Z1005,Z1005⟩,⟨(R Z1867 u98 98),(R (R Z7512 u28 28) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u60 Z3054 60),Z4620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4838 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6432,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u109 Z2356 109),Z3506⟩,⟨⟨Z459,(R Z5276 u36 36),Z459,Z459⟩,⟨(R (R Z1460 u76 76) u84 84),Z6608,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u49 Z2591 49),Z3874⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5788 u36 36),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z7083,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u56 Z2846 56),Z4187⟩,⟨⟨Z1108,Z6146,Z1108,Z1108⟩,⟨Z1966,Z7535,Z1966,Z1966⟩,(R u128 Z3195 128),(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4783 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,Z6220,Z1145,Z1145⟩,⟨Z2083,(R Z7635 u28 28),Z2083,Z2083⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z244,(R (R (R (R Z4862 u8 8) u36 36) u43 43) u72 72),Z244,Z244⟩,⟨Z1343,Z6488,Z1343,Z1343⟩,(R u128 (R u80 Z2471 80) 128),Z3591⟩,⟨⟨Z524,(R Z5388 u84 84),Z524,Z524⟩,⟨(R u93 Z1494 93),Z6680,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2713 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z929,Z6000,Z929,Z929⟩,⟨(R u128 Z1650 128),(R Z7227 u28 28),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u60 Z2959 60),Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R Z6360 u28 28),Z1183,Z1183⟩,⟨Z2235,(R Z7719 u28 28),Z2235,Z2235⟩,Z3357⟩,⟨⟨(R Z295 u72 72),(R (R (R (R Z4884 u8 8) u42 42) u48 48) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,(R Z6528 u28 28),Z1380,Z1380⟩,(R u113 Z2514 113),Z3645⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5489 u42 42) u48 48),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1510 29),Z6806,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2777,(R (R Z4013 u8 8) u72 72)⟩,⟨⟨(R Z984 u84 84),Z6054,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z7491 u98 98),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z3012,(R Z4442 u42 42)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4824 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1206,Z6404,Z1206,Z1206⟩,(R u109 Z2319 109),Z3460⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5193 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z6572,Z1400,Z1400⟩,(R u113 Z2550 113),Z3773⟩,⟨⟨Z722,(R (R Z5666 u36 36) u43 43),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6953,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2807,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z1042,Z6090,Z1042,Z1042⟩,⟨Z1871,(R Z7517 u28 28),Z1871,Z1871⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z4666 u42 42)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4842 u8 8) u42 42) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u93 Z1281 93),Z6442,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2360 109),Z3527⟩,⟨⟨Z491,(R Z5318 u84 84),Z491,Z491⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6616,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u113 Z2605 113),Z3878⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5939,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z7087,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u56 Z2853 56),Z4206⟩,⟨⟨Z1116,Z6154,Z1116,Z1116⟩,⟨Z1974,Z7542,Z1974,Z1974⟩,Z3211,(R (R (R Z4763 u8 8) u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4789 u8 8) u36 36) u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R Z6250 u28 28),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z7675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3318⟩,⟨⟨Z267,(R (R (R Z4868 u8 8) u72 72) u103 103),Z267,Z267⟩,⟨Z1347,(R Z6500 u28 28),Z1347,Z1347⟩,(R u49 Z2492 49),Z3615⟩,⟨⟨Z555,(R (R Z5407 u43 43) u84 84),Z555,Z555⟩,⟨(R u93 Z1498 93),Z6684,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2726 113),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R Z933 u84 84),Z6014,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7245 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2989,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4807 u8 8) u43 43) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z6368,Z1190,Z1190⟩,⟨(R Z2239 u108 108),(R Z7725 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3375⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4892 u8 8) u43 43) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1384 u28 28),(R Z6540 u98 98),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2519 113),Z3675⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5543 u36 36) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z6831 u28 28),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2781 u120 120),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨Z990,(R Z6062 u98 98),Z990,Z990⟩,⟨(R Z1814 u103 103),Z7497,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3041,Z4511⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1214 56),(R Z6412 u98 98),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u109 Z2323 109),Z3465⟩,⟨⟨Z406,(R Z5225 u36 36),Z406,Z406⟩,⟨Z1406,Z6584,Z1406,Z1406⟩,(R u113 Z2557 113),Z3830⟩,⟨⟨(R Z748 u16 16),(R (R Z5754 u36 36) u42 42),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R Z6984 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2835 u120 120),(R Z4126 u84 84)⟩,⟨⟨(R u93 Z1076 93),Z6118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z7522 u98 98),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4848 u8 8) u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z6458,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2364 109),Z3538⟩,⟨⟨Z503,(R (R Z5333 u42 42) u84 84),Z503,Z503⟩,⟨(R u29 Z1477 29),Z6624,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2615 113),Z3882⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5966,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z7093,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R (R u56 Z2862 56) u64 64),(R Z4257 u84 84)⟩,⟨⟨Z1124,Z6182,Z1124,Z1124⟩,⟨Z1984,Z7559,Z1984,Z1984⟩,(R Z3235 u64 64),(R (R Z4769 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,Z6198,Z1135,Z1135⟩,⟨Z2003,(R Z7580 u28 28),Z2003,Z2003⟩,(R u128 Z3293 128)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4853 u8 8) u43 43) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1329 u28 28),Z6472,(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u45 Z2398 45),Z3563⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5374 u36 36) u84 84) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),Z6662,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z3946 u42 42)⟩,⟨⟨Z883,Z5984,Z883,Z883⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7165,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2928 113),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4794 u8 8) u48 48) u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,Z6278,Z1165,Z1165⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z7694 u28 28) u98 98),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3328⟩,⟨⟨Z282,(R (R Z4875 u8 8) u72 72),Z282,Z282⟩,⟨Z1354,(R Z6510 u28 28),Z1354,Z1354⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R Z560 u76 76),(R Z5464 u36 36),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1503 29),Z6752,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u56 Z2748 56),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z959,Z6030,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7314,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2994 u124 124),Z4364⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4815 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6382,Z1197,Z1197⟩,⟨(R u45 Z2305 45),Z7835,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3388⟩,⟨⟨(R Z322 u8 8),(R (R Z5078 u36 36) u84 84),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1390,(R Z6554 u98 98),Z1390,Z1390⟩,(R u49 Z2526 49),Z3691⟩,⟨⟨(R Z692 u16 16),(R (R Z5559 u42 42) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),Z6876,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2786 u120 120),(R (R (R Z4026 u8 8) u43 43) u72 72)⟩,⟨⟨Z999,Z6072,Z999,Z999⟩,⟨Z1863,Z7508,Z1863,Z1863⟩,(R Z3046 u124 124),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4833 u8 8) u48 48) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6426,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u45 Z2337 45),Z3498⟩,⟨⟨(R u65 Z447 65),(R (R Z5271 u36 36) u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z6594,Z1411,Z1411⟩,(R u49 Z2587 49),Z3866⟩,⟨⟨(R u80 Z807 80),(R (R Z5772 u36 36) u42 42),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),Z7039,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 Z2841 56),(R Z4163 u42 42)⟩,⟨⟨Z1095,Z6136,Z1095,Z1095⟩,⟨Z1943,Z7531,Z1943,Z1943⟩,(R Z3181 u64 64),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4778 u8 8) u43 43) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z6214,Z1142,Z1142⟩,⟨Z2067,(R Z7585 u28 28),Z2067,Z2067⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z6480,Z1336,Z1336⟩,(R u109 Z2420 109),Z3574⟩,⟨⟨(R u12 Z513 12),(R (R Z5381 u36 36) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),Z6674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z908,Z5994,Z908,Z908⟩,⟨(R u80 Z1646 80),(R Z7205 u98 98),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2942,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4800 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1179,Z6354,Z1179,Z1179⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7709 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3339⟩,⟨⟨Z292,(R (R (R Z4881 u8 8) u72 72) u103 103),Z292,Z292⟩,⟨Z1358,(R Z6518 u28 28),Z1358,Z1358⟩,(R u113 Z2511 113),Z3641⟩,⟨⟨(R u12 Z567 12),(R Z5475 u43 43),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),Z6794,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2768,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z980,Z6046,Z980,Z980⟩,⟨(R (R Z1736 u36 36) u42 42),Z7390,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2999,Z4422⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4819 u8 8) u42 42) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,Z6392,Z1201,Z1201⟩,(R u109 Z2316 109),Z3455⟩,⟨⟨Z343,(R Z5148 u36 36),Z343,Z343⟩,⟨Z1394,(R Z6562 u98 98),Z1394,Z1394⟩,(R u49 Z2531 49),Z3763⟩,⟨⟨(R u80 Z709 80),(R (R Z5610 u36 36) u42 42),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1556 29),(R Z6948 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u56 Z2796 56),(R (R (R Z4032 u8 8) u48 48) u72 72)⟩,⟨⟨Z1008,Z6084,Z1008,Z1008⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7513 u28 28),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u60 (R u44 Z3055 44) 60),(R (R Z4625 u43 43) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4839 u8 8) u36 36) u72 72),Z139,Z139⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6434,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u109 Z2357 109),Z3510⟩,⟨⟨(R u12 Z460 12),(R (R Z5286 u43 43) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6610,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2602 113),Z3875⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5794 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z7084 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2847 56),Z4194⟩,⟨⟨Z1111,Z6148,Z1111,Z1111⟩,⟨(R Z1971 u98 98),Z7537,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u128 Z3197 128),(R (R (R Z4760 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z6226,Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z7637 u28 28),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z247,(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72),Z247,Z247⟩,⟨Z1344,(R (R Z6494 u28 28) u98 98),Z1344,Z1344⟩,(R u128 (R u80 Z2477 80) 128),Z3594⟩,⟨⟨Z550,(R Z5389 u84 84),Z550,Z550⟩,⟨(R u93 Z1495 93),Z6681,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2714 113),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R Z930 u84 84),Z6006,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z7240 u28 28),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2978,Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4804 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z6362 u98 98),Z1184,Z1184⟩,⟨(R Z2236 u108 108),(R Z7720 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4887 u8 8) u42 42) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1381 u28 28),(R Z6534 u98 98),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2515 113),Z3649⟩,⟨⟨Z618,(R Z5502 u48 48),Z618,Z618⟩,⟨(R u93 Z1527 93),(R Z6807 u28 28),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2778,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R Z985 u84 84),Z6056,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z7492,Z1799,Z1799⟩,(R Z3025 u43 43),Z4467⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4825 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 Z1208 56),(R Z6406 u28 28),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u109 Z2320 109),Z3462⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5198 u36 36) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,Z6578,Z1401,Z1401⟩,(R u113 Z2552 113),Z3826⟩,⟨⟨Z724,(R (R Z5667 u36 36) u48 48),Z724,Z724⟩,⟨(R u29 Z1566 29),Z6957,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2828,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6094,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z7518 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4668 u42 42)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4843 u8 8) u43 43) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R Z6450 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2361 109),Z3528⟩,⟨⟨Z492,(R (R Z5322 u48 48) u84 84),Z492,Z492⟩,⟨(R u29 Z1468 29),Z6618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7089,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u56 Z2856 56),Z4246⟩,⟨⟨Z1117,Z6156,Z1117,Z1117⟩,⟨(R Z1975 u98 98),Z7543,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z3232 u64 64),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z6258,Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z7680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3319⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4869 u8 8) u42 42) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1348,(R Z6501 u28 28),Z1348,Z1348⟩,(R u49 Z2497 49),Z3616⟩,⟨⟨Z556,(R Z5423 u103 103),Z556,Z556⟩,⟨(R u93 Z1499 93),Z6690,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2731,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z934,Z6016,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7285,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2990,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4808 u8 8) u48 48) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,Z6370,Z1192,Z1192⟩,⟨(R Z2240 u108 108),(R Z7730 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3378⟩,⟨⟨Z300,(R (R (R Z4893 u8 8) u43 43) u72 72),Z300,Z300⟩,⟨(R Z1385 u28 28),(R Z6546 u98 98),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2521 113),Z3677⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5545 u36 36) u43 43),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z6833 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2782 u120 120),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨Z992,(R Z6064 u98 98),Z992,Z992⟩,⟨(R Z1817 u103 103),(R Z7501 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3042,(R Z4527 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4829 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1216 56),Z6414,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u109 Z2324 109),Z3488⟩,⟨⟨(R u1 Z408 1),(R Z5237 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z6586,Z1407,Z1407⟩,Z2575,Z3854⟩,⟨⟨(R u80 Z755 80),(R Z5759 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),(R Z6986 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2836 u103 103) u120 120),Z4146⟩,⟨⟨(R u93 Z1077 93),Z6122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z7523 u98 98),Z1924,Z1924⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4752 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1299 93),Z6460,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2365 109),Z3540⟩,⟨⟨Z504,(R Z5339 u84 84),Z504,Z504⟩,⟨(R u29 Z1483 29),Z6654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2616 113),Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7107 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R (R u56 Z2864 56) u64 64),(R Z4258 u84 84)⟩,⟨⟨Z1128,Z6186,Z1128,Z1128⟩,⟨Z1987,Z7562,Z1987,Z1987⟩,(R u128 Z3242 128),(R (R Z4770 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4775 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z6200,Z1137,Z1137⟩,⟨Z2030,(R Z7582 u28 28),Z2030,Z2030⟩,(R u128 Z3294 128)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4854 u8 8) u48 48) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1330 u28 28),Z6474,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2409 109),Z3564⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5375 u36 36) u42 42) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z6664,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z894,(R Z5986 u28 28),Z894,Z894⟩,⟨Z1643,Z7176,Z1643,Z1643⟩,(R u113 Z2933 113),(R (R Z4288 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z6280,Z1167,Z1167⟩,⟨(R Z2185 u108 108),(R Z7706 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3333⟩,⟨⟨Z283,(R (R (R (R Z4876 u8 8) u42 42) u72 72) u103 103),Z283,Z283⟩,⟨Z1355,(R Z6512 u28 28),Z1355,Z1355⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R Z561 u76 76),(R (R Z5466 u36 36) u42 42),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1504 29),(R Z6753 u28 28),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u56 Z2749 56),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z960,Z6034,Z960,Z960⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z7332 u28 28),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,(R Z2995 u124 124),Z4388⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z6384,Z1198,Z1198⟩,⟨(R u45 Z2312 45),Z7844,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3451⟩,⟨⟨(R Z323 u8 8),(R Z5079 u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R Z6556 u98 98),Z1391,Z1391⟩,(R u49 Z2528 49),Z3733⟩,⟨⟨(R Z694 u16 16),(R (R Z5560 u43 43) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z6887,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2787,(R (R (R Z4027 u8 8) u43 43) u72 72)⟩,⟨⟨Z1001,Z6078,Z1001,Z1001⟩,⟨(R (R Z1865 u98 98) u108 108),Z7509,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z3047 u124 124),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4836 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6428,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R u45 Z2338 45),Z3501⟩,⟨⟨(R u65 Z452 65),(R (R Z5272 u36 36) u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z6596,Z1412,Z1412⟩,(R u49 Z2588 49),Z3868⟩,⟨⟨(R u80 Z813 80),(R (R Z5773 u36 36) u42 42),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),Z7054,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u56 Z2843 56),(R Z4167 u43 43)⟩,⟨⟨Z1101,Z6138,Z1101,Z1101⟩,⟨Z1945,Z7533,Z1945,Z1945⟩,(R Z3182 u64 64),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4779 u8 8) u48 48) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z6216,Z1143,Z1143⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7599,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4860 u8 8) u36 36) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z6484,Z1341,Z1341⟩,(R u109 Z2421 109),Z3575⟩,⟨⟨(R u12 Z517 12),(R (R Z5383 u42 42) u84 84),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1492 93),Z6676,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2682 49),(R (R (R Z3986 u8 8) u72 72) u84 84)⟩,⟨⟨Z926,Z5996,Z926,Z926⟩,⟨(R u128 (R u80 Z1648 80) 128),Z7207,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2946,Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4801 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,Z6356,Z1180,Z1180⟩,⟨Z2229,(R Z7710 u28 28),Z2229,Z2229⟩,Z3351⟩,⟨⟨Z293,(R (R (R Z4882 u8 8) u72 72) u103 103),Z293,Z293⟩,⟨Z1359,(R Z6520 u28 28),Z1359,Z1359⟩,(R u113 Z2512 113),Z3642⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5482 u43 43) u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1508 29),(R Z6795 u28 28),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2769,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z981,Z6048,Z981,Z981⟩,⟨Z1765,Z7489,Z1765,Z1765⟩,(R u60 Z3000 60),Z4426⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4820 u8 8) u43 43) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z6394,Z1203,Z1203⟩,(R u109 Z2317 109),Z3456⟩,⟨⟨(R Z347 u72 72),(R (R Z5150 u36 36) u42 42),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,(R Z6564 u98 98),Z1395,Z1395⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R u80 Z711 80),(R (R Z5611 u36 36) u43 43),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z6950,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u56 Z2797 56),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z1011 u28 28),Z6086,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1869 u108 108),(R Z7514 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 (R u44 Z3060 44) 60),(R Z4642 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z4840 u8 8) u72 72),Z141,Z141⟩,⟨Z1254,Z6438,Z1254,Z1254⟩,(R u109 Z2358 109),Z3512⟩,⟨⟨Z465,(R Z5313 u84 84),Z465,Z465⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6612,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u113 Z2603 113),Z3876⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5800 u42 42),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1595 93),(R Z7085 u98 98),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u56 Z2850 56),Z4196⟩,⟨⟨Z1112,Z6150,Z1112,Z1112⟩,⟨(R Z1972 u98 98),Z7540,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u128 Z3199 128),(R (R (R Z4761 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,Z6238,Z1147,Z1147⟩,⟨(R u109 Z2115 109),(R Z7638 u28 28),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z256,(R (R (R Z4866 u8 8) u36 36) u72 72),Z256,Z256⟩,⟨Z1345,(R (R Z6496 u28 28) u98 98),Z1345,Z1345⟩,(R u128 (R u80 Z2481 80) 128),Z3613⟩,⟨⟨Z551,(R (R (R Z5398 u42 42) u48 48) u84 84),Z551,Z551⟩,⟨(R u93 Z1496 93),Z6682,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2719 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z931 u84 84),Z6008,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z7243 u28 28),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2979,Z4334⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R Z6364 u98 98),Z1186,Z1186⟩,⟨(R Z2237 u108 108),(R Z7721 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3372⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4888 u8 8) u42 42) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1382 u28 28),(R Z6536 u98 98),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2516 113),Z3651⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5526 u43 43),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z6818 u28 28),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2779,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨(R Z986 u84 84),(R Z6058 u28 28),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z7493,Z1800,Z1800⟩,Z3037,Z4506⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4826 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1210 56),(R Z6408 u28 28),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u109 Z2321 109),Z3463⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5212 u36 36),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1402,Z6580,Z1402,Z1402⟩,(R u113 Z2553 113),Z3827⟩,⟨⟨(R Z745 u16 16),(R (R Z5681 u43 43) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R Z6971 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2831,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1065,Z6114,Z1065,Z1065⟩,⟨(R u109 Z1905 109),(R Z7519 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4686 u43 43)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4844 u8 8) u48 48) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R Z6454 u98 98),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2362 109),Z3531⟩,⟨⟨Z495,(R Z5331 u84 84),Z495,Z495⟩,⟨(R u29 Z1473 29),Z6620,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2613 113),Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5958,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7090,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u56 Z2859 56),Z4250⟩,⟨⟨Z1119,Z6162,Z1119,Z1119⟩,⟨(R Z1976 u98 98),Z7544,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z3233 u64 64),(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z35,Z35⟩,⟨Z1158,Z6262,Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z7682,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3320⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4870 u8 8) u43 43) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1349,(R Z6502 u28 28),Z1349,Z1349⟩,(R u49 Z2498 49),Z3617⟩,⟨⟨Z557,Z5434,Z557,Z557⟩,⟨Z1500,Z6692,Z1500,Z1500⟩,Z2734,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z936,Z6018,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7310 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2991,(R Z4342 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4811 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z6372,Z1193,Z1193⟩,⟨Z2241,(R Z7761 u98 98),Z2241,Z2241⟩,Z3382⟩,⟨⟨Z315,(R (R (R Z4896 u8 8) u48 48) u72 72),Z315,Z315⟩,⟨Z1386,(R Z6548 u98 98),Z1386,Z1386⟩,Z2522,Z3680⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5551 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z6834 u28 28),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2783 u120 120),(R (R (R Z4022 u8 8) u42 42) u72 72)⟩,⟨⟨Z993,Z6066,Z993,Z993⟩,⟨Z1850,Z7503,Z1850,Z1850⟩,Z3043,(R Z4531 u43 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1219 56),Z6416,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u109 Z2325 109),Z3489⟩,⟨⟨(R u65 Z434 65),(R Z5248 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6588,Z1408,Z1408⟩,(R u49 Z2576 49),Z3856⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5762 u36 36) u43 43) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1581 93),(R Z6987 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2837 u103 103) u120 120),Z4147⟩,⟨⟨(R u93 Z1082 93),(R Z6126 u28 28),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z7525 u98 98),Z1936,Z1936⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R Z4850 u8 8) u72 72),Z194,Z194⟩,⟨Z1304,Z6462,Z1304,Z1304⟩,Z2382,Z3543⟩,⟨⟨Z505,(R Z5343 u84 84),Z505,Z505⟩,⟨(R u93 Z1484 93),Z6656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2617 113),Z3884⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5978,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z7112,Z1637,Z1637⟩,(R (R u56 Z2866 56) u64 64),(R Z4260 u84 84)⟩,⟨⟨Z1132,(R Z6190 u28 28),Z1132,Z1132⟩,⟨Z1996,(R Z7567 u28 28),Z1996,Z1996⟩,(R u128 Z3244 128),(R (R Z4771 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z6204,Z1138,Z1138⟩,⟨(R u56 Z2033 56),(R Z7583 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z4857 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1333 u28 28),Z6476,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2411 109),Z3566⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5376 u36 36) u43 43) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),Z6666,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z906,(R Z5990 u98 98),Z906,Z906⟩,⟨(R u80 Z1644 80),(R Z7177 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2934 113),(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,Z6350,Z1172,Z1172⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7707 u28 28),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3335⟩,⟨⟨Z290,(R (R (R (R Z4877 u8 8) u43 43) u72 72) u103 103),Z290,Z290⟩,⟨Z1356,(R Z6514 u28 28),Z1356,Z1356⟩,(R u113 Z2509 113),Z3635⟩,⟨⟨(R Z562 u76 76),(R (R Z5467 u36 36) u43 43),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),Z6767,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u56 Z2750 56),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z962,Z6036,Z962,Z962⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z7345 u28 28),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2997,(R Z4391 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4817 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6386,Z1199,Z1199⟩,⟨(R u109 Z2314 109),Z7846,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨(R Z325 u8 8),Z5093,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1392,(R Z6558 u98 98),Z1392,Z1392⟩,(R u49 Z2529 49),Z3735⟩,⟨⟨(R Z695 u16 16),(R (R Z5566 u42 42) u43 43),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z6903,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2789 56),(R (R (R Z4030 u8 8) u48 48) u72 72)⟩,⟨⟨Z1002,Z6080,Z1002,Z1002⟩,⟨(R (R Z1866 u98 98) u108 108),Z7510,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R Z3049 u124 124),(R Z4593 u42 42)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4837 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6430,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u45 Z2339 45),Z3505⟩,⟨⟨Z455,(R Z5275 u36 36),Z455,Z455⟩,⟨Z1440,Z6606,Z1440,Z1440⟩,(R u49 Z2589 49),Z3873⟩,⟨⟨(R u80 Z819 80),(R (R Z5782 u36 36) u48 48),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1592 93),Z7082,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 Z2844 56),Z4186⟩,⟨⟨Z1107,Z6140,Z1107,Z1107⟩,⟨Z1948,Z7534,Z1948,Z1948⟩,Z3183,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4782 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,Z6218,Z1144,Z1144⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7625,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4861 u8 8) u36 36) u42 42) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,Z6486,Z1342,Z1342⟩,(R u109 Z2424 109),Z3589⟩,⟨⟨(R u12 Z518 12),(R (R Z5384 u43 43) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z6678,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2708 113),(R (R (R Z3988 u8 8) u72 72) u84 84)⟩,⟨⟨Z927,Z5998,Z927,Z927⟩,⟨(R u80 Z1649 80),Z7209,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u60 Z2947 60),Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4802 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z6358 u28 28),Z1181,Z1181⟩,⟨Z2232,(R Z7718 u28 28),Z2232,Z2232⟩,Z3352⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z4883 u8 8) u42 42) u43 43) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1360,(R Z6524 u28 28),Z1360,Z1360⟩,(R u113 Z2513 113),Z3644⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5483 u48 48) u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1509 29),Z6798,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2770,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z983 u84 84),Z6050,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1788 u36 36),(R Z7490 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u60 Z3006 60),Z4434⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4821 u8 8) u48 48) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1205 56),Z6402,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u109 Z2318 109),Z3458⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5155 u36 36),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,Z6570,Z1396,Z1396⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨(R u80 Z712 80),(R Z5615 u36 36),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z6951,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2804,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R Z1015 u28 28),Z6088,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7516 u28 28),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u60 (R u44 Z3066 44) 60),(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1255 29),Z6440,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2359 109),Z3524⟩,⟨⟨(R u12 Z471 12),(R (R Z5317 u36 36) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6614,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u113 Z2604 113),Z3877⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5935,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,Z7086,Z1606,Z1606⟩,(R u56 Z2852 56),Z4202⟩,⟨⟨Z1114,Z6152,Z1114,Z1114⟩,⟨(R Z1973 u98 98),Z7541,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z3209,(R (R (R Z4762 u8 8) u43 43) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z6246,Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z7639 u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3317⟩,⟨⟨Z265,(R (R (R Z4867 u8 8) u36 36) u72 72),Z265,Z265⟩,⟨Z1346,(R Z6498 u28 28),Z1346,Z1346⟩,(R u49 Z2490 49),Z3614⟩,⟨⟨Z554,(R (R Z5401 u42 42) u84 84),Z554,Z554⟩,⟨(R u93 Z1497 93),Z6683,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2720 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z932 u84 84),Z6010,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7244 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2982,Z4336⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4806 u8 8) u42 42) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z6366,Z1187,Z1187⟩,⟨(R Z2238 u108 108),(R Z7723 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3373⟩,⟨⟨Z298,(R (R (R (R Z4889 u8 8) u43 43) u48 48) u72 72),Z298,Z298⟩,⟨(R Z1383 u28 28),(R Z6538 u98 98),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2517 113),Z3671⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5542 u36 36),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z6823,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2780,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z988,(R Z6060 u28 28),Z988,Z988⟩,⟨Z1801,Z7495,Z1801,Z1801⟩,Z3038,Z4510⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4827 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,(R Z6410 u98 98),Z1212,Z1212⟩,(R u109 Z2322 109),Z3464⟩,⟨⟨(R Z352 u103 103),(R Z5216 u43 43),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1405,Z6582,Z1405,Z1405⟩,(R u113 Z2555 113),Z3829⟩,⟨⟨(R Z747 u16 16),(R Z5697 u43 43),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z6982 u28 28) u98 98),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2834 u103 103) u120 120),Z4122⟩,⟨⟨(R u93 Z1070 93),Z6116,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z7520 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4730⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4847 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),(R Z6456 u98 98),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2363 109),Z3536⟩,⟨⟨Z502,(R (R Z5332 u84 84) u103 103),Z502,Z502⟩,⟨(R u29 Z1474 29),Z6622,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5962,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z7091,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R u56 Z2861 56) u64 64),(R Z4254 u84 84)⟩,⟨⟨Z1122,Z6178,Z1122,Z1122⟩,⟨Z1983,Z7553,Z1983,Z1983⟩,(R Z3234 u64 64),(R (R (R Z4768 u8 8) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4792 u8 8) u42 42) u72 72) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z6270,Z1160,Z1160⟩,⟨Z2133,(R (R Z7689 u28 28) u98 98),Z2133,Z2133⟩,Z3321⟩,⟨⟨Z272,(R (R (R Z4871 u8 8) u48 48) u72 72),Z272,Z272⟩,⟨Z1350,(R Z6503 u28 28),Z1350,Z1350⟩,(R u49 Z2505 49),Z3619⟩,⟨⟨Z558,(R Z5436 u42 42),Z558,Z558⟩,⟨(R u29 Z1501 29),Z6694,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u56 Z2736 56),(R (R Z3999 u8 8) u72 72)⟩,⟨⟨Z941,Z6020,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2992,(R Z4346 u43 43)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4812 u8 8) u72 72),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1195,Z6378,Z1195,Z1195⟩,⟨(R u45 Z2297 45),Z7789,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3384⟩,⟨⟨Z320,(R (R (R Z4897 u8 8) u48 48) u72 72),Z320,Z320⟩,⟨Z1388,(R Z6550 u98 98),Z1388,Z1388⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5552 u42 42),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z6835 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2784 u120 120),(R (R (R Z4023 u8 8) u42 42) u72 72)⟩,⟨⟨Z995,Z6068,Z995,Z995⟩,⟨Z1851,Z7504,Z1851,Z1851⟩,Z3044,Z4546⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4831 u8 8) u42 42) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1222 u8 8),Z6418,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u109 Z2326 109),Z3495⟩,⟨⟨(R u65 Z440 65),(R (R Z5269 u36 36) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z6590,Z1409,Z1409⟩,(R u49 Z2578 49),Z3860⟩,⟨⟨Z776,(R (R Z5766 u36 36) u103 103),Z776,Z776⟩,⟨(R u93 Z1582 93),(R Z6988 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2838 u103 103) u120 120),(R Z4159 u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z6130 u98 98),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z7528 u98 98),Z1937,Z1937⟩,Z3158,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z6464,Z1307,Z1307⟩,(R u45 Z2396 45),Z3546⟩,⟨⟨(R Z506 u76 76),(R (R Z5345 u42 42) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z6658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2628,Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5980,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1639 128),Z7114,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2895 49),(R Z4266 u84 84)⟩,⟨⟨Z1133,(R Z6192 u28 28),Z1133,Z1133⟩,⟨Z1998,Z7572,Z1998,Z1998⟩,(R u128 Z3246 128),(R (R Z4772 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24699 ok24699)
