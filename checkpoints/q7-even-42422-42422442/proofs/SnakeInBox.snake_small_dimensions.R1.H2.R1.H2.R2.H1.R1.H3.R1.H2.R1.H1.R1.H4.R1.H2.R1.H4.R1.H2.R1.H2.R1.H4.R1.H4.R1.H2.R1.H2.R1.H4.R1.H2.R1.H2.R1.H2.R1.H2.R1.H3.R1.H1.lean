import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s41010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 129754184122456) (lf 57349)) (node (lf 56628540203047) (lf 117653516083264) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564847) (lf 9298239971626505338924) (lf 1564847) (lf 1564847)) (node (lf 128108608430249) (lf 140749300629512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 40133315338247) (lf 3211625) (lf 1108013059601662032) (lf 40133315338247)) (node (lf 11068532865973856059428) (lf 8264852992934283558928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527523827993837576) (lf 1080963973643763766) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856946257) (lf 96766553161742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 1134986279256612880) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030800529) (lf 7379454321087469649950) (lf 132503030800529) (lf 132503030800529)) (node (lf 65426915254295) (lf 698136016963354636) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913385) (lf 891795194960723990) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 810743594935025710) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 6715398561528040243240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 108862053597240) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1153055656032239652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1062957271447273528) (lf 1597575)) (node (lf 1384489) (lf 963880277192015939) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 900815587818078254) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943787) (lf 1098953083654373384) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 3539313) (lf 13490069641) (lf 13490069641)) (node (lf 103915460010125) (lf 6641611572038928285712) (lf 103915460010125) (lf 103915460010125)) (node (lf 15839297676) (lf 1135017065582231616) (lf 15839297676) (lf 15839297676)) (node (lf 141303419347121) (lf 738671706507608084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 792713258540826760) (lf 954870333990141982) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 6641611579735509680158) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 747682760227078164) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007731) (lf 8560036937906308562980) (lf 1007731) (lf 1007731))) (node (node (lf 1288081174635470870) (lf 1135002771931029550) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362543145) (lf 1134999473396121640) (lf 4362543145) (lf 4362543145)) (node (lf 7047258181) (lf 1062957274601717828) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 1071947978161717286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 140753058463800) (lf 9463472261)) (node (lf 128104447402149) (lf 1080980466318344227) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 8855401021365870575662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177957) (lf 8560027917512914272268) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957189) (lf 3473789) (lf 1140957189) (lf 1140957189)) (node (lf 11142112669538808283150) (lf 9297969740255699828752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 8855401035659521736776) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 1044916484390191124) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704687637) (lf 92369916002344) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 9297969747952281223198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 96768030367780) (lf 1810643) (lf 1810643)) (node (lf 1153060608667254972) (lf 90165322645540) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 8855220876281263800364) (lf 1564843) (lf 1564843)) (node (lf 16443547845) (lf 134148673929304) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1153049059096592422) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 1044943972181082182) (lf 2617368583)) (node (lf 3154468875) (lf 1135024766928781398) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 6051207674188580175886) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 900809545336029200) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 8855337954478412857360) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 129752774959212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 747680006884605974) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256632915856606773254) (lf 94562295316515) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772698647) (lf 8855337962174994251806) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 11812429880) (lf 2072797) (lf 2072797)) (node (lf 3162371) (lf 90165859713060) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 1008906378532118582) (lf 125906229469349) (lf 125906229469349)) (node (lf 1024061) (lf 1080958476085624876) (lf 1024061) (lf 1024061)) (node (lf 16577847527) (lf 738665111585325064) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 140750643134532) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 1071984266475061352) (lf 155655)) (node (lf 88859811120685952352403462) (lf 123158389325888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 7822230230848925761582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789159081) (lf 140746615619592) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79791760605864921497911300) (lf 3260781) (lf 1108019656671527000) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 6641584550441164013584) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657386792662171752) (lf 1098975075632054286) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 783713201077731358) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1080961229026295952) (lf 8855193846986918133790) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 85221547048972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 1044917583902015510) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220745) (lf 95662008434734) (lf 1220745) (lf 1220745)) (node (lf 1107986125593821334) (lf 6715425583125804515368) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876131) (lf 8255111224) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 96768163971110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3293509) (lf 108857557303352) (lf 1335443)) (node (lf 31338833174537) (lf 1080973874818842696) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 1080959575597252654) (lf 15369576645) (lf 15369576645)) (node (lf 68727060930661) (lf 1098953083654438920) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 7822203192758487072784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1949894) (lf 1135023662652096576) (lf 1949894) (lf 1949894)) (node (lf 1153054011731837104) (lf 8560027921910960783380) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3422740499) (lf 1008893184392585246) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 7822203200455068467230) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 891797948303196180) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 882802294994272292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 98966985769012) (lf 12819095695) (lf 12819095695)) (node (lf 499755) (lf 8265096200508301541416) (lf 499755) (lf 499755)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 882796791798988838) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 891820483728162884) (lf 11074117765)) (node (lf 97318121808009) (lf 1135023662652096579) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 819754092523339828) (lf 15503794375) (lf 15503794375)) (node (lf 16175177901) (lf 96766418944012) (lf 16175177901) (lf 16175177901))) (node (node (lf 95117487743115) (lf 92369916026920) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 7896026197850478526480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 9298239987019668127816) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1044916484390453268) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283283) (lf 963862690173468712) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 8264961087021922041886) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 90170356006948) (lf 1810525) (lf 1810525)) (node (lf 17248936127) (lf 1071946878650089508) (lf 17248936127) (lf 17248936127))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 7379508371979579588652) (lf 1400987) (lf 1400987)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 11811881016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 140750776565830) (lf 4765048839)) (node (lf 11611234443) (lf 1135030262339436640) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 8265096207105371308084) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058031) (lf 792723703900438542) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731956871) (lf 954842291477438480) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651726) (lf 8855391997673941401616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206597) (lf 738675560167014408) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 891809493309505558) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159251) (lf 954857684640038947) (lf 12282159251) (lf 12282159251)) (node (lf 65424633258023) (lf 8855392005370522796062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 11812429904) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1098968476817162276) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565637) (lf 1135007172595253302) (lf 125905692565637) (lf 125905692565637)) (node (lf 138551150149804) (lf 8265042159511796252716) (lf 138551150149804) (lf 138551150149804)) (node (lf 16577781927) (lf 747672308692598792) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1062958375522631750) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1071986465498316908) (lf 1106053)) (node (lf 127005875314855) (lf 138546787123235) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 9297969756748374245422) (lf 565315) (lf 565315)) (node (lf 1049465172316979368) (lf 8560172030501967134728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731907719) (lf 3244399) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125925) (lf 8264898028930557345808) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839325832) (lf 8855401025763917086774) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507192107241) (lf 891790796914212878) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956877) (lf 819741998096760862) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 6715389548831227346974) (lf 3557187603) (lf 3557187603)) (node (lf 135804116164759) (lf 96767426281486) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852466233) (lf 1098960780235833366) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269899) (lf 954858784151855150) (lf 1269899) (lf 1269899)) (node (lf 31339772813353) (lf 8855247895680004816936) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892515) (lf 134150821412920) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 1107982276497424422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 127550328799288) (lf 1409359877)) (node (lf 57728185999397) (lf 963886874261880867) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 8265042160611307880494) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429734148749317144620) (lf 792711609138135052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033287691) (lf 3506553) (lf 5033287691) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 9297942718657935556624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15973531790) (lf 1080987063388209216) (lf 15973531790) (lf 15973531790)) (node (lf 16577896691) (lf 8560036929110215540756) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1134996726899245086) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 9297942726354516951070) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 96767426347030) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 1044931881579905060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100797073) (lf 900818886352986164) (lf 15100797073) (lf 15100797073)) (node (lf 1007679) (lf 9298167911833444024360) (lf 1007679) (lf 1007679)) (node (lf 107598678076773038304034852) (lf 8255111248) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375389) (lf 91265371340838) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 1153030369411907652) (lf 13221798021)) (node (lf 792726454291169416) (lf 1008923970718318659) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466154191170060422) (lf 9297978767246163886132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 1071953477733564428) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611021453) (lf 756694357259911184) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221931) (lf 954842291477413904) (lf 131403519221931) (lf 131403519221931)) (node (lf 8929188018558074372242) (lf 8855446078252865290324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 738672806019235862) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 954849988058808350) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 140748495478820) (lf 8389369941) (lf 8389369941)) (node (lf 17181884606) (lf 7305793448880598712356) (lf 17181884606) (lf 17181884606))) (node (node (lf 88253503491431971867082756) (lf 100060054945846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 8855247897879028072492) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 792711608869699592) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 134152230699064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9003056051943247773766) (lf 13355786375)) (node (lf 15771984011) (lf 1135039055815114819) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 8855401024664405458996) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 738668409583337486) (lf 1958123) (lf 1958123))) (node (node (lf 10671480971) (lf 963877532305375248) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526737) (lf 9298122862643030704144) (lf 97318524526737) (lf 97318524526737)) (node (lf 990909030104334484) (lf 882790748243132424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896951) (lf 1062946279149895702) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429708439) (lf 1008900885470511148) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855638) (lf 9298122870339612098590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348688) (lf 127555160989800) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 1071946878650351652) (lf 3326211) (lf 3326211))) (node (node (lf 8412490009117514285188) (lf 109962102112320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 7047258153) (lf 96766150508552) (lf 7047258153) (lf 7047258153)) (node (lf 3457327) (lf 11811881040) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 891820483057057848) (lf 1597573)) (node (lf 8486322024707362447522) (lf 954873077803057187) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 8560181037701221892104) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342520453) (lf 3375473) (lf 11342520453) (lf 11342520453)) (node (lf 130304007577765) (lf 7822194185559232315408) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832672909) (lf 954873077803057216) (lf 14832672909) (lf 14832672909)) (node (lf 132507192074417) (lf 1153049057485979662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456911) (lf 900806791725080606) (lf 11879456911) (lf 11879456911)) (node (lf 92487031301390908245950482) (lf 7895981169550786134046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254360342678) (lf 1044920335231418382) (lf 135254360342678) (lf 135254360342678)) (node (lf 1693418338862694456) (lf 747687701855387684) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1279072875734794252) (lf 1008901980485607470) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 3825655849) (lf 954855485616947240) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 107762542051396) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 91264834273318) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 134148203937848) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 1008922871206674467) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670170696942895236) (lf 8265096203806836424750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484331) (lf 792723703766220812) (lf 16980484331) (lf 16980484331))) (node (node (lf 765696608578928779) (lf 3375485) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 8265096218100487585864) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1098975076034707476) (lf 16577880243) (lf 16577880243))) (node (node (lf 3556941843) (lf 783718705078321192) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864341) (lf 7822230222052832739358) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 85222218203158) (lf 1007709) (lf 1007709)) (node (lf 139104664527037) (lf 1107982276363206692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 963869282075574307) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 7379481350381815316524) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 127553751547992) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 140748629082150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 140750642348100) (lf 1543577607)) (node (lf 1044931881915957384) (lf 1080981571400237142) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259987013) (lf 1008905279020466228) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856897071) (lf 1098955282677432332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 25840603766799) (lf 819734301515366416) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 1134986279256588304) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 9076536757075279380502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 783720904101576748) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 1134993975837982750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421)) (node (lf 17249050849) (lf 891802891542118436) (lf 17249050849) (lf 17249050849))) (node (node (lf 99517413531813) (lf 954863182198366262) (lf 99517413531813) (lf 99517413531813)) (node (lf 499765) (lf 900814488306450476) (lf 499765) (lf 499765)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 107763951337540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 134148203937872) (lf 11208417415)) (node (lf 59926403964965) (lf 711647910256951312) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 9298239976024551850036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 9076536752677232869390) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 1080943082922598416) (lf 11745222791) (lf 11745222791)) (node (lf 132503030849681) (lf 6420223629252828135454) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098999269653250196) (lf 1044920334828765192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 891795194289520662) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 1135001675037114412) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 6420241649148895789096) (lf 135801968418983) (lf 135801968418983)) (node (lf 17181712604) (lf 135251742646390) (lf 17181712604) (lf 17181712604)) (node (lf 3482023) (lf 8781695104366632828964) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 116559171977280) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 7047028777) (lf 96766150770696) (lf 7047028777) (lf 7047028777)) (node (lf 3424565) (lf 134152230699088) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 130853695766616) (lf 90117)) (node (lf 56628003266567) (lf 123151745286179) (lf 56628003266567) (lf 56628003266567)) (node (lf 1564831) (lf 6715425586424339398702) (lf 1564831) (lf 1564831)) (node (lf 132506789388489) (lf 74772159856648) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 40134926016521) (lf 3309929) (lf 1099005860212703320) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 8855148803294062952464) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1135007169977516086) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913489) (lf 96766553358350) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 756694358199435294) (lf 44531361898509) (lf 44531361898509)) (node (lf 797232803100295312) (lf 7822176178857304195102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65426780905495) (lf 96767426265100) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 891795195497594902) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237141) (lf 819750794189783086) (lf 1237141) (lf 1237141)) (node (lf 855784546461073558) (lf 783718698434543656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925349) (lf 108859906113592) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 96768163774502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1071964470836232248) (lf 1204363)) (node (lf 31338833174565) (lf 963880284506996808) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 954858784151830574) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857723322538) (lf 1107960283043332104) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 110512261177481) (lf 3539315) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 6715398548333900709904) (lf 130304812884133) (lf 130304812884133)) (node (lf 15839494284) (lf 963886874261880896) (lf 15839494284) (lf 15839494284)) (node (lf 141303419314353) (lf 7305649324896429572116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1204243) (lf 963857187447791646) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 96767426330644) (lf 5973401685) (lf 5973401685)) (node (lf 1007723) (lf 9076545771971115532324) (lf 1007723) (lf 1007723))) (node (node (lf 1288081174635470862) (lf 819754099167117364) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11511056563710617616424) (lf 7822320299542938452008) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7047258149) (lf 108862053679174) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 1098969576328593446) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 1099008059235991608) (lf 11074084997)) (node (lf 97318121824393) (lf 1080980466318344259) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 9076536751577721241612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594852390) (lf 819734301314039824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839167571) (lf 9298122893429356281928) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 140747420925972) (lf 7852679221) (lf 7852679221))) (node (node (lf 10182981059645083369476) (lf 92363473551400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593222676) (lf 819741997895434270) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810587) (lf 90170355810340) (lf 1810587) (lf 1810587)) (node (lf 1139544861982818492) (lf 90165859516452) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368227) (lf 1008905279020490804) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 9297942734051098345516) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 135248185573464) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 107763951239224) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 1071965570347958342) (lf 4764852231)) (node (lf 7181033515) (lf 1080987063388209187) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 8855337974269622157364) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194347) (lf 792716007318929422) (lf 16175194347) (lf 16175194347))) (node (node (lf 96216999387275) (lf 900799095143686160) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 9298059812248247402512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726246480931749908) (lf 698134917183275016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513980628) (lf 747680007421476886) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777031044682629126) (lf 94568939257900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424767508519) (lf 9298059819944828796958) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 11812167736) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 1044925280483409956) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 1008913531129298998) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058221) (lf 1135001672419377196) (lf 12685058221) (lf 12685058221)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 108863462965318) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 1099005864239333480) (lf 548871)) (node (lf 100617059377319) (lf 131948912050211) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 7896017207143898185774) (lf 175926223028284) (lf 175926223028284)) (node (lf 1080992019110461640) (lf 7305793433487435923464) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9076897090125446414440) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 756683906530738192) (lf 97318390292621) (lf 97318390292621)) (node (lf 127556839325892) (lf 8265096208204882935862) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657386792662171728) (lf 140749300678670) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851340) (lf 810737553727979550) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1080961228892078224) (lf 9297915704756752678942) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038389123694614) (lf 1044920335097200652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986683961) (lf 1107967979624726550) (lf 7986683961) (lf 7986683961))) (node (node (lf 10067542152) (lf 900815593925050414) (lf 10067542152) (lf 10067542152)) (node (lf 1107989974220062870) (lf 810740296198815784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925351) (lf 127553751547960) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 96768164036646) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1044943972181000248) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1135017068199903304) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 1135002771931004974) (lf 13490495621) (lf 13490495621)) (node (lf 62129722662957) (lf 140746615881736) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7895990169053459496976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1622158) (lf 1008923970718318656) (lf 1622158) (lf 1622158)) (node (lf 1153054011731804336) (lf 792724803814735892) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 7895990176750040891422) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 1044920335634071572) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675216444) (lf 891809494249029668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 855771350710796430) (lf 98960543318068) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 8265105207707556298792) (lf 1007677) (lf 1007677)) (node (lf 7852564549) (lf 1062958374113345606) (lf 7852564549) (lf 7852564549)) (node (lf 3162391) (lf 891803991053746214) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 891820484265033796) (lf 13221601413)) (node (lf 128104984289445) (lf 1135023667417153620) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 7822239241346715402292) (lf 13490512007) (lf 13490512007)) (node (lf 16980484325) (lf 96766419140620) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 98966985793588) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 8264961079325340647440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309215443) (lf 8265105231896812109908) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 1098959680724205588) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925125) (lf 1008898681950502947) (lf 12147925125) (lf 12147925125)) (node (lf 103915996881045) (lf 8855256897381701435422) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321749) (lf 90170356072484) (lf 6510321749) (lf 6510321749)) (node (lf 16577847487) (lf 1098968476816965668) (lf 16577847487) (lf 16577847487))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295240175770) (lf 7822230229749414133804) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047274567) (lf 1099005862830047336) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 127555160834104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1044943972181147718) (lf 9597689991)) (node (lf 15772000427) (lf 1135030259721961539) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 8855392017465150701620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974511) (lf 738668407972724750) (lf 1974511) (lf 1974511))) (node (node (lf 10671497359) (lf 963849490866135056) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 9298113855443775946768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 747682759421771784) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 96767090229270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642899) (lf 963864889196724268) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 9298113863140357341214) (lf 65424633159703) (lf 65424633159703)) (node (lf 12986944728738600517712) (lf 11812429912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 1107975676206120996) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436549) (lf 1135007169977540662) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 747672310840082440) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 1071965574777389126) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 140753327489132) (lf 1138821)) (node (lf 100617059360903) (lf 138549404860480) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 819750793988456494) (lf 581699) (lf 581699)) (node (lf 1080992019110232232) (lf 1153029265873731592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 130303739125901) (lf 130303739125901)) (node (lf 127556839309448) (lf 9298122883533751631926) (lf 127556839309448) (lf 127556839309448)) (node (lf 141303419363565) (lf 78071231807502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97316511015053) (lf 89620801388574) (lf 97316511015053) (lf 97316511015053)) (node (lf 7717953587) (lf 774706001621647390) (lf 7717953587) (lf 7717953587)) (node (lf 135804116066455) (lf 85221681070094) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 9003056025554968707094) (lf 7047159865) (lf 7047159865))) (node (node (lf 156134677839884) (lf 963865983540641827) (lf 156134677839884) (lf 156134677839884)) (node (lf 3825655861) (lf 9297969753449839362088) (lf 3825655861) (lf 3825655861)) (node (lf 1990891) (lf 17181139000) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 140749300875302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 134148203872312) (lf 2483101701)) (node (lf 57727112224777) (lf 963886879429279828) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369674949) (lf 8855337970971087274030) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091627) (lf 6051198665889813790732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 6715425569931664982032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1135030259721961536) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 96766955814932) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1134993975838007326) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691792317210438565960) (lf 85222217941014) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224719069) (lf 1062946280089419812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843345) (lf 954862087988478004) (lf 1843345) (lf 1843345)) (node (lf 417835) (lf 6641611587432091074604) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 127553751547984) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 1044926379995037734) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 107758045757508) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 1008923977362178134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 900818886352961588) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 1098975075497836556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 774708755769425936) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155303) (lf 963849490866372624) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 738672807629848598) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 1080956280485314600) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319574692) (lf 963857187447767070) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 96768164585510) (lf 761941) (lf 761941)) (node (lf 17181819070) (lf 882795692287361060) (lf 17181819070) (lf 17181819070))) (node (node (lf 88255274378863047984037892) (lf 900819985864613942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532541) (lf 9297969755648862617644) (lf 532541) (lf 532541)) (node (lf 7986798663) (lf 792714907404632072) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 135251742343224) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 9076843028238220197958) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 6420178585559972954128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9298122882434240004148) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 738668410120208398) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 8855446040869469945872) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364884) (lf 891797947497889800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 1071953478404653078) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1008900880973979692) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 8855446048566051340318) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457315920) (lf 129754184507500) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 1107975676206186532) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 109955995164736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 8855392013067104190508) (lf 4228309039) (lf 4228309039)) (node (lf 7584161865) (lf 882802293115224072) (lf 7584161865) (lf 7584161865)) (node (lf 3506479) (lf 127555160834128) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 107757508788280) (lf 1138823)) (node (lf 8486285992611741450374) (lf 954873083104755784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 9002902895471056437256) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511117) (lf 7895981161854204739600) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906414733) (lf 963880277192015936) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363505) (lf 675621313871790100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940489) (lf 900827138461597726) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 8264916051025648255006) (lf 12282405043) (lf 12282405043)) (node (lf 135254360244374) (lf 1062934733740933134) (lf 135254360244374) (lf 135254360244374)) (node (lf 1693418338057388088) (lf 7231871364596804927524) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302559) (lf 1008913530592428078) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 963862685005905960) (lf 35737953542185) (lf 35737953542185)) (node (lf 8929278100447367282850) (lf 107762542116932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 91265371144230) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 135247849783352) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 1008922875703066708) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 738667308461096972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 7896017190651223769104) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271053890756680) (lf 8855392028460266979400) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16309182643) (lf 140749300727828) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704425491) (lf 810740302842593320) (lf 5704425491) (lf 5704425491)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 1153060609204256988) (lf 140749300858916) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 7822203208151649861676) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 127551604064344) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 1044926379995103270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 1044942872669519940) (lf 2617319431)) (node (lf 1044931881915941000) (lf 1135024762163740707) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 40136939708425) (lf 1080962874132135988) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648379043718709350) (lf 140746884055052) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 25840603750411) (lf 89619861864464) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 7822320286348798918672) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 9298239994716249522262) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1153011674626949142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832446984211) (lf 810742494416699427) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098981675319459988) (lf 7822320294045380313118) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980386013) (lf 91269867700262) (lf 16980386013) (lf 16980386013)) (node (lf 17248952545) (lf 891802892078989348) (lf 17248952545) (lf 17248952545))) (node (node (lf 95119098552453) (lf 963870386754863158) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 954857684640202796) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 792723703497785352) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 107763951403076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 135247849783376) (lf 13355901063)) (node (lf 59926403964941) (lf 7379409277394614468624) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745161) (lf 900819985864589366) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958063) (lf 1153011674090078222) (lf 1958063) (lf 1958063))) (node (node (lf 11745353871) (lf 1080953530431176720) (lf 11745353871) (lf 11745353871)) (node (lf 97318390276241) (lf 6641584558137745408030) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 82468741251094) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 1135001672419401772) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 6641602578033813061672) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 135251742384246) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 9003056033251550101540) (lf 3514795) (lf 3514795))) (node (node (lf 25841275035655) (lf 116553870237760) (lf 25841275035655) (lf 25841275035655)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 108807456308923179341512744) (lf 1044931879700856840) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 135251742343248) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 135251742343256) (lf 155653)) (node (lf 88859811084653856798556166) (lf 123156241842240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 810743594733699118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789388457) (lf 74772696727560) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9740061023700435124228) (lf 3178861) (lf 1108013059601662040) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 9297870661063897497616) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 7896107283534492270646) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722695761) (lf 96766553423886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080961229026328744) (lf 7895963155152276619294) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151174) (lf 96766419492876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 8560181045397803286550) (lf 7986913337) (lf 7986913337))) (node (node (lf 10134659209) (lf 95661806960675) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220161190) (lf 8264925063722461151272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990885) (lf 10402529336) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 882802295128490022) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1098986069003108408) (lf 1335435)) (node (lf 22542605918217) (lf 1008916274136809539) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 963865983540789294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 140746615816200) (lf 1941613) (lf 1941613))) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 130303739076749) (lf 783705504295010320) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137633420) (lf 1008922871206674496) (lf 129757137633420) (lf 129757137633420)) (node (lf 1153054011731837160) (lf 738671708118220820) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 963877533244899358) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 783713200876404766) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 96766956363796) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 819754092724666420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516157) (lf 7896107275837910876200) (lf 516157) (lf 516157)) (node (lf 7852630117) (lf 108862053744710) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 1107976775717552166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 1108019656671526968) (lf 13221568645)) (node (lf 128104984289447) (lf 1080980471888609364) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517101) (lf 1153011673955860492) (lf 16980517101) (lf 16980517101))) (node (node (lf 3020005381) (lf 3539325) (lf 3020005381) (lf 3020005381)) (node (lf 11142328842320922066958) (lf 7379517363785671557136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 8855446071655795523656) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 891794095985967124) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147925139) (lf 900812295390167080) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 17249001711) (lf 1044925280483213348) (lf 17249001711) (lf 17249001711))) (node (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 6715425585324827770924) (lf 1466539) (lf 1466539)) (node (lf 15369543845) (lf 17181139032) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 108863462883384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 1098987168514834502) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 1080987063388209219) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 9298059832039456702516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 675618014800035854) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715651750) (lf 7896161305839299887120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 698136016694919176) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 8560036930209727168534) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044238822162438) (lf 900814494413422636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424767508503) (lf 7896161313535881281566) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338079) (lf 107763951951940) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 1062939679261327396) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 1080963977066709046) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 7822320301741961707564) (lf 16980091061) (lf 16980091061)) (node (lf 16040911015) (lf 1153011673687425032) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 108863463030854) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 1108013063494090856) (lf 548883)) (node (lf 127005338443943) (lf 131952334995520) (lf 127005338443943) (lf 127005338443943)) (node (lf 175926223028280) (lf 8264952088618760306734) (lf 175926223028280) (lf 175926223028280)) (node (lf 1080992019110461608) (lf 882780299124572168) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740205152083120300038) (lf 3162479) (lf 1153055660595642472) (lf 9740205152083120300038)) (node (lf 130304007577771) (lf 7822176171160722800656) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514207752328) (lf 9298113876334496874550) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792662138960) (lf 78070694739982) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851336) (lf 810734798842003486) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1062934733606715404) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597337) (lf 1044917583902081046) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302683) (lf 900827139535339566) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 7822230227550390878248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 129752774836280) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1044931881714122790) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1098987168514752568) (lf 1089541)) (node (lf 57727112241161) (lf 1135017065582231619) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822320302841473335342) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930605) (lf 1153049057083326472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 8264925050528321617936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15973531790) (lf 1080981565829988416) (lf 15973531790) (lf 15973531790)) (node (lf 1153054011597586608) (lf 747678907372978196) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14161191059) (lf 1080953531370700830) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 8264925058224903012382) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 738675561106538518) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 96768029753380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302673) (lf 900818886352863267) (lf 1302673) (lf 1302673)) (node (lf 516147) (lf 9298122875837170237480) (lf 516147) (lf 516147)) (node (lf 7852564517) (lf 140750776918086) (lf 7852564517) (lf 7852564517)) (node (lf 3211543) (lf 891803991590617126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 8560181070686570725444) (lf 11074183301)) (node (lf 128104447385737) (lf 1008923970718318627) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 96766419206156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 734173610343907344) (lf 11610988683) (lf 11610988683)) (node (lf 97318524510375) (lf 9297978747454954586128) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 8855401042256591503444) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 6125057705276382412822) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295408773) (lf 1008898686447255592) (lf 14295408773) (lf 14295408773)) (node (lf 134702859460773) (lf 9297978755151535980574) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 1044925283906158628) (lf 8389402717) (lf 8389402717)) (node (lf 17181884654) (lf 1107975676205924388) (lf 17181884654) (lf 17181884654))) (node (node (lf 29140078338053) (lf 100059853537315) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548349) (lf 7896017206044386557996) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 129754184122424) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 1098987168514900038) (lf 10134560903)) (node (lf 11745452171) (lf 1135030264486920288) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 7231862345302922264590) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 963859940119330832) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8265105194513416765456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 96767426232328) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 96767090294806) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546503) (lf 963864884029186092) (lf 10671546503) (lf 10671546503)) (node (lf 93694038668630720082395158) (lf 8265105202209998159902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12986944728738600517712) (lf 11812167768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 140748494864420) (lf 3293443) (lf 3293443))) (node (node (lf 6641602578041397330052) (lf 1135014320695902262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 9298059827641410191404) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1107994371796418630) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 140753864360052) (lf 1204357)) (node (lf 127005875364007) (lf 138546787147840) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 7379517380278345973806) (lf 614467) (lf 614467)) (node (lf 1080992018976014504) (lf 891787498379329544) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13490004103) (lf 3309935) (lf 13490004103) (lf 13490004103)) (node (lf 103915728511141) (lf 6641602564839673528336) (lf 103915728511141) (lf 103915728511141)) (node (lf 1486246156182241290) (lf 8855446061760190873654) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192107185) (lf 1044913185855504398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731956873) (lf 86865915412510) (lf 9731956873) (lf 9731956873)) (node (lf 3691405331) (lf 7379472335485979164702) (lf 3691405331) (lf 3691405331)) (node (lf 135254360342726) (lf 85221681266702) (lf 135254360342726) (lf 135254360342726)) (node (lf 1693418338862825560) (lf 9076843001849941131286) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 156136825651220) (lf 963865983540813870) (lf 156136825651220) (lf 156136825651220)) (node (lf 35737953558569) (lf 7379517376979811090472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925283) (lf 17180876856) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 882796790993584166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 135247849717816) (lf 4630585349)) (node (lf 57728185999369) (lf 963886874261880899) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295801989) (lf 9298059828740921819182) (lf 14295801989) (lf 14295801989)) (node (lf 16175177963) (lf 6051207673089068548108) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 810727102059282448) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1135039055815114816) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 96766956011540) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1135014319085289502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 810734798640676894) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 82471626932246) (lf 778333) (lf 778333)) (node (lf 141304224719037) (lf 1071953479344177188) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15033680016) (lf 954862082686738484) (lf 15033680016) (lf 15033680016)) (node (lf 11585104751533025017898) (lf 6715398563727063498796) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16443580645) (lf 129752774836304) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 1098969576328790054) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1044942872669454404) (lf 1105927)) (node (lf 8560081976655523119240) (lf 1080981565829988387) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 954862082686713908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 140749300662284) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 810737552788455440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1008885487811166224) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369429) (lf 9298239993616737894484) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 738672808166719510) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 1008893184392560670) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1024093) (lf 91269867438118) (lf 1024093) (lf 1024093)) (node (lf 16510730430) (lf 882795692824231972) (lf 16510730430) (lf 16510730430))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 819749694476828716) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 666607517010395144) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 17181311032) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 9003083073541012045894) (lf 11208351879)) (node (lf 1417261) (lf 6641539514444890226704) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 8855446060660679245876) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 8560027918612425900046) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 1008885487811190800) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524493969) (lf 9298167898639304491024) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098995421161226388) (lf 85221278613512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 1107982275423682582) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 9298167906335885885470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401323098192) (lf 130853696135278) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3416479) (lf 140748494929956) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 109964249595968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 7584161833) (lf 891809492369981448) (lf 7584161833) (lf 7584161833)) (node (lf 3309875) (lf 129754184122448) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 107758045659192) (lf 1204359)) (node (lf 8486322021408760414342) (lf 954873077803057219) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 74772696924168) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812916909) (lf 8264916043329066860560) (lf 130304812916909) (lf 130304812916909)) (node (lf 15839494340) (lf 1008916274136809536) (lf 15839494340) (lf 15839494340)) (node (lf 141303419347177) (lf 6125057704176870785044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879456909) (lf 954852741804097566) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8855211861385427648542) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 698140415546802196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693417238545760312) (lf 747687703466000420) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1288063580368977934) (lf 1080959575597105187) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362543157) (lf 1008898681950699560) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 107760394633284) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1044926379994841126) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1099005860212703288) (lf 4630683653)) (node (lf 97318121824421) (lf 1008922871206674499) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504451858498) (lf 9298113871936450363438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726061) (lf 738667310071709708) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957195) (lf 3416479) (lf 1140957195) (lf 1140957195)) (node (lf 34637770711055) (lf 8264952072126085890064) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513262256791027728) (lf 9298113886230101524552) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1108019665060905138) (lf 891794094777892884) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3556941829) (lf 819747502097350696) (lf 3556941829) (lf 3556941829)) (node (lf 93089501971846011145191444) (lf 8264952079822667284510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007711) (lf 1062934734277804054) (lf 1007711) (lf 1007711)) (node (lf 1153060609204256956) (lf 882795691481956388) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 352291) (lf 963869282075697204) (lf 352291) (lf 352291)) (node (lf 1548443) (lf 7895990184446622285868) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 129752774836312) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1062940778773020710) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 140750642413636) (lf 4764803079)) (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1135006070465888308) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503521126143666995246) (lf 140746884251660) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25840603750407) (lf 79169334018064) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 7896107262643771342864) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 9298240000213807661152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 792724803948953622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 1044926383417786406) (lf 1810645) (lf 1810645)) (node (lf 141304224686305) (lf 8560181053094384680996) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125905692598437) (lf 963870381587324982) (lf 125905692598437) (lf 125905692598437)) (node (lf 499757) (lf 963864884029161516) (lf 499757) (lf 499757)) (node (lf 15638257863) (lf 738665109437841416) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 1044942877501489220) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3391845) (lf 17180590160) (lf 13356032135)) (node (lf 59926403915789) (lf 7822131135164449013776) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 954863182198341686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1974385) (lf 792724803412082702) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 1080943082922860560) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030833321) (lf 6715371534432717832222) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426915254343) (lf 1107970729612066824) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 82469278122006) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488007) (lf 810743593928343587) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 774711499179786280) (lf 105015642742935) (lf 105015642742935)) (node (lf 827427) (lf 17181311131) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567))) (node (node (lf 30239321546759) (lf 117653516058659) (lf 30239321546759) (lf 30239321546759)) (node (lf 1564855) (lf 8855446056262632734764) (lf 1564855) (lf 1564855)) (node (lf 132506789404873) (lf 1071953477465128968) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 17181311056) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 17181311064) (lf 548869)) (node (lf 88859811120682653817520134) (lf 123151745310784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 7379508373079091216430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108474212521) (lf 1044909887320424456) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205138888510980100) (lf 3195245) (lf 140753058463832) (lf 9740205138888510980100)) (node (lf 11068532865973856010252) (lf 6420223621556246741008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577312605488510992464) (lf 1044931880103510030) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 783715955963707422) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080961229026328720) (lf 8264898036627138740254) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103366625961301253300994070) (lf 85221546852364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 82469278318614) (lf 7986815065) (lf 7986815065))) (node (node (lf 1237129) (lf 95668450885678) (lf 1237129) (lf 1237129)) (node (lf 1107989974220161174) (lf 9297942731852075089960) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876163) (lf 10402594872) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 891809494383247398) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3260741) (lf 108857020432440) (lf 1597579)) (node (lf 57727112241189) (lf 1008916280780783688) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295834821) (lf 1008901980485582894) (lf 14295834821) (lf 14295834821)) (node (lf 68727060930667) (lf 1044909887320686600) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884109) (lf 7379481334988652527632) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 1080980466318344256) (lf 16040648847) (lf 16040648847)) (node (lf 1085498367919587504) (lf 738671708655091732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422724115) (lf 1008893184392323102) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7379481342685233922078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 85222083723284) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347548) (lf 96768029556772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546511) (lf 98960341893155) (lf 10671546511) (lf 10671546511)) (node (lf 499763) (lf 8265042157312772997160) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 108859906261062) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 140748628885542) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 140753863868472) (lf 10000375941)) (node (lf 128104447402121) (lf 1135023665269669972) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 9298167915131978907694) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091565) (lf 792724803277864972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 7822239221555506102288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 9298167929425630068808) (lf 16309199059) (lf 16309199059)) (node (lf 8389566565) (lf 8560181044298291658772) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295408787) (lf 954855490918711336) (lf 14295408787) (lf 14295408787)) (node (lf 134702322573477) (lf 7896026205547059920926) (lf 134702322573477) (lf 134702322573477)) (node (lf 14765670554) (lf 891802896575283236) (lf 14765670554) (lf 14765670554)) (node (lf 17249001663) (lf 1062939679261130788) (lf 17249001663) (lf 17249001663))) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 810742495222071340) (lf 1466523) (lf 1466523)) (node (lf 1892455) (lf 17180876888) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 11811815480) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 1107994367903793222) (lf 4764917767)) (node (lf 11745468587) (lf 1135030259721961507) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 7896161325630509187124) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 6125057700878335901710) (lf 16175194343) (lf 16175194343))) (node (node (lf 96216999387271) (lf 954842291477176336) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 8265096187314162008080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117112149942421) (lf 698139315229851656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513849524) (lf 96767090032662) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 900827139401121836) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 8265096195010743402526) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054815) (lf 108863463579718) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 1071946878650286116) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 1080963973643788342) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 7896107278036934131756) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 792724803009429512) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 1044943977013116998) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 140753059053672) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 131948912074816) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 8855247898978539700270) (lf 175926223011896) (lf 175926223011896)) (node (lf 8855486620552901755048) (lf 882780299661443080) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9740205152083120300036) (lf 3211631) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 95119232770189) (lf 7895963147455695224848) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 8265105215404137693238) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657386792527921232) (lf 140747018272782) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 1062931982679998486) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269907) (lf 954858784151683107) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 8264952085320225423400) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 130852286480440) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 1098975077242667046) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3211591) (lf 5906235448) (lf 872488965)) (node (lf 31338833158153) (lf 1135017070347386952) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 7896107279136445759534) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429788193594314408036) (lf 9076897037348888281096) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486540) (lf 8855220860888101011472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1949838) (lf 1135024762163740736) (lf 1949838) (lf 1949838)) (node (lf 111830139851395719213236274) (lf 747678907909849108) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 1080950779504255006) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 8855220868584682405918) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 747682760361295894) (lf 5973385289) (lf 5973385289)) (node (lf 114852565098911132447113276) (lf 96768029818916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843359) (lf 900818892459933748) (lf 1843359) (lf 1843359)) (node (lf 516139) (lf 8855446054063609479208) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 10402594896) (lf 6778560549) (lf 6778560549)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 128104984289417) (lf 1008923975214694486) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430036103) (lf 8855256909476329340980) (lf 14430036103) (lf 14430036103)) (node (lf 15906676909) (lf 1044931879969292300) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 711647910458277904) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510351) (lf 900799095143661584) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309182611) (lf 9298122900026426048596) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 792723704437309462) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295670933) (lf 1008898681950724136) (lf 14295670933) (lf 14295670933)) (node (lf 134702322458773) (lf 900806791725056030) (lf 134702322458773) (lf 134702322458773)) (node (lf 794717) (lf 1062939682415673380) (lf 794717) (lf 794717)) (node (lf 140753999085758) (lf 140748494667812) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 55528894341157) (lf 100066497396790) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 7449927751) (lf 792710509358055432) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 130853695766584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 140750776631366) (lf 11208302727)) (node (lf 15772016811) (lf 1135039058432458864) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 8265105214304626065460) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194287) (lf 7305649321597894688782) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 963849490866397200) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526761) (lf 8855401004873196158992) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364932) (lf 85221278416904) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1044931880640380950) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 1008900880973791267) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 8855401012569777553438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348696) (lf 127555161251944) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 1044925280483475492) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113757855906) (lf 109955995140131) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 7896161321232462676012) (lf 4362592303) (lf 4362592303)) (node (lf 62129454227529) (lf 1153012773199069192) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 140750777352262) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 140753998577782) (lf 1335429)) (node (lf 6715398561535624495238) (lf 138551552344128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 891787498916200456) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 3342703) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 774698305040252944) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611397) (lf 9298167919530025418806) (lf 15906611397) (lf 15906611397)) (node (lf 141303419363561) (lf 1107963581578215438) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 97316511015049) (lf 900809546275553310) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717969971) (lf 7822194193255813709854) (lf 7717969971) (lf 7717969971)) (node (lf 118211594469526) (lf 85221681332238) (lf 118211594469526) (lf 118211594469526)) (node (lf 1693418338862825528) (lf 792724804888477732) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 156136825651212) (lf 1008901984982138926) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362543159) (lf 8264961092519480180776) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 891820488761327684) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 891803990382542886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 127550328864824) (lf 1409392645)) (node (lf 10920940896786378440740) (lf 963886881576763476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15369543813) (lf 7896161322331974303790) (lf 15369543813) (lf 15369543813)) (node (lf 132507057873069) (lf 6125057699778824273932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 7896161336625625464904) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 1044931880506163220) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 7379508364282998194206) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 882790749182656534) (lf 761939) (lf 761939)) (node (lf 141304224653501) (lf 1098975077108449316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 1564861) (lf 783720897457799212) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 134150821412944) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1107976775717748774) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1098986069003206724) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1080981565829988419) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964805) (lf 963869282075672628) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929839) (lf 76971719983116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 1080943082922835984) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610181) (lf 8855446079352376918102) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 8560027923010472411158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 783720896249823267) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098977826827436180) (lf 1080950779504230430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045)) (node (lf 17249050865) (lf 8560172045895129923620) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414894044026257412) (lf 954863187500105782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 6912794663) (lf 675614716265152520) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 891820490170613828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 127550328864848) (lf 13355835527)) (node (lf 24741897609229) (lf 6715326490739862650896) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 9298167918430513791028) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958119) (lf 9002749776382260445198) (lf 1958119) (lf 1958119))) (node (node (lf 10671480967) (lf 1008913528579162128) (lf 10671480967) (lf 10671480967)) (node (lf 132503030849705) (lf 9298239956233342550032) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002017000365523092) (lf 85221278679048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 140749300744214) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 1135001672419213347) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 9298239963929923944478) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821469) (lf 134152231018612) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 8707908128071660404772) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 116553870213155) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 62129453998121) (lf 96766150705160) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 130853695766608) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1044942872669356088) (lf 1335431)) (node (lf 8486322024707295297670) (lf 954873085252239432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9297978763947629002798) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1044909887320621064) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (node (lf 130304007577741) (lf 9297933711458680799248) (lf 130304007577741) (lf 130304007577741)) (node (lf 14765555852) (lf 1080973869248479296) (lf 14765555852) (lf 14765555852)) (node (lf 132507057856689) (lf 792723704303091732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456905) (lf 954849988058832926) (lf 11879456905) (lf 11879456905)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 738675560972320788) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 747687704002871332) (lf 1024123) (lf 1024123))) (node (node (lf 1288081172555022350) (lf 1135002774548742190) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 3825639465) (lf 1080956277062369320) (lf 3825639465) (lf 3825639465)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1062940778772758566) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 1108013059601662008) (lf 4630814725)) (node (lf 92919941079177) (lf 1008922877850550356) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 738667310608580620) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005387) (lf 3441021) (lf 3020005387) (lf 3020005387)) (node (lf 61026049777679) (lf 8855247882485865283600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884049936) (lf 8265105225299742343240) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2007157) (lf 81369766494228) (lf 2007157) (lf 2007157))) (node (node (lf 5704425477) (lf 92363272028195) (lf 5704425477) (lf 5704425477)) (node (lf 93091568025198314593337380) (lf 8855247890182446678046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844770111562) (lf 747687708499165220) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1153060609204125884) (lf 891802890870915108) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 417827) (lf 1008905279020367907) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 130850138996824) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8781695105466144456742) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3473755) (lf 108857557385286) (lf 1543626759)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 7822320306140008218676) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648379043718676526) (lf 6051198666989325418510) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 9961376916589078724614) (lf 900799095143424016) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015105872015) (lf 8265042144118633463824) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762089264516544363790356) (lf 10402881624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 747680005273993238) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832446984199) (lf 819749701120606252) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772796967) (lf 8265042151815214858270) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353237) (lf 1062940781927301158) (lf 16980353237) (lf 16980353237)) (node (lf 141304157569248) (lf 9002902910864219226148) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 99517145063557) (lf 963877534855512118) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 1008900880973955116) (lf 8389107757) (lf 8389107757)) (node (lf 15638257831) (lf 738665111048454152) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1098986073030033476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1099005860212703312) (lf 1122313)) (node (lf 11068316684945203691532) (lf 7895918111459421437968) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 1008906378532094006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856946281) (lf 1153012773601722382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 756691603112132638) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 140747891343368) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 1044917583901818902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 8264916056523206393896) (lf 135802505322663) (lf 135802505322663)) (node (lf 106994141370981130044981282) (lf 107762541953080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 1153049058962374692) (lf 3383707) (lf 3383707))) (node (node (lf 30239724199943) (lf 117658683621440) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 1098975075229401096) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 127555160834136) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p41010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443e03e910ea35319ac3a6511f8802447a8d3d1a518ba0f7c5e351a587aa0f3c1e88bd2a3470ff43a84e51838201240f64e4f87e215948a146ed9c9e392c3418e508dcf1bb42c286e6a3430edc3ac8752a33f23043f4c89f0fd1467636586cf1951466e12f82c683eb17140fa44e789ce151a8ccc0b301a9465e35886e4a32b0fe41c151938b3200aa819d033232a464c83b5195a06640c28c9c71120fd46462de90f8a06740cc83c870f205d40ce389870d2065463e05980fc9fef1ac43744ff59fea3fdc33f8ff2a31b070c10fc5e9043d200645688009dd7131c35e4ee19dc23baa8c5c1c504d200aa8b9c05d22e546261b18206a30f007c2cd50898bae41162098440a0774114387870d2075411682287132111461618d83caa3071c143819036a303070c2f2859aa2ff081c8bed0b70f0145ee1de8546a2f345e456086c9157145e636586cf15d545de45b8782a2eb457c4205173882611040449171905a22d43c0516f89ba45b645f8849915a2122345c71f0d1545ae0228438a2d3166c35b8546a2cf17643065165801e1f2445a876091770fbc203477591761dd4434856ea2c70f4c20448ab917e1c643bbc777115545862088422887b104c21e515f916a20b28aec543093d074e0dc81d28e531c7c39447278e3e1c9a8adc71f07b61ca28acc4110b4211ac21151578d66151a8aac3350b4600ec0ea515384ce02dc07e51518dbe1cfa8a7c171035545362018752a287450c2b7514b8aba109c24f51498dfa1d4274bc3ef1d2d451e36d86d50b3545162b89143881644ee437887110354416284906390a21f02813c56f09b606527dcc5610e813ede3388fab8ea60f043114f098e7e1d0435885bb0b351d9e3c18765801e1d9c3b24efb8a263a32775cfff1f961c2c8064ee19dc23f2438490049dc31c4c3838fd29d2310043aa4e658b46074a3d4c3fd0e9d0026004810700b2016c02b80551dd63b847328ead1e123bec3898f068edf1dbc3d44009820e016c02e805700aa00247488fe31f560b540e18ead20c23ea483185e5043e0e04813870920cd3ea632a84a889d3139427485469d6b15a40da4ead8386177c122821a9d1b0e043e84081816e0b6c07e40099d1a106c083808100b6015400580090002060c75a8ead1f323ec438587130e223edc7d98fb91f6a144c2f386a30b6a1144306848304963ea478e84d9220944e619183caa1031574251503586360e1275ace8d020e016c7c44e9787aa102a746d13907023ad40838057206a3a3474b870b1d2540d62f581c300aa0b5410d8245210240bc81887072069420689d90770e16420289dc7130e1241ea89cceb50bd6070c083805700aa447410e82d522713ad60838eb51fb217ac20d80551f8e3fc489d8ffb9fe23f1c3898ff29d6b041c75a83811f8e3fec3858ff09d6b041c04081831d693ebe3898faea28310640e08051005544fe2628546a27b15742a351399d2644e4746513b89061144289870b1ff5223645a888c8f9722dc3e547d18d621bfa3b9c7730fa144e612287131d2902e60c880b8a22b03fc0da42d385a60b341e54eb580b6017402a800b001200047f18f891d6a3f1c7f881c30bd6136410e87131fe6090479691058b5e0cd488a842490b3224c42c47bda20a1ef2732ce6505aa3b8289bc1db005544a689487bc8eff1ef43bf88670ae144d610f85e50bd21d52899c5e9043944c60e1821ea25f099c17782e8a25b19ec895c0fb05d144a64638866a24f051c0a6802aa24b099c17451238aba13c2890d1090ae1447e33d8752a23b070c2f5821ea237156424f51198eae32ca88bc4c509ed1e464528790a22b050c413c8270f4f224c3d351138d621b8a3fdc7fb19ba19245ff47fb8c8a19445fe477d8efa1fea888c8b71045443e2f5821ca21b219c426c8c71099442e3d988688fcf22f43f35109a15621a2883c84d220b231c45c485590e22152428c77710a1440e325859a905320a443287cea203158425250ff8ff222b43da50fd8d960f6c39550fb8bea072c79850f98c3a194a87bc7f9115a22fa87ac26705c943ce2ed860a8c2b099c32781dd0555184e30985810c2943c615483cb03920c3419f50efa132230a44ec0bb0c4a43a23bcc7791139433e1ee90cea1db42ac872c3d921c943ae0e281c7079543a613382aea1cf0f9c3288742a17b1c7c85e50e58e3e1554365872aa1c70fb485f50e18ef21e7408547df902a1ece45e87b28f3f431c203477b8ef61e7a3b1c7630fbe099286fc1d907c60aa286ec8150fef22f43fb50db883a151a86cc8e511c200aa86bc5230986138286ac4c30a11434e06981e5056142b6856868ea1a318b414250cf8aaa18b439650cd8636432e13383e3079543262aa8194a18f42ac40a50c5855e430e0ec8308a1830fbc1f68c14a17f0c3c1b850bd8aaa1caa85dc5c1087142e63e490b7916a1f4a85ac0bb021520763be881c90eb1d8c43a857e8fe3227c3f847ed918e1fb2859c12b005542c626284f2a15f077c12b468b8d161cb4856c89b215722f445d50a987e2102c853c1a3214b204c851c8c70f791f1643887c4a1430f8c155509f87de42761e9840b0186426e40d819721331dec3dc50978186065c84ac10b081f1ecc45e879a881b103c1d2840ca127153c1e981948aeb15941f881a08ae715d429a8572a123188c847c3c90a8d) (q (ReplayFast.packedGroup 6 0xde627f83788b57377c7ac80550b5601e478e81831e8208a47528031104516ae6ef8f411eb2015476985ab1ec213fc1bc882d1e390de62098378905b177c03a91f51e5a1a6425647af87ca0d421bcc22906f116ae7698f41082601541108f6109fe474c78e83798bae16ac169c36123d9000e7b180031bbe0b4c2ee84871ec213e430885b50f5d0b4e0018ddf1ec63d6416983788f5f3d042bec7111ed10b4e7a082d31ec215f479642d380ce0b4a3d5c1c3221d1e5e04f8ac489f3093c79644f589ea150427c478b9ec213fc221883311261ebc0b28125238d10e620c84388b574774221457d8e221c2c7b68f691ed615ee35184418b6a108e2ed860c85a7104c11082471e3a06ec2eb836105a6081a1bcc1871da50b4e3ed8811106e110c27f8f60843b00f426c8125084a05944108005916a1eaa001cf6300063d04002821d05a608a421142d386f2087400284411da615ec7b582d301161e2443287d9011a108a2bdc2d30bba106c2be857b0a2611442418f530b563da435886ff06ba0e0478e805b2425110610e800505a60164045878910ca1f6422084239e3a3cb42ee859d048a48149008422888315f42bd843f86c2081a211c43f1ec9001600284230f2d10fe2d38f5288473d640028f2d00ba108a002cf591e5a3d0421f821d0b3a1e2c00280311d4a3d842208f1d1fee4782220c5df08811e2e02e808b105a1e2c78e8811106e481a21fc245239902360dd808c85a748448df421d85a6087471e91db0f2d0876169821d0f2d0b360928164843b0b4c07f8f2d1ec208747b5870b1e8108762ef81c30442086c166821d1a92480c14d808f0615108e8f38f670bbe070c110821b056a01fc7ac91f1240e173c9058f6485a70b4c1bcc05b00ae3ab478e42d385a63dac2118f1d06f246fc21f437988463c741bc8f5905a63dac908843fa36617540dd843ea42746cc103442386f23d648ed8e3d0846484620d8d49005a00d40188f531d4a16dc24184390932139a211c37908463d62907c5d31e5948362648546a3b70404756cf2d0ba639c2211cf2d011609149008f530822108c3c145d385aa3ab21bcc5d306f200d48ed91bea3cb163c8ecc5910055174e02e82d31ed63d942e98f1d23723b4c8ec8f6500ba174c4118f1ca373104c1b591b923da47768ee883486f30b4c7b5805d06f247922e9c2d31ed6174c02e843b00fe177c7968ead048a479c15a92071ece482e41a861710ca225432e867d23eb183430985b7091947962e9904485a70b4c78e91e51eb247d420d85db1a9200d48df8f530906114428692098932151a8facf411ec2016c8fa808aa3ff16dc8ff51e98a1a151a8f2c2d3239b3c7402d8f6123d23d0402d808b000a3fdc8ec8ed29fef016c1b084ff02ca1ebc44991cc905b016c411d08906f3479441642d38bb635240e192091eb23d848e9821b043a48041bc83811ea63b4c208803500b2022c3c188b710463fdc8ea84251ed2134c79685b50d621b8c1f282d2a413070c2ed805d23a608741ae83811da6482c04580051ec213fc0b287af112620cc904520b80ba1e2c408883724133cb4903d1e71ece173c8225205848a1a7c306520386f20dfc1e5443f840e0d8c7a040039ec6000c21f51f38906183a43bc8b710ee15fa8f8c5b3044247ca8c4c1c30439021e311859a8007000c2ee82211ec248047a9803523e23c7402d91890c1a16d40438f68a3e3000c7b085dd23e148062ee84830b6e18428f8c1c30442086c79682d51ce2015c8f885b70b6a3d4c7b48035010f47548bb8086a3e347c47b65189811e3cb23cbcf1d04523d02001c0031e811106306808f8d463db2001cf5900ba104c11082291e3a3cb40e185df0436479c16a82b51ece39c42e78441105a20c445a88a50f021e5c0708003010d02362ea918880030234000808ea3ff120c30551f3a3e618328fec6b10e621b8a8f9c69d1ed910fe7b1843f23e63c747a08f6100b602348fac783116e208c3c488650fb2016c3858f6d1ed647ec1ae836123ea144c76951fb8376081c2e887451ecd47ce8f98f40a3f31ecc3df51f784de0f2a8fac5dd0836114437f84830d623d4c8fa8f68a2ef45dc41151f5806a47527fbc035084a47542698f690b6a3fda8f9cf610e223db47b485b523e23cb221fc43f1ec547c62ef824523df1a8c30651ed8376175c10351eb8ba645ca8bfc1bb06c245fc046443f9eb210fc78e805d011a47a63c58811106e422221fcf5900ba3d84046878b102220dc8f48f6b0bbe070c21f8ed30702474c10e51e98826174c27e8442887f104c27f843ea3cf0b5c75651e5916a1e0404551e39ec21c4c7a051e183063b4a145c29b05160f2a8efd111105d477643287d8884722dc4118422a3b7126c7a951d98062060c75251d78ca6164c37151d5882216ac26b8424a3a7091479651d18f16204441b9044a39f104c21f51cd882620cc21f516b883612148b551cb898a14628e4c6b10b82166a8e3c1891d49471626c8424a38746ec0b250bb883242ea8e0c36b236d46fe019802f1c7946f6209844302c646ee8d68832a373174c28184428717179c038845087130e241df838aa2ab06e48aa51b7837646c28dac8a50f2d46ce8be808aa36317340328206a35f06ec0928361040e05943ebc7d7235b224c3d7435b83be05441abc35b07720d5a8d5c4470a29) (ReplayFast.packedGroup 6 0x2e962808c84901306248dc8809008a061c00184ad238e018c5d281f700de1794719809f023e46241ae8ecf1e5e13fc8e78833235a0b3474f4e3380c6104c05391b311be2b7476d84ff1ede38fc75385cb0156049401b8f6520892e960c48e330206472404f811f1c6a3b347908f1f1e32409c5d24e3580c6422441b87db1d9e3c9c21f8f309c6738d47208e371c6638ec71f87d784560d8427f87d6a3932b748e48ecd09fe3c7a8e4c063211220dc3ed8edb09fe3d0c21f8f6e9db73b5427e8edb0e8a3b628e3cf5d1eb61c4c79f51c58b7a128a8dfcf431ede08ac78f51bd89da42ea8dcc071235f45fc25750cfa19e3d343838f44a1fb01c445a4809a1fa01c40498045101216dc21c855d095a17643078691094544d61928134a2333cac22e8f2ea1fb202445a84aa9013000c40480711179202640490fd0005202602291191011351e6a38546a233000c87e8003117a44d400191af030e11441c585c7223146be08191aea233090c04f8221031246f488c81251daa11d476b5119871244648de91af015600dc8dc51bd9d5211d475351b980c246f48dc8ed106d63d328dec06123720d841b18ed8a37306ec46c82070eda1f628d9c1031c72090c71b51b188ea11a47ab51af9c8211d471f51838b4217ea8bfc5e308a144d673984751ce9446678f84751e4143f679784751e61438e84491dd2291434626c833918bd433e38587131ef922f645e8f5b08be3dba84bcf31204f08ac78b4f6b85ae3c762f2821a9ccb39947ad84551ea93996234845d1ea1231e3d3800e917b11d422e8f5c916f17ac22848b58bba1142456c54f204d229686d8f1c9147019c8de489f845245fa43ec3dd212d0de6034837890f7070c89a487987be4342047c5d9011d21c620c91c890df01a48dc42d380d20b4a432c7012305218e0dc8e6490c31d6c88c472f8e3e1cba0ebc1b903ad07460dc81d083ab06e40ea44218822108242fc38f21c508260dd82088887104c22142058376081230ac2ef0c29217638f90ce90b71c7c87e472b8e3e1caa222c41308891cb638f872c903f11bc7b54805903e20123e3c81f0f8d1eee40f87ba8f43207c3d047f590e21fd2408c87110dd1dae408876a8ee320443b8476d90ca1db241ac865106920f644f883c8fbb227c3ee479d913e1e7241dc8ad10751fe645687f88b6322f42d847e3917a1f8a3f0c8bd0fc1202e463880a8ffb231c3fe4265914a0992421c8a510851e3e45b878e892b22d424a4761916a1d82357c8a30d5d16c643e85b08aff21ec2bf483f90f215fa29fc8630a7d203642f853e9017216c29f47f590c214fa3f1c85d0a7d125641f8494876b20341da47e190160ed218cc7f5063109963f082648ed71f8c132400f8ed6003a3b4c769001d1d863b0800e8edb1db400747718ee2003a8aac7310b76475a8a7c5930ca5452603491ec8717106c1c541f5838207d2844c069211144ce0c6914ea23b08c48aa408180ea020209ac18f026909ce0e282728437070c10d4219838608620f9c1c103e507be0e081ee83e307040f842178386085a228c41b08a10c9e0e3832689a3107426841ed838207b20d5c18d035542f61f090bc9ecf01e47b347898bce1e222e9c0750ba5443e1fe9148a1cf01f488e50cd8ac2439a7fbc3c507820e12159c16700550ab615683bb05653db62e084e922d51f5e03281bb059a1f5c8d84f5388de3d4a153c2a707953dae01e8f52901f0fe486647b98f720ed4438880e8fb720443ed443f845610fa7b4c61d09513d9e0e1838122653d963b2882e9ec713747b0c869108f22f44234f59823203f27a9c4110b4247127a0c19b03693cb63ef8404974b13fc5d24ac588262b1278ed1570a8e04c42684ed3853e0c2a275c2d5095d139e27584e69d5b06ec15f8204884b104421242078376081a21fc1bb0b9a10fa752c3e5079539c60808088843f01e40e18381043d000e8f180029c7b16ec8fe4ddf8b9641126a4c031011503ce079802a958b13fc22148978cf63a42448d17701151e2620d807b0a2611422bec065235d13e62ae84f2811f093c44840039e823d842be87891ec617740018453011e16d427c8610811f225c6ef8f630f12000c7b084711ea64804449808f04a1225e3c48f6300fa225c8f38f2c912f12bc7b1878900fa483a3c4c7891e81224634c860e8f133d6444888971bbe01bc78e85d7037601ac738806d1da601542098f6306c22b142ec85db1ece3dac15f85030f112b1644888971bbe01bc78e806d1da60d847ac85d7037601ac73880550826000c2298f631ec2115c27f8f531e5a16dc127860f0d323d9c15f8788912f3d6400184651ec1221e45b888691233d6400184531ec63d8423284571bbe3d4c0228f2d049e202608f80a68f131e241044793916a1e4a3e9c8a511211e263ed8811106e111232ec65d0bab1f6c40888968b57231c40483b480073d8c00185ab00fa01dc73880711bbe01ec02a801100363c747a082291da60d8479687d30baa17447b58f670d32224c7a9803501161e2443287d923f63db2449c5dd23fd1f4e11483611e5a06ec2ee917f040e03fc08087d31c7a22d43c0808b006a3d4c2db92010906182c17e80d48b57000c2d58f62905b0494411c4d9007a050a168c2d107951e2e1f183588b573d642d5806f1e3a175c7a0806d1da60d8420980550f15))) (q (ReplayFast.packedGroup 6 0x1c9e8568726a4470f84910c5550c4a1cb290fc1d92436487639882aaa43707641a95219898a145a90bc6cf0e31485635f8354a42707e41b752118126096a907c6c90d96317a905c2c90fe2200a903c6470e81481632480d1055d47fe2938572a3fb02ec31282aea1ef43dc1a051fb878a0aaa8fac0bb055947ce2a886c90e5547c636490bca3db0c3c2d54199828206628f1c5df043147860aa86ef070d477e10582e2a2e3016c23285d7011645c422151dd808607c287ec48721f9476e2db91f2a39b16d48e650b380e642ca752c6e90dc60c6c75251d78c420f2a730c0751cc1474e16387f1076947362ec86970c19224644891d49ceb00c46a491771ea5390e03a8e42857b168c01985cd00ae1e0c3c087cb216e218c0ea8e75040e0c3c1eb82b7057a47262d587e505093cf601884711e7946c62e291b0a38f1ad419351bf8b8a014478d51bd8436203c8c451bb809a170c1a781f2a373213c28251b5805e45ca310c62104e5160e2c985830dd139c601780571ce146ce08c8308a363014421c4ea19d4207528bec28f0795446602791bc9e3b090478e50e382224662867c337219d43462da860aa19f16b40ea50978b5e4582813c5cf005e041c8b94f7d829e0d527bdc31b070d3a8675081429ef3174402d8105057e02248be82049eef17ac10d4f758ec23dce3c680c69ee341148ef91609ecb170c0f94f5f86360fe41c34f5781a212827aac14f21613d460b581349e9b16e40f84f49807e16bc79e83351e8f20ac3b981d49e7b13642124f2389fe11742214e3f8bb238fa78ec5df0b723c6e8c4821b03e6203c0f84edb8b8a07ca76cc5c503e13b5e09280ab006e104c7b2842083db010c0f64ed180e2121c0534ea18f4e1f3273cc0450912029a73bc29701a939d62e6822d040939ce3ff83709cdf17ac076821a9cd719243534e6185c217948984e4385c23c72562c02b02f203f22eac4cf0d7204d2210c067158908263a284ae80c7018c2ea820885270a4c30f84209c831fa41da4e3b8ade1f8c4344209841238d621d84aa911b0c6c1a848318bd2086a3ebc3231dd508263eb8f2b0fae3cbc1048e610bd6018c24287d710623cc243fc26f0b3520c6104806f0312086c15a80030cf61c4c7a48f3d1d421724341888d103d1f5e104806f04861f4e7b584ae884302d41394209841239a403181870412000c0c485d508a62e942108ecf0fae3c5a210cf1708a601842108e351e61197e2ec85b30d2218322bdc5b30c19082673082091cd639cc38987110e1639d473b8e790af639ea104c20900c6175624384aa8413018c0018453030e06242ea8209211220c441987d3235a197c8df8f431c863b5232fc061219e197c76b8e6f1e89197e2eb87131e9e1d147a482bf1db117567908ed11e3d08260c3845300c20824210d1bf1e863dbc76a887f1db508268678061037606240c3811f08a638d47ae8ed71e8a3aa424285e70e220d847ab8f7b1efe108435887451c821bfc7bc8e3b0ba20afc32f85d5041138d686780610e26173479f8ea11e9e12143a28f3d1c6a3d2440f85f5057e223243fc36110fd3b6e7ad84851ea92236410888d0cbd3b66341865e9da31c4c78c4ecd8d32459a753c3fd07953a763d990929cdf3aa427f8ecc887f019421f4421807a02ac2104e6790161ec2210c411024a13643b088210841398605280629c7719f47bc86811eee0a7c71d83069cbf05643b24e359e8a17347a18f3d1d4238d440f85e710421c3485b8f4b040e1ac41ae86fe917b156424e487f8e123dcc2e68207216e3dd443f91830e8a1a0c7b84809829204d23ebce431e4d087640480e080c746e445e821d0082061c3eb80631cc239cc73784ff00ce062408d8e5f1c6e39ac73383610bae0b348dd844280c71f5c8dc88bd043a01040c38189023638dc74e8ea71d9e3cbc03184ff239e20cc8d68f271e2e3a7c766c36105993a9e8dc87d7049e12b434c86129d3b3cac74e8ea3811e12b271dc3f91c753a7679f8ea31eb616dc2da8f5109ea0d5c8688f5e8faf1f5c037821d0082046c05382431cdb3cbc732cf3111471c4c79347d7a37222f410e81870312046c4518e611cbe39ac73a8e671ce61f5c73748a3800612b47328ed11e7e3a847a28f431e3242242eb84ff024a20bc56e88a32222036440f8c2f1e7a19bc24d8cc10d0a3d1a732ce651cda3c843898f1e9cdb017c1b08e6d237e08ac7ae8ea9211213fc41991ad059939b61b090e31eba1c4c7ad4e659daa1c4c76b4e4386c2438a71ad0cf1e8522f600188bd1c6938fe34b860a917b46e445e4e3b9c660bb271bc24700de029a719c3c5070522f600188bd0b6e12b40479118990b0c8409a4ba5a12e3c9a404d1b50ed108764048187000638d410e8e6d1cc239cc6428e6f09fe062472f84d9196e2e562ae849e843b38cc10e84aa8f2f090c0378f6a843b000c4048e35030e01c41c588b703120e2471b821d1ede3dcc3848f42843b017c3cb821d020638ec3848e428f2f3df4790836b174908763cb8f3d1d423d3478c84110b420dac10e47978f2e3c6c74e8f23082216841b2821d8a0208723cbc36104561e5c5ca4e379dae3b443848ed89c6b399403888b523623d542358f6e901320247398e351c6639d271ac7131cd532167308071071622dc73c8e6706d614041c48c8490132024719d0fd0955) (q (ReplayFast.packedGroup 6 0x12c20c82d51a36227c6a78ce119f600cc08280571ae636ac3e993231abe4c640448f79057a37346e4869911254c8e0c78191038601f40155171890638fa6d5c2d5095534f62a1849c8fa7088416a889f1a9e08946b98d5f00fa1f4a16ac5431a7a0b5424e4d3da63a34346b98113113e353c73b806b19f601d46af82251b5635cc98e8d0d022639dc0358cfb113e353c01980731a7a45c46de4e778322063407e82d909510b5698e8d0d009610646b981131b42227c6a7818f0322063403b80fd0056479416c82d505e60bbc6e68d5f23b63724113868312a536862a181911b1b0354025849c913f063c2a181912646227c255931d1a1a01240c88d73022639da44fc07b00ee01c467d8055263a343444f9329052e35ca44fcd1b020a34f46d093251abe4cac6e485cd113e3632995c24b1ae5368698c8da100e236ac22e8dbc9b434c7468680490382063c0c891410056106c6d084551b554c96992931f80ea4c7a994c0490a863b6424e5327846a0002992c1910a86063c991d14109394c8616a80751ed64c5a98cd31919f54c7e03e84aaa63b150c98dc0bb09454c6623b8dbca62f34242545315844e000a989c55507c21cb2988d0a50811342603e8f769a031fa440c4ce39a02338c080810319e9338e67181051a1134066728d01020e3452987c18d03694c3603884aaa61703a409048c7918e050a8b8c4ff22e10de601c83c90786151468183791a220404676806d00de01c469882e31ace35ac28b84ff260b354c69883c3078e06346b0838306c22d1c06c8c1886f301ac03b807500e633b46b38d531a6235ac23283791ac136a69828da908b211bc6d253059b2e367c2318d9a9b534c146d453098836150c2a28189030e13c469385171a6635fc6c08d8709b24c1e27f8a36a60b115c6dc5303883612a297fc18f03221064022802aa5fb19bc17252fb87920f0c0c8818d01fa129c17252e981da04821a7c34f02a5460630e9180807300e46b78d6b0e263582972c4190836123a8c9c43509e1433e2d085a31aca01446a05089831e06442cb91928073063c2a18191219e00e40158419093d00e66b58d030382350401c81c3219e4794974908904424bec2298d6922ba4b942448d6719da017497e81070f02022297dc5b325f6182a844d0cf23ca4ba42d9908919da4bfc6b38487014e183c3489301822a12ba97fd2ff08ba35a297fd08919da07046a081c31aa64bfc1118d60a5ff150c4a28489093d4bf60e18d5300d2175c0e08d41031e063485b915f0842110c69884fb03020d746b082232291422668181c11a8200e40e18d53077a0f2415490cf23ca4ba4112805b126e4bf4061845301121e048ae915f090642246b351e5831e06448f250cfa2ba4ba46818051008a350467692f7008a33b40168d6b0856433c2ef85dd0bb6354c6b38d7909fa45c2867c04519da01446a08d6b005a35a4083847700021e0c3e58d7d0d3a43446bb90cf1ac14bf62d9860f25f71a746be52f988ee35a297bc22f1ac14bd620f84a4a5e711c46b552f180b20212977c45300014bb62b292bca5d7106c25852e98a86128a973c3f108114b96242848304a945462af83e522a14b8e2f5807d237d4b861058258a5bf053c0c552dd8c6a19042cd52db883a106c28b52d98b7a16ec277523f8a9a48fa96bc40925ab200440b52d38856124a968c42709394b3e13682e8a59b106424e52cb8c7e18cc2cd52c98dae1b742cd52c78b1a160437452c585ee082c8ca8259078a1a5c17252c38a9e4aea885c54f2576442c2b752c18a9e4aec8858570a57f15cc08587a18f4221ca95ec1a3050f44a42b74283850e0ea414152bb87ba030c0cb52b981d2113c25652b7841e0e2295ac3d124d90bae107825085cf0bac1e082e6a56701dc22852b184160e22957c75b255b19b495052898dfa4a22955c89b0d194aa63739014a54f1bbc3a84ff784163fdc1725217873a485a952c3fd0dfd4a8e2f68714a54310043a9529fa15647c294ec6cb0d9e32f294dc7ed05814a662f48218a52f153442d5295899a04d2949c44f09554a4603a8216a51f07e4161528d8f5612b2945c789116e0e12944c177070d4a1e2fa900ea50b1fe419f52839f9a1cc47e8434387ae072c1cf8342a50316fc0f8527f826e48528e4c25f239149f635b84d0a4f716ac3f282808fe73cec80981ef8b7e07ba3e2c7c50fe549e60fc82c0a4ef082c172527587760edc1dc820b05ca1d141c25273861e0e4c19f526b8c5a0f7c42e80c324d549c63c484aca4df07bc2e185bf0e8549b612f8284a4d7467c14352698da643da933c66f01da12ba932c6c90e31498e26185230a1149863798370a4bf039405c525d8426465292dc76d107d496637b86fb24af190c31b859aa4ab1afc85e5253918a47c2928c3db0da61caa927c1d9063a0d42917c55b07ce1d641fe87410ea21d4c31d922ea49b099c17880ed0cf61004174524b84ba480a924c1d906a1491e18d8354a48b16f421c52438fea230a3bec3410efa212a920c20f070548fe203923da18e1cb291dc5f50e3548e60fb836ea1ef0f6c87b872a834b0fd42b3815d0de606941b8923790021f0291ac21921ce19dc25652338bca0862918c66d08020b9403a82e8a45f1784784522d839247d2915c4c9026948a61128f8ca44f1eec42548b3903a22ca912c5f50d1d) (ReplayFast.packedGroup 6 0x340e411808f0322035413a82a51a8216bc0e948e3811e20a46b48d0f040a359c3b9805d104606442e7902722e6411468180ff105e126c06a91111aca0a9484b8d40905300bc68e8d0283a7458441481d290df35e447181051a2201d40398d5310de34c2471d1eb1af11dce2308d68840b081497c8d6a840b35ac69180771a22106c687932300f634c46a9805b037601fc411818d040a0de46818001005e02ac3c18121089e112c56e8a7b11c6397a102cd230836343c99180771aa6016c3b985dd011e208c68e849b011635943c18781222242dc8ea82051aee35d4348844b21a1348e20d8d0f2646354c02d8823011e063c0c880390056347424d81c11aca3504979808b0f06347e88890969a1f004401c804b1aca4bcc0088039008e348c0248d41009635944118d611e9235aa683c0d30ca51dce0478d070ee6126c68f47738ee635ba415c1c1009200aa3b9cd691a0e1dcc699882b0096011c4118d651a46343c68880571cea35aa687c823011e129c6ba85c90d06460c6958880905734cc3b9841b1a0e208c04793231056343c697818f0322015402d802b038234fa687cd071a6620ac3b9841b264601fc41181c904aa34b404480571a1d20ae047819101fe035441588291a51343e68780889a5b34b40474d0f831e064402a805b0056343c08888d09a67341c68e808e8ee7341c411808f1ace01743b98d1d1a5f0224696c7831a574444694c49b1ad245646b2482b9046023c13a82a510c635023b9c05d011e347407f8823011e064469480d5093635a413a82a51aca45646a0882b0ee6218a694c04b1aca433c2e58f709a3b00d424d8d649a0f34746838d669a4f0f0c1e385450d7a1cc43a84d07807201541bc88231ade119c2e591b50b96119c8e893271a0d348637e851c9a3f35bc2398d64840b174410282bf1a21347601c807700fa01ec4118d531a2235bc6818d311ad200bc23c8f791ce235d43c090b7238235e465bc7451af920b6890872c9047023c4118063044220b40eb803919da4c7c6a982291ac1075e02481d6905b018c67692f71a81208e0478823196e20b40318cfa905b088448b882d0092457265bc22113b716cc34f89b78bbe1832416c051122d208e411808e904f209c416482380c6276c4db8823196d26de67789b719f1276e031822113b6245a686ccef19f21c4c67b49db93b608840088f6b1a19276e4ed8cf919d608ac6774cfb99f633a4675822319dd0b560c882d49a1b4c842574d0b819e127a4efc6fd0719276e4ed89de99f733ec11782291a7d33ee6aa82251a8532de6c582331a85208e11a882293bf362c1168d5493b708d41148d5c936f08c411a8ce8904733e41178d4c85ab0a7c06a41d78b7e0a940f84063830e06240eb88230442063c2a28191196e347c24484870a2e276c0e1806f005626dc16a85450a8613c41108d1d1a7234dc26c8d31077a0f1c03149b78a8a150c2788221077a0f1c6948da51b2e13646b3806399f6018c1a88335136d0b562a2854309e2277c6b5806f05a9277e0c8818f00de070c01584ff146e0b5469184d91ac9018e67d85d300c5276e2a2851704420f0c1e383831a1a342c1b0822313be348427f809513b534862a185451ace33ec6a349df9ad633ec6a549db831e06444ed89df0055342e2a2854309e2063c0c88d211ab635646858d569a3f08844118cb70b66347c71b80a700d601c46938ea31aa5349e68685450a2e0f1c1e1838307920d8469382e31ad6359c68884ff260a2b22693c5b31d4534361108d2f044634c467d8d2c996f343465b8e3700de047c08d8038996f355465b8d1f823e344e08d8091007134366c38d271a66063c2a185450322122424384f11afe145c6c08d0b89b213fc51b8a33012a00aa65bcd3300ca06ec6c38d270a8a029c03580711a26145c6c084ff0bae32dc24d8d851a0e117476b4cb79b0e349c2a1854509e235fc26c8457196d208e1108011008200e434f809b0c25075e68f804303ae1f3c6c58d4d044635723e7c7cf046208ac69f47cf9a86089c6aa41d78022010401c811f00860114016822103ae1f3c6998d271b0e004402080390f2e363c2e480451afe00b47a9846f1042457c2108d0d1b011f3e02182310e26352a0ebc3bd078e0d4469d8d2b1b1635346858125066a367c2d78d2b0a8615142788db9104613643b78ab90f9e030c0eb4d1f8442063c1de8543078e15140c88d1f1a56362c6b78cfb06a2353411183351aba070c03792ff0056367c2788db909b226da68fc2211a3e34f46a9822b1ac134f60c78191038601bc97f802b0072106c08d848b014d347e110818f032233ec68f8231044e35540e1806f25fe4c240154d1f831e150c2a281911a5a347c6a1822b1a7e070c03792ff005613c46a2841b25b6352c26c93071a8d346e0878117007134363cb84eb1eed33ee021891699c3192406a498b80d64c3248bc2992501227e8bb8d48869f13b41a747d38b5a0cec750408f811e36d216ac5d323ce12c215ec041014d023e16a84ab057a4c74686889f07920ef404782ab02363682047c7d31a7a4c74686804b057a12140c8818f083201c4015858905aa12bc0478dc908ea36f23e9c191031e4c746868d3d0096106415e80710056121416a8d1b113e0f241de818d122e046c6d090d9014e0aac06c82ef13150af698e8d0d1a7a)))) (q (q (ReplayFast.packedGroup 6 0xfbc94052fb87aa2f5c5f883ed0f3e347a97cc07523113dde7bb8b7ea5ef1f7c20652f38cd60ff492c87548bfb0fdc3358a0514123edc8d487530d4a1bbc1fe86030bfa31fc2cd81f90dea32ac2b3815d034648dc1b952d1a39632aa944c25d05614a061f68c1aa24b10048925251863e0f2a91fc5850b021bfa90dc3cb21d609ac2cd507fa1b6462a7dacfb5262a41fa902c1f91f2547ee0378216a3d702ec0e482b0a3cf0ecc16151e5816e09ca8efc4030ea9411633c859a9d4331dc62c83d5208a18947508649179e477c6068e97102a1f9c85592b523e602ec8a58c68a3bf31648ef88c5103a10341d091db171e182405282f704b1477e3128c5907aa39d2750cc5918ee1d7c31283d5223e3a8460651838dee166a822cc77230641128c3c55d25a1460e62c83d5230e460c5e79195171e0e847bb51838cda10041ea82f321ea476c8c1840ca3b70e841cb8c4d04162e3a822cc770ebe31641ea911f181a3a5c40a87b3215647cc63483d520893a867508e96a3ab131c27751d1814a124a8e2c6bf1dad4706069802aa37f02ec24f51b587da1e7a7bbcf7708194656336860905ee1a9a8c3cc0d1d2e460e40a87b3215647cc6348427094245de05d8d1aa2e7159c0d151718ce6188a8b0c81d081545661fd83caa2430bf40ec8d2b06a144161358622a1b318246e450d5863634ba867c15d2187159c0d0509787c6076417e8d2b06b1411692a84270aaa065409b84f4a077109c813c14f09e93de61f6840b1eef20543d98f589ee3078412d4f598aaa4aea7a9c31b1e9305bc1c34f239af207c402184929db319541614ed7884e13d2751c85d0aaa43bc95d4ea1902a42ac73ac5550e5939c61e282b09cdf04dc8644e5f83920a0a71bc7ed1025373633186670b35372617e80a51b7b076412d4db587c60bcc0f38267055536ae223851a905708fc4154d3787aa48fa2d6c5631a6d0a962d682a49b5316dc8b84da387fa4a22175c09305d5367e17f92049b370f8c90d4d9780ce3c8a6c7c07d1cdd0c660df83188d5f1c84357476b837a1daa3b1c1bd0ec509960de8264892b105424a4d7585de35d268dc3e11a35361e2ac84a29b0b15449284d818bba476a6bfd03b0e021c2438390389afb106c9914d7980a23b6245bc07d116d07d602881f49aef45ec3a04d75880219e410690f49ae744642524d6b87c215543d990ab032a49fc85e4d6987ca053c36f83549acf082c8ca4d6587a210126afc553257535761ff80fb0355356e25485471ab3179c28684509aaf471424f4d539aa6166c6aac31f2195354e106866921e9353e3af911e9a9b0c6c0b78d2f19da0b846a5c75f229935262b18d478a9e15ba6a2c5590af1350e18d83e3101e430c1a84d3fa20a0682463c0ab006e231a69ec0d7034534ee2b08d398ca2128a69bc51f21a934ce1fc91de9a63100c3a84d2f82de0fec1c14d2d8cd64532695c3c5077207641554d2987c647ec1a94d2387c607648fd921a9a3f0f548f94d1b8aaa065a681c649055d214668d88510802100c681874919de128a681cd1b1a0615e464e4d1b9a06156464e4d13832e34463dd88c50e59343603a918c90a3340c64e84011842100c5a78acf01b215646888851093e3434677ccef095d21461e1854709820ff463d8403169e0fac922913f193615e42b3815d0e92068c25487c10de610ec428850a9a23156420084030026004407e84af1a1b1d242bc44e7809e139c9224d0388063ad267fc6511f7133f63bf81a299e319242514cefa31e01dc2544ced880606aa1bac4970a8d0dce1ba83ad06e533ae2f4918899d343f42db8ce799c245aa672c03f0b5e1092670c55d227d20ae03785e9237d1f560c7819110550a9619d81d4811f109c249408d9a1a023467087d4811b33f41528cf3011e33ac2eb8069104633bc04687d9106a111427e8cf693b701cc0c047d5854a12a2122ccf709fa33f2047c2a5011e081412293210cbe12c2152c08f040a0a9412289da854b177404782050d3e16cc152860b00ee08140c8818d08a6120c67b8f5919e20814411854301da1f541258ce919de3d24673849f05ab0814047804705a91f56678808f040a208c8ae82d503ae011c6748ce71e9233ba152cceb19ca0184257808f0cbe0a942418cf108a60814411824b19d233bc67687d5011a338467e4ced807e347a152c5dd011e081434f85b30c15081610282a519d933863a28cfe996f01ac68d47738ee636946d184691b2d1dce3b98d9b08ba36623b9c45708aa36ba152cd131a22023c15284530ee634a401c4773812a0a962a282a500720de4038806d0a2e1dcc6b78d671a6235ac65b84ff15b932de6b4845f08ea36923b9c2a50072023c3b9807119c10a96688808f09360a948f2807100d632dc6d485d9096132de691808e854b023c688849b054a32dc4c580a71a06106c99182529a07023c1528da91a05074e2d781d2996f023c6888cb703220354327860a9a53126c691c2a51a0534760c385189a2300440208038854b064415280d483a700fc0e94d039a82359401f8d029a1f00fc84b4ce180d612c265bc19119c1238e03b92fa90df00848c348298c3a0ef42a18d270e8a3c223b9c5b30d22176430542059046023c1028d670ee635a441488e31aea343c01c8cb710dd343e04788291a1e08146b387730936359468181110955) (q (ReplayFast.packedGroup 6 0x1cb431285a51a3e346c645876b81764202318c4af01ee356a2d2c3d508164d641308263076606f4312881521561ecc40987fd04ea19f41ea8555217a065468d86bf0b4a04dc06090970c624e24442837124260dbc0328125129e1d82363c81521561ecc1f18275217a346c99986c7017a18643b5888b0c614d661ea840b07c64cce40a88130e3e35ac750c30d0b550ae61d982b906dd22563a58ea1034a225297dc3f70345225644a923597be3a8c65840f381f203ca902c18f063a432a8e2c3510d7e04dc6a6c55507c23de40ca4895836a0f8c5028a09031a100c44a831b1a9a34bc0b783cb19da0e1c13580f70df6460c10d875f0c0e366c3a988711f43129c2454895912a19ec6a5489598fe100c6a58e610ce219dc44a875f1a6122565028a090e8a225405281d904ae181c2cd831f0d62366a44acc27173a0c24902488f81ea4d62443c1e502960d5a43bc1d904ad1a7e37e83868cb73a049488f82834b1d2c0d28bdf26663a820d2c74b1d420f8c86c81a506360ff48e28da3184e32ac33587550df635ac3df85f116aa17f606c83f722e517c6697816f26ea086a0d2c74b1d4217c486c8b9d034a221c5aa45f18cd610049c58896834b31fc86c8b9d0732309c06c81f9225e3e0c0d286a30d3e17f20d2d0d9173a0e643358fa10cfa3e742e485f1034a185c7cf86a123521d4c1df939a834b281c50184530cb6223c44a8877106a0c5c0d28cab087a111c7cb512fa52248d2402d213100a2312443cc7f073219ac13a867d080645348ef912f10f6309c0fc8f831f421a843518f9f1f3a167c30b85c90cb6223c44386309ef343bc85e4dc98fd21eda3a5cf791d421d2c6e492faa7370f8c35586a50532190c1a983510d62053c37152fb836a4bec1f1866b2736477a9cec0d719d94e6e94083d50816205425485e7088e1bfc18f8d6aa5f74a041ea840b102a1ecc7ac92faa7130e849c45399a4260ecc16053979f9e3e0c15c85aaa72b0c0c7ea538f85621a841544dc987aa37246879395081620543d98f59271d4e5618d937d87aa4df29c8c079043537261fe831b1a5e05bc0fb8ced070e035c03a86fb043618240528dc9271e4e4c96f9390a7270fbc74b825f25374a6c409539198723d648778d1ea71f2efc74b88150f6642ac68d8d1f0176452c5f8538d8aaa427a8cac6e306a93de63a58ea1270a06d4336840107aa477c9c592fb1ef23d6468887b30c4a20548ca840d07422e5a97dc3d517ae0fb41cb840b25f6205481d90ab24a94e2e179826721ea17a486c9320a7130e5c5cb5387878a0b929c2d37f03694e0e3ef840aa6ff05bc6ae537ba14a102a9a9c81508194b9630186a6a38b0c6c336840105e6099c86590f50a8608140e18e910c4a36d4966917123051d2e1ea8ea126461d7c3a5914d1a1e102c3a98815077e0edc6b54e6f82aa062a687c3ef07e22cb23a5c75f26fe4b948e2874b060e343c9a9474b8e9647141ea928108162054855930f07c64dec1848e6f05160f2c6cd828d270539be18481d90bc20f54940840b102a1ecc18f86ff014a4e147378356a70b0d240c5938182e206d29bdd30f07c643ac1ea9281081620548558d6b1faa0f54229900726f61c4480a537b863e0f141f185e127020d1c30e82aaa38b0f54940840b102a42ac68f8cd1029e471485e52e5a6fe1d2c3af831b0dee4dec9728307270a231440e8e97177e18b46879012a70b3f5468790130c5a2efc1f78e970742347c4098b7f17e2428c05292df02aa05bc58d80d90339343e22990f90b3a16fc21485b31a1d4b9618d930f07aa0f8c87583cb04d64b941848d4305160a346cd9383118a207474b840b13360fc45968d2f028a052c107918aa7071afc395854909454b962f0930f07aa114c7ea92e52702231440e8e971336166c1d085b526ae2e12972c3e31b360d4c1aa81e70312166c8b392e4a7031afc43887290e5618a42a490db0b36079c2da8d0ea6f7311474b88150f664dec9b9537f8ebe34c40da537d881620549bdc3e31ad54de65df936317ad4dde078802a90f7087c43d937580ea33b29b9cf5917f94dc68ef81b4a6df0ff43aa4e619cc221ec9b6c07903554dae7518bbea6d32ff462283ef04be3a5c71b82c2a6cf4d941e28d6aa6cb45dc157536383f20e547c150c5a18a0d5a9b0c39716914c8e33d9322a6bf070c2cd535d878a0eec1e4887ea6b70f141dd8352a6b303bc015535783c2029412d535581f612ba9a9d0131faa18b41cb8bd6a6a3029412b534f863e1af29a6c35306aa01340f8534b87da102a9a4c97112ea166a687cf3b1faa3f848078d0f007e08c47a353478e5a4d168b088c4a68710049a0d1df225f099c07d8d5d225e3d9c176533f863a00aa99ec16d03554cee33986790802063486d933987c6432c875831f0b354cde0c181aaa65f19ac997533585820d9c0ce533387be4cca688c3df0aaa34447ac53338aaa3d643dd88c50e5647cc35f903b19494cc645c90a303454cbe8a681b4a65b1afc1ac51838df6460a995c77b10354ca62548449088e128c2a38cef08061d5435b86fea64f128440a80bb0f66346a992c66b264712bc07d81b4a6430b9497c82e8a63f179c37f531d9eb24bea98cce91262b151c2f386b70a1a1bfa986c26d05d94c262a18da1094521fe875887f07954c1e1f883ed16914c160249198a503) (ReplayFast.packedGroup 6 0x1ecc409875f049a0e5c5eb8d5f2576097c64585391cc109363af80ff060e358c0da840326f221ec1268bd71abe097c7308c8a9cbf0f945df80c31abe064c61c81370dbe1d0c1ab86251cbd09361f2824c9cc34e942d5487b90f639848ef424d9f06093412982510bda06240c383571dce1afc1b58716849b3e0c6b08d6301fe077c1268e4901aa466405a8e8107960adc750424d9f06358c06193c51f9609346f88101020e3a0434681a70caa3b9c1b39396a78b17b42f98259014a2fa29bccc4517fa097c6af85ab274a33429acd28107a6102c40a87b310261d7c1f280ff060e4e246b181b526b23e0c9e293790186357c95d81931c9204dc9e986df06ae075c2a48742a7a730e40fc8c8aa7a31b7c76b53c5970a2dfc12f8d5f0b562ea49d2c30d1ad14d662018ec3a46621ec8ef4d9583aa03fc0da93a503b208849e283e30b4a33fc1f1818d080643ac8a68d310dde39841e99281192e299c5358a6d188e0e5c45d88131faa3e9c3fe8d951cb6034c9ac828a9b2b07fc3fe8f4f1b2a09d419480bd018207443e4876102460c542d58371056e04947478ec302964cca9d2d3c501fe4e9232bc2630cae0b1a9e2c0ff036a1d7c9e281d907c6100c0c690eb0ac2194486d93d107960ac418e80cd01a600ac999933ca7a3100c1e28351279f05140a593cda6664cda9e2c3d32502102c40a87b30ebe03fc9c4830907a6433436f8d3b0176065c2a98c39191633445d481f90bea3e0c8f18fcaa65f069c7c183671dcd4a3e90084a08f9b19ac3a941d583aa03fc99741d583aa0c6c2d287cd0eae4a3a9dcc20b1a5d4a3e1e98da30cda33649bf8b7507e2159c205881321464ee23e6c5a507a60c6c3e687572463311c5ff8da307de097c66c840b1026428c3f690e18bfa2dd40b78d2f19da07dc06b82c08f9b16941e987570636311c6d183ef19b2102c40990a30bfa2dd433590e083ab16940ea87cd192e22263ab911e8f9b075488f83ed03aa16941e983970812204c40a90a30f661f34336875717fe4aec29a935527722dd23e6c0ff05e635840da83ff21960ffc17982670cda48c432482e523be34ac675462f82960d422d4c6451f71075694085a503aa325c1f2875707a645442058c8b102a154c3d992bb279a2f5a0ead2810b4a03fc1cb93c5081a204c40a87b30fce4cbc3f6867d06520f4c3ab8c4717fe097c84f8d5f018609fc29c8193050a16a42d5803b062a050c3d388890f9a18bc0ea8617251d4f1607f93c5265d4f363238fb8a7972ec40fc8c46a78b16941cb840d102e1ddc88a93c505fa0764335864923be34a473586ef0d7e17b438b53c5872e1034409928127894f2605d93c78aa6065a9e2c757080619ac5d88c470eaa1bbc9db86c6a767346c324876a847307e411c41818302062a2d2d3b30b4a1c946a753c3903210129aac66f26a94f062a084a4a77f34bc0da53bd829e0c749ba53bb83920d5a9d9d3b30b494ee60d193b781ae12ba9dac81508154ece07f9324a763061c67681b4a75f071c99f53ad8cda45329d5c1711ab94ea605d8d12a74343bc68d53438cf64d0a9cfc4010ebe4a84698867905b244cc37f50c5a1561ecc1f185551ad6432468d90bd0e5a0f1409b80bb0d7e43129ccc26b07954cd685187ed266a16aa995d32b02194dce1ea937aa6d305b4159536580d6029a43bd333095d1696392832901fe1d2c2d2887726ca0c6c6d183d526d2343c20588150f664e649b59372a6d30c6c697816f273e07dc676865501ae4da49d0936aa6cb0f5494085a50816205443b87b326ca4c729d3c62d26fb097c140536581fe0c1c39292558ebe48861cb8fd490ef21dc910831b1a1e4df2910c3fd06360f8c392818d1a5e05bc87090eb079607dc2f28ced0caa09a42f880d701ee07641a893a1028a052c4cd802aa18b18948624877a22a1694201887701ae06ac0c1928107c60f5420588150f6642ac92a9221078a0d5243bc40301fe16949b28e610caa4a0439283290e960f549d38c45186212dc20588190f3a1de4086868d00fe020c2f6887717094e9e2d293650caa4a041ea93a7026e4e0c86453a7a5020f542058813102a1fb43d990ab058e097491053658e4a352a910c3e307aa03fc92a835703b20c249109364a74b0c249c48fd4a74706241ab45a58cd616929d0c3ef059238dc74b539b87c60f2c1a881e52315169607f872506521d2c2d2939b0636368c9cf8d0f07aa102c40a93990f664dda9ccc813102a428c3d99398a73f0c6c6d18d2f116e12a29cdc5a50e4a4454870c3e307fa0c6c0c691df02de43ac37d86f719da17c40ec8d9b06a205140a5814f2666161c3714f77a1c21f0a2d2c0ff0e4a0ca43a585a51eee06d29ccd3990bfa3d645fb53999eb22c6a7bbc40323be3ddc06b81ab0f124e2e06b84ac9eef4a041ea840b102a1ecc98e8f7726ef3d645df531d9eb22f5a7bbd1df25020f5420588130dde1b1c94083d50816205485587b310261ff41cb931d1eee053c2aa872b0d7e0d6c1ab81c1029e477c377840326064d649ba933324e206aa9bac16724554d66186831d06e20554676933381ee4dda84bc15d1ab7159c445c405110b42940d046c78ffa1fb40fc8395273116962d291148477020c2fc823a8b4b477c940867d07aa102c40a90ab0b4a1554363872c8b4b4a041ea840b102a42ac3d986ef0aaa))) (q (ReplayFast.packedGroup 6 0x390c676540f83f23e9aa06c60d22ce176c3a7525387c243243dd9252a81701ac053801301f9363632a8d8ca80b17cc346540389a2151a862c4db118d0d161a283ca9d87086c2f48187070d350e88a8d431d860c6c0b790c51a5d3b0e6a18ec3005a350c5ce8c2718fe03fc18494032809502609b818aa80b07e4a0254079f4e37bc1178f24a80b00b46a9832901fe069464e8083073237a2a01c02d1a8603fc18483e3280607941448a0514124e6aa01c02d140a28241f1818906a20f143248e7100824e6e0c6818703564ccc18e83caa5570e642fc8fa70d463e72862c3870bd2086c03a81aa9a8703fc0da90c5005a282407f818d05fa4f9c6a1831b041e05149cd50c5a22a435417e875f005a28145048d31229a5014a0181d900fe095c2f6802d01fe1d7c8a686551962354c1948895193a0f8486284b7255550162f081d907c60f14135935b06a21ac42cd85b50312095aa01c2fd0ebe453469885e1031a0f8c1e5831f0dfe00b417e8cb11aa60ca407f9133112a035c64e83e1218a12dc3cd810ca803084c8e0c80f240a06448e08378a7370f8c1e5939b0296462a8a9c07322a54ffe33782e8a7fb03641cc865aa7f701bc418533b80de46226dad33b1c11354e0168cb28c6f36d431b8d52a48305f492052b588024ad29fcc15519d94fde64a85f3190d44ae179826722554fd61ff90ca9b6b190c6da512b87fe44aa9f9c3ff0cda487c990510381b2440a9f8c17f070d4fbe1fe86fd27bd4fb61fe87cca7d74a64873821700f2146a996d0c9217a04dc99653e98aba42c29f3c40310f54f9640a8e9682570c740958350a7974f2c64b53e387aa1caa9f0c6fd0ea94f7e3358754a7bb05540d053db90261032895c66f22554f663d98194a7af14d40ca53d58fbe22ea9e9c56109454f2606b819ca78b18d4311539f9af20d5a9bcc14f06ad39c61f18e7106a14cf603f818aa67747ec7d34d959b2a129299cc3d126954cbe33c8e90a56b19e43399338a4634e0c0ca52218c4a0a128b8c5610e7d440e6968b74a1c319241564ea1a56a0f443f393b49d1f11242464e6184de188a72fc681021536363778754922f19c431145c7888e1232139ce8f25223e9a0ead3350a7a068a016c02d063607541398d4f07ca03fc0da831787f206340b78d2f07960b6c6764273805a0c5c2e380ff04e5171e01683170b8e0f9467f47338ace42a22e3c0ff0b8e09ce0da83fd06360f940c6816f079633b405b82730c3e03fc2b08d8d0945171e07f81b50b4b0ff41f2831b031a05bc69790eb07960e1c2f4826b0be2366c39990db25910c5e016831b0b4a03fc62383fd1b460f4c1f78cd9261e48c420583e310260f2c85187ed04ba4382126d0db1e1100b60ea824d122e447c3af802d07ca03fc18b8d69261e0f4c20090eb079609742e3881508160fb498389e317ae398406187b70fd209fc0e48351028a052c44793368b8f1ecc7504317863a0f1c0e383d32712158418b87310c72192c2e39307081619ec40a90db26321ecc258922101e635560ef83568b8f0c7418f83c7078a071c86d859b0cf208348ef8e5f0bb6026485743178ac20c7418f83c7078a071c1f2874322e21b7c44b90db0a8e4b2437c84d0859f1894398828103920d4a016c40d102a1ecc409875f07ca100407f930f21d60f4c2b09221059e358c0da802d062e35a41e583511cc2097413681df07da0acc2d582db265d0c5e86d83e5080243ac1e2831f243e0c5c31c9102862f0c741e283e50e8645c41a38d54805b436c6b1840d102a1ecc1e9922110260f9420090eb267635a41e5835506a2398412e826f0d7e1b746bc81f107da4b249418fc3005a012402185ab0b8e19e420885a71c9237c40df8315062e3f3c05e80090c2e496a99dc3e508020f1418f921f264219cc2cd92c90c961d0a90fc4010cf20b942f491de859f1d7c20688150f660f4c91083e501fe0c2c167921f0e620d5290fc40d102a1ecc1e992210ac20f9420080ff261e43ac16787310c72192c90f8356a44304dc0a79220a43f0c7418f83c5261e077c11e81b51cbf100486d859b111e19e417642cf8ac20f4c1f2840101fe4c3c87587430dbe397c1e5826d059e487c1a88137244306540c9855301862fc290fd30f03be06d4159d33d19da436c1594e5f87ca1d0c98783c5063a0d1c8b881b51aab0f9420090eb21b64b2433c820d23be0bb42ed888f0132095a48bc3e303aa093448b8cff0b4a0754126891701fe325c2008397036a3f549878d55273d358638b86ef112d245e3af826707c6245c6b0938926f2487a6b0c3d308021d7c13383e30b4a03fc2068d61102a06d486590eb0f66397c99d922126f31944695533b87c6100487592050dbe053c2af888706ae436c44781e72676449248bc3d308021d7c13383e30b4a03fc1779389081a20543d9930f219643ac72f92210dbe053c2af888706ae245c3a1535981760ac2910c3d3081a20543d988170eee03fc13383e3219a194435f834722e20ac405d81970aa62ea451f85f525921c5c33c86ef26e1397e1f182750ff6433436f834719a24f241584d958176065a126c1d51b2a169407f8307049a4a0472f83d3270645447ea8ea1872e39865eb8d5f1915397e9108c96849b1d7c94083d3081620543d987e7049a158472f424da6b24a041e9840b102e1ddc40c8779102a) (q (ReplayFast.packedGroup 6 0x51862139122a8bf16ec32941eb83d60d5aa2ec1c503860b92109c0f30425516e7e68f2704fa3922a2cc35124da07c2a2bc20d05cd411633a90449f733ee48cc5455898a157421384ee82fb162c329417982fa05e4015545381f63574a28ce4b00f20b8a174c3c505d14b3e18d93b884270b9c967821300554626a21872c9f73011c02483569d433de45d84e4b85d20b8c2f291888c4302dc3104dd1858e042c3408ea09b9f373c6e88101020a392a126c5611f7218e412646318c62477a34fc40302fe1a7aa27c4cd0a8d34d606b81a705820da41b58d350fc151361e8840aa897428c3f6819d05820554a24c1f7070550ae0fb8ed8a8471bbc38a534da2ae1b8a936c3510b860d52920c66b19dd45661fd9240a1ab0c6c8ac4ded86a616fc9a647e587be47ca1dac25304b601bc898402d805a0f9486a942b28460f74061825f0fca37b418685610e86189414287eb0fd2426495d853924da0fbc1da54478ac21d0aa22cdc9050935562df90f88437052c6aa402d805a086aa21c6252101496e10081ff24b551067248f8323320adc74047e587ba1ec43f28193288209fa6f6c3dd06a60d540e481371bda064aa20c13727754f3624e91c18096466210dd0d5043632cc6138bdf0e3e0f7c7ac80c304be1ec43db87e904fe07241ab814b028a49b41a983b7140a282407f91c0a4db0c3418d85ab07e631fa86ad3cd2882508c06183dd0dbe00b46138cb1194a097c2a98d5f0f621edc3f687e924da43545aa80d907ee21f434082c6a1ab00b41ee80c3184e1b7c6528d5f0f6e1fa493685610c4a1ec43f6855304be281450480ff031a510c43e84b70d023274162925d265207dc86a54438806063406b8ced22662292a20d3cd287f0f94a1ac7570b5150ae0168c26a847086c0168bdea7fb463c0089198a7e319ac8ef878909514f3e86390bca79b1afc10d802d19663de45ef53c781b234b45aa53c586364fc29d4c55d09394e6e6e684aea6831bf47bd53218de6130c291815d0a114ad618d8da28ecf1d9c0454f799ef23d6292bc1f704a137b66e4827e9bd308c47c64d538f76354a6ecd1e5079535ce0618bfe9a7f37a46ec82311bd934ae33093c48c6f1764a11421b8c6e086c86646018de6130c1a4c5671a7d086e10d81d90c6e0f8c32883490b4b099c17782aa869318dc328856107c633fc07f81b5031a00b45028a090436076420185a510f634ac92b834903124e641458257259218046b952578c6e0f8c67f80ff036a086c0168a090b4a100c43d8651140a07641a883c524ba495c12b8099273549763389320a4af477c2ed8623259148a60fb85ed04ad47069e681b4a37b0f4c9e350cba1963cc49148dfaa19750d411682331e2d41fe0be817920fd3d2638b84db0e350d1e2238516843746f410d802d0c6e03fc0da90cd0c6e063450486dd256a4d0210dc02d0c6e086c8de8a0514120f8c07f83090c8e06d49878f49110e1cf434d8347063a21da7a4c02d0c6e03fc10d8309237a281450481b50eae34c43a985e10cc24b221a3c02d140a28249e7942a84373d2410d802d141228141a3831b2382203e0b9925c868f00b45028a0904363d24902826701fe0d1c44381b5111e203c1714347805a31fc5ce821b1e920e64133863707c603fc98790cb068e0aac3988fd49e93495c10d424d9a6245342f0824c84373d240168b9d184e086c9d4941d18fd3d2607f8f4927f950f60808df0a7fb00b45ce8c7f184e07e420193fd16a950ee7e78fcd287319fc7e54d2b83b20f8c69582ab1a520d4413586d70dba0624128825b0bbe21bc89854379c023e4c1128f3aa86b376c1138de6a8570f8c1e5828906a150a67c182bf1f9d50063a987510ce2460a990c6772591402610c923323f6177c6fe8fcf046a402292bc3ff222933ae28d806f19d518de31b91bd880644527a4c3fb0369350e1f090c88ed319243544087a4ae021a132c2650ed1340e68d80bb1a0518de9908f49005a28145048d432802350c33d8d4326da4c846a18267005a3d245028a090c6e46f29b6c75f25414cb633d82ec9e93350c7a49321a642447c6a153219a860bcc3af52f98ace34f231bc26707c607641558625040a18da8dec67b112e17a4990480f831a099c90f880f237a4be403c8cec9e9319ec87a4ec3894e146a741c31b070538c61f0932c9a270f842aa8d129aa723143974d439a8600b407f8e83043638c410881b507c60c6c0c693991b3607640168a051412354c0b7825b28520e1a718c0ff036a00b46a18e83043607646a98e30843703fc761942b036a4db418d821b0bd23d22a15cc27173a086410b92910bbe01e4a1580d903562d52741c02d1d064ea463f5433830e09429d4c0ff21aa06d2741cd431d0607641288d5383b2354c1f1818927520d42741c02d184e350c7415431a66606aa741c02d283a2e72718c25b0bbe4db48984dd19ba238c40838e82a85f1a5c256541387c6504aa15cdd128563a02761d1fb00de0c6c761536d80ea4db26e7cdd11b9e040c6fb542d8dc60d4aa15c2351d0d50a635885b50b354ea62aa83e1078a34ac86f86252751509e2ff859aa84b459c30694238bb61d5273ec36b1dcd398e7408e6306c239f2a10c4470955507e3a2851aa83b07e41cc8f82a83712a498f9419888e12a2a0bc351282b0f14154541383ce16d41a954119ece) (ReplayFast.packedGroup 6 0x18342c686e48da31eec368494b8c4a1282402c3f728951b4646290e4857743b43df41fd8c924202097c02d025e0ee41db83cd077a07f45c78b97173a0fa41c783ed05760a2c14e8405102a1ecc934908117510aee0fe812f01fe06d41dd83cd076e514c5cb8b9d07da00b45c7838f17621c7c187894f12962e142028813102a16ac3d990ab04c2098c8648139027a4f9c85e8f830d8a1b4492d4295852a06d20fec12f03fa03fc0da802d052b4d0c1f44273a5ae217a0fec12f077a0f341db83b9005a40241f481fd18ee311c64b93cb19660fcc2028813102a0aec3d9828b053a49a4132d08119a507f6097802d07d2402407f81b5077a0f341db83b904e607f4184828b053a0a54351869b04ca201463f9281080a20543d990ab219249a485e84a119160cec21380031e863d1423a8c86900b00b48048805112b309c30cd28123fa1012132c02d112a31320fec55504ea00b4804923303fa31fc9408405102a1ecc8558d1b24d21cb405d8c8b0c4a51b467882ac83fb48cc2aa871f005a402418793e71f0606ec0fe81f91332309c9408405102620542d587b32156432468d872d027204f405e861904c948ce01693591899440e19d90bc84e704bc07f81b5076e00b41f4948906120a541de83b90516402472d8f4f04e6089c8208db58d324532139c273020236d2097c02d025e2e3c5d88b9707b60c3c38f8555173a0e3c1f694672206204c40a8ba90b561ecc855825d1eb2346c396923316fd3a865d8802d171e1b2c7505233817648ca955d343036949a61ec855302820652919c625264d47f687688148567063405d80d3019a042c06b82b2a20715540a09268825f51d409750cf913a2f7a32dc3e10aaa1ecc855865a9a070fd4867489d8d963de232dcd1b113a1cb2097c12f005a03fc0da90091a0631dc6238c97279632cc18783f307a6102440987fd06de1bbc15d83090d36477a15dc3f31ac6196c06b82ba9a0700b480480ff036a04bc38f8d0306120c0c3509103189a31fc1ed92810812204c40a87b32156432468d8d85217a0ccc05d8c8b0b5651b412e931ca207340c07f83090d360c0c0169009112a440c402c3f3061e15548ef86ef100a216a44ac0ff061200b460681f927ce22549558c609a071c7c01690091a06313460d8c7f07b615549408409213e204c40a8bd70f6642ac8648d1b217a1cb48fdc333017618942d5825d055d340e01690090e3e4d641ed830f1a064f9c7c181f9188a309c2aa936b2502102440988150b561ecc855825d1a3647f43964d03a6b20c3c1ed802d201203fc68181f90cb63e0c06b91fb0432085c91994790bbe006c0088e6b01a9340e38f8c272502102440988150b561ecc12e8d0326ed4d66016900918b2303494083d5081207e440a865b1f061ecc06b91fb287a346a993d46d263b0ac4678c435086607ca097d31d19e22ec40168b8f025e3e5298eccf1005a4a165c78393172d0b461ff82d1229a34c416c86b919da48de0b3832699e3447c678520b805a2f3c7518c7499e300b407f81b5201233c463b8c47192e32cc18783f307a6101440987fd24261bbc6984cf1805a402407f920b189a31fc1ed9281080a20543d9931d2192346c0a080bb191615747ea8cf10611482e016900901fe4e54016900901fe521c184910303f200b48048fa72012086410b85df0b0200440f98f4f1b6a47ae1199040a2071c7c0168c0d184e0c3c1ed9281080a204c40a85ab0f6609748648d1b0c92050405d82b1187251b476dc0511db53e56365904686731ecc85590c9067242f2401c15d0ace0dc491b81a08f730054193412fa23e04ba0d2c40521ba0cfa097c12f0d7e00b407f87b906064024a488f832796069498e8c7f0f664a0440a9162834b00b40fc8c0d061e06923dcc02d171e2dfc5c28bb1172e0c3c12f83df1eb20fcc38f87b8834b0f6c5df937703964a143da412f81fe06d40d2802d07fe099c0c683cb238e04bc6ae48018b6a1b920d2c6bf005a03fca428309034a2e3c5ce8bb1172e0f6c940838f080a1c7c1878813102a16ac3d987f704ba346c19f864923d5069601680ff2922521418481b5031a1afc804940f229a34c487586550cc21a5434c86650dde1ac443881a518ee311c64b93cb22060fcc187920b06dd06960169009034a0f6c4008c7f25024c9c202480187b600b4804830f1f2a0fcc0fc9213100620043f88817059210149e34f958e3e266c613859b250210142e18813102a16ac3d9825d26b2346a0d2c02d201203fc6268c0d034a07e46308f991f3a11ac7ca540f805a4024a0793cb1f4d503e1f5802d201252341ed948f281e4f3c63f5491843216342c086e4a91f4f3c613548d98b2522e1ea93cfa79e1012a42c02d290a52260169487a0123f52a42cb8f173a2e5c1c78fd4a0134024626839b18fd40261c8839518b10aee0fc8391061e3a047c19009057616aaa41c39b1fa9520687f83409aa702ec2aa83e11aa6346aa3fc2af0556034c7b2547d8eae4eb2a3dc3d1050151e6724943da87a3a02896c3ff225951de1e88284805b00b4a3ac0ff264551ce1f28ded0e8551c61aa804d06a518be0ef862ea8df0f9436f855f0e8551b62ae84a4a61b163c2f0930d005537be1158dee85a30634168914ca8d703eca34c67b095d519e1f68404a51b4a3417354658b26162c37f5463898a))))) (q (q (q (ReplayFast.packedGroup 6 0x432405e80c1027252141f9886322cb47f42054863861e0f645018a070d96439445c88bf0ffa1fe43bb836f06e20cfc38b806522ca218aa42d1fd18363a5c63f4f8180920bf401680ff1f0231dc6068c5918ea0f841f7874b0816318440c84b70ef21d7c846d14d0caa50127c0c403031a43ac02482fd0ebe092e1ec818d00920bf48a6865502de33b406b824b14ce29ac5368c47196633741f7839d1176204c40a88190fda1ecc3ce82c724d20984669855d1f02100c6ab94009f0302eca42810884970f6401693e10d96439446190991a36432405d8137294e411c1ce8335196232947c08ed7049632742f9908ca96f1b9427c54b58cf6525aa59c18d294e4052a58c6cf19a552be31282aca3db0fcc8f654ad826e13daa55c3cb26ef4ddc2a354a98b36460c33b8754a94f1b9c2ae854722ae139437285bb094952161ec80bb264e064ca42810aa94b07dc32a82c4a9471b2c7e854a18dfa472aa4fc67723bd41fe13583c5031a07740ed918320fe0e1aa4ec6bb099a0c9aa4dc38f28cd1ffea4d87ff18b1526e1ce839318fd52661918384a92f0bbc10583f921e952569f08ca4a927133c35e5491899e04d2a47cd1b18ed52361e38eeaa9130e241c3820f078a4c9c157548783ba1ba2a42c055027a04e425b8766a9030f4c2055475888e1242a29d0eb2691512e2b0818d227d510e2af913e8f73432485e81370f710696187838f034951061c78c96a7c349a48778d84a75b1f7c9344e379c6e0b129cdc3e719fd4e1e0e081c304a54d4e0a09480a69306342b0854721b6433432884c909ca440406980cd02f250c2024c0ff036a51ac0245337873a1022968c6450e754b16379885ea4c3035c676913302aa4984655436d86da0dbc0aa86ef0de64b4292bc0a5031548e60b7939ca3b709ec2d54975896e32723bdd199034e0cb2366d14d05b21b0e0b78cec8093012488a431787fa4f82142c6c30d9a15fa024c317050a2efc0248bdf07de00b45e783d9081600b45e7897112ea03fc40a87b324d215845f886450ef5458e304808e8ef706343bd4049850a00b45e79353062e0a145df80ff060e2f7c1f7802d179e0f644b88975031a458c40988150f6649a42b08bf10a8e131c02480bb23b62f5c9f3830f24710b2635f82c8a473358c9cb86770ce2355c9a451db880606342a384c902de50c40e9c435093d01261428317031a2efc5ef8bfd07de458c409802d179e0f6440a87b324d22fc42b08547099220643ce80ff060e25c44ba8b7f032e14e40e98bd7061e16ac9f38e4928820264024825083a70fec0b78e49035650c406b80490096042c7938fc3096e074a750c5611a4b191425144df8986137a3bdc4a3093a151c21a8433098e46649cd4285850a0c5c195c7571a590a1607f8307005a0cac5c78c75005a303462c80c307ba1dec14287ff872e3132142c3ef07ba05bc67680d7050a4aec29c840b102620543f690ce8ef7097c1f780ff1c92359440988150fda1f9c91c827f19da07240b7818727ce0942195c0ff060e0cac613839d018603fc724877b0ffe4a023bdc0c3073a0f742058813102a1ff43d9877b03260ecc09b84031c923494676913302aa05bc61f92611835349607f81a723323416020818a8ef7030c3d98ea10a724aea195c25f01860f7407f830706560fbc1f98b9d196231fc682816f19da035c1428193026e0cd413f87eb0ef64cf4084428584be030c1ee87b10f6e1fb43ce87e90216042413f82850d0201fc0e492570589341672487ff82de33b48cc832d8082011c0c5432b84be030c1ee840301fe1ffc19687b70f661fa440a827f08160cd45ce8d2506564cda196c0c307ba4aec0c9853906590cae12f87b106561fb491c8d048fff097c1ee84031ac6392475087ef0ffe20542058b9d247233b4899815502de32ac8ed86f318fd48e606b9199058201240209256a46b4e7408551db880a42fc63f4e419ac616aa196c335065a390413f4d259d663494195c3d706553a861ee87b30fce1f840c98d33865e09fa18bc317222918863108d328f731afc8584621878a359a18bcea1005a0c5c5ff8c7719660f7431084030f72325c187838f07da4dac40988150ffa1ecc95d85390b56097412f8c4705ee19b4748923905c91ee66b98bff080632cc1ee802d18ee0e740b78ced01ae1034409881510321fb43d9879d2576042429c807f219e4b146234621862e2ffc65983dd005a31dc6b983e9031a03fc201875f073a34c420686ef102620543fe87b3257614e48ed8c970c420c3c1f6885f1caa16ac0aa825d19da0f2c8cc86b90f71476e8a6816f1faa4e5467643179d420c5c91a50cf84be0fbc16087e103ee0c346974317805a0fa42aa90cf18b22f3c7ac87b3213e2054606840d07fe0bdc8ed83970cda0c5c6265353873a2f7a867d353073a433a962d2c527594d4ea218bdf21da4d4a18bd387062d510e7ac87b3102a1034867543d861e31fa19cc3e10671503e05d9442a78f0c846b3539585b20c1a91ad20b0aaa433c1ce885b218e103491a53778992131c193536b87da3592310c2d1060d0b7616e862086571ec43db85ab0fd20ecc195827ea4731bbc91c5359827204f43b84ea19d422dfa993c0d3019a00ac893832102d248aa98ec0bb22954b5e72a8e511e7548ce1198fca8593072419f42c585920ebc1624cf18b6a) (q (ReplayFast.packedGroup 6 0x358c6b885ed0e2e1bbc1b48e7d056e16aa6b8d2110e8a3b824bac02d03b6313460683ef138626fc1e98c770e3e102c40988150f6642aca4790c9217a39d405d80bd018204dc31282af055a09741e282690b560c543648c69028651b49ba87a3228201543b041db805a30341f789c5031a100c87583d303b633fc328840b102620543f687b302de42344ba8c6923fa154c0ee91f5032d076e1f7802d138a063420190eb07a631dc6b8840b102620543f687b32156523c73a80bb0c4a0abc156826903ba076c8fe817912e935c601680ff18ee1d2c630910f18de14a4803436d8e0e0f4c1308049005a0db49f3928120fe35c460d838f28ce205487887b3188e49a48be4d71a0fe1c1c1b6928127ce0f4c1308049005a102c40a87b324d235c43ff917d831a158486d90cd0d7e1d5c20190eb22fa18dc86880a504a207240d28c8b2302451a8bec25322fa07240d25181a6ee4e628bec2591f9602949fb4d7187a64a04205881527ce35c48be50f18e3e43c28bec8131ac63e0c8788c97061e4e5c2d58745056e39f2878c81521561ecc4098d1b219242f48fd8e74a0ff012467f870706da4a041e98261081620547ea8d71871e0ce464b436d831a100c875870704c201246b8836d133641fc1ce840d102a05bc3d9908d24d230e283fc36d1336063420190eb188e4f8461c907f0e8a1d7c32491fd0c0a39aa83fc16f031a100c87591df07120e1c10783c506464c9c157864f23010db61e983ef0816204c3f68403031a05bc676897501ae1d141b6839d1ac64e5c92585aa9ae31c1c1308d6d873a3f52383c0ff036a00b462c83d904c201240c6840320fe4f9c63f830f21e2433435f87ff1472329438380d719da061c0b3825128f2471c8be4a3987b228e2383c02d184e15848668c7f07e631641878403031a2814504926123be19549bb83cb273209748a391d30c6e35c46bd87071ad939f67c18e811fa6069c73e5261a19a1b540168cff0ffe1d5c65886bf080628145048745115e1bfc31b9211a50650e47e750f1805a41fc3ff8cb30aaa1c7c6138c7f07e600b462c830f080606341ec86cb10b622e445f88c30b561fe484c825d22ee43c283fd07f08062814504802d18b2309c86686bf02de423465292690282154c3d887b50fda21244ba90d70dfa32aa846d0cd0ca233fc36d91fd291141fe0168c59211a32cc9f08ca50aba15542018a0514121d7c324885b1186426468d80bb055a41fc157508d99662814504802d18b234c437b86cb202a52cc37386e5264e07742da921084c303fc13081b49b2b17047524d3583924a2251cd35324d122be86686510e8a1be48829146912b009400f80fc8de30ff4a5486710ea9098644a8049005a09843788c4d18b20f4c60683ef080606348758651219a158435f840b0ffe204c40a88170fda1ecc3bb908d18d24b1c2a9819701761edc637913301ae22bc12e826b058e19548ef8871094922be1e582b10d6a521a3dbc6f30a461c62378c02d18b20f4c60683ef138a100c0c690eb0816204c40a87ed0f6633fc32890cd0ac205bca29897518d247f42a985c11b290ace05d84a484c3012417e8895056622bc94083d9005a433435f840b0ffe204c40a88170fda1ff43d987f70eee49a49308c3919a2322c1878341026e04e409e932919da035c32b8403147a28e435f818d0f6e1bbc3788d3523be0974130865507960b1435a925b0b3a1ba23dbc7170be61eda994c15502e20dc43798ccaa4c30acc0248895115e00b4846c18d0ac24334328840326ee0a2c2b0854709ca4402457c8af073a103440a87b324d2514c61c4f818c7619348c1497599da035c7c048af87de05bc67680d707b2100c86686bf0816514c4098815102e1fb43d987f70eee49a41ce836d068204dc7c086ef0dfa1c6466585290f6f062c0528cb886db0ecc186944905810ace2018895009200b4504908d056649a465290cd06da33b406b889500920acc8668a0924d23294201818d21d600b4846855f26ee4e648a3949f112a01241598cff005a42343ff90cd0ca249a4652855f01fe1edc09b802d080628241b687ff0d7e0bf465880ff265222bc3ce818b00fe02944ba810c8f6f1afc63f830f05fa32c41ec83410fee22a4994436d831a43ac0b68167238e0f2c14582690512462c8938099086a014a159d08d184e31fc18783f3080600b43d887fd0ffe498444a8049184e0bf4658908d18fe0f641878cff005a1ffc3da87770ff21edc3ce87b10ffa1fb41f98a071406100c0c690eb01fe194486685610d7e0d0419f8139027a05040e48ca506da07fc99491df0caa0b1c12e826105621d9405d82b30f06042425b808aa653063437787450e2e17cc9948c9ca11b01246138403031a43ac44a9453194a4234934545388060634a2951fd8e8a44148c1508d82de33b406b90cd0d7e100c3d887b50fda21249a48ca50282154c86b8cab0dfa3e068ef94a50711225607f81b500920bf401680ff1f02225463b8c5918ea1d2c630875f07c200b462c8c4d181a0fcc20588190ef212dc84648959f02012417e802d07b222546238cb3192e0fcc2058813102a1fb43fe87b324d2334c3af855d07e6100c0c6914d1a621954377885f02aa33b406b91fd058d22560248f8105fa1d7c44a51fd84ba52aa44ac3d9009209d40168d310dde1ffc44a86d11a36) (ReplayFast.packedGroup 6 0x7049d190cb126e234449c909f12813ee633584a923be3e3422385e70d3a184490085b51f721282a58c3d3032d3e3633584a923be179c201818d00ee4c0c22892e51f1a0f8c32490eb295e47f406986ff29064ccc18f86b1051e47460a283589f1b19ac254807723be179c22892e5031a4c0c3ab94b10dfe1adc35894b90d3a0dd48e885e70dfe1ac403b94bb08a1379ea5e8f831f1a08d46f354bda97a37ec1158df0a97b08b41148fcaa977124c79193a2a9733ee4a5754b38a4e14b465154b1a5ca477c2f386f729614b9632092e4a9630c6c3718fb9295e4b740e18d2ea95f1a9c2508609240152ae228858d09a1529e03b85e7007247a422854a58b365174168548f863a523aa4fc59b0dc607041ab548f828a04d2a44c1710a2d521e2a693e2a90b4c6467754838eaa494498f533fa1d64cfc1e55479a18e1032a29c52d0a622b6aa24c58d0b021b8aa13c1c1038e509aa20c52d16d54d161ea934527c550b6a1692eca8730764128542da57a0fdc1fa8c12a84f16642c4942ca823347c1ea879ea80b159485453f7a622068a9edc3f725d94f1e57f839916854e5e2b2819ea6ef0e5c58853758ba215f29a9c3ef1d2e513458f53498a6214b464c521387e6484a995c873103a1032994c3f10346428c9ed52bd8aca0fc495e532786aa1ac48ca52d7834e4ccc18e922aa32b49b48ca5289902215ca942c5ed0d4d49ae18e9332a4c34cac206524b8ac61412908cbb707be30aa905d26923f2340a8fdc01d0022054a8fac0d12101475e3ef944c849b100c1264fb78abe3edc39d8741228e0edc33b8752a193340c6374e519ca212826e4d3a71b92432273ac3e10f6642ac68d8e75017652ba51cc6cf147145a635f873e85c7082c07682e2a1e316cc87c50eda1da52c463b50ed8d9643b2040c08124050b4644a82d10b35276e43789daa0ff008c19091d6a01340249424eb9a88231da139c6851ff904be1f68272809303fc0da8049044204bc698914d080650447c98fd50442088c1158f3b201e16e4a06486f8046007407e46cda1b645a22f8c49d0942150c145412f81fe04bc0da42d190de009c07e412f809208842f880ff06121b340248221005a04bc1f382d08fe7072c793433784a60944052860a866b0cdc19a8eb88be3012401685f1201203fc110830b1fa917c607f81b51a621bec8a683fd009208843f9824d077205bc2f88d2f05c233b2126c18d21d609323f9c0ff23ea0c2c016804920fe33745ff87f318ed41fe016804901fe47d4185907f17be520c5e7507f805a012407f91f50616482c8788fd520fe32c28fac2210091479e0ef809904a1471e35c8326a3030c3c401c3f5100506661ec8198a2fb072c5ce41998aa60662896c1f90732479c9095103866a3cea87bc169278d43c60e5926a9ae7113428d41ef83de39440fa946c8fe7072c3f992d70c5a35ca876c6c918d142361878a38a0ff0e7463a4e7d879e0d02720c15510bd35c6409944c99ff0a7c183497587aa1cb2397c4cb0a8d1c1e2f39168876b097c1eb87e086630f6c39742b78b0216fc1da41db8fce1f841988280809300b43838b8f173a0f4c4ba8b0707e20adc024875722ca2ec2024c2b70e0e2e744ba8b0707e20f4c4a8894d005a2e3c0ed84010092102c409881521461ecc9348ba9112e19ec6a78651219a22bc73086db0daa2eaca548d03172d25d60ed934300911c1e07f870703690dbe18783ed28ce4b541b747078092076c13382ef22591b4685294668c330f9c1e542b7a23e076e07f81b503b62e745c283ef005a2e3c1ec894d009203fc15b840b102620543d990ab24d22ea430c8bb107ce1d5c32890cd061251fc12e86d1173a2e3c1ce8b97061e3902368c403269118668728b8e856f076c02482b707ce2ec40168b8f07b22e745c28e9727c220545d487b32156346ca078e74856f34b40ed8b9d170a00b45c7804901fe0c2415b8cff17610ade1f783d921e23a5a0edc0ff03b606d2132c1310a8d092e88190c883b7092c02481db07ce0f340168619181a316463b8e97102a42ac73a862504ca0bf468f82b718d11866125804903b60f9c1e683b7077200b436882fd0e0e1ffc4ba9281081220543d992690c92186415b8cd28c3300b43ff861892eb01240ed83e705fa32cc9f08ca50c920ade2ae82b68e0f05bc8ac8d2f070e070c38382fd10c629b4623925907de102c40a91fd0f66077493482ad264e334a431d0ed102a1d2e1ce840c8e0f0bf45048cb324b24f848fe8ca503ba4c9c15646d1849601240ed826587ce1d7a125c04903b60f9c01680ff0496099462c8c770e9634b40168c6118ea12dc7fe436d83ba0ab2132c04903b6092c6b683e7196600b436594b30da245da125c1db076e1d4c32a804907ce0f3401680ff05fa092c6068c5918ee31d41f7874b0816318440c84b70ef25012125c24b03b6012414e829b07ce0f341b69281081620543d990ab24d24394132424b8092076c1f383b91a5e070c1254273871e09ca1b6c1db00920edc3a886ef07ce0f3413a802d184e2814659824b0aaa31fc18783f30ffe1b2c36890f7032e04e409e80bd10c50da62e086e8856f063433586a70c1218c20edc0ff03b606d2130c605284d076e38383d304c20124016836d181a0fbc0ed93e7189a25d467f90cd0eae1afc63a87ff0816204c40b87771f06))) (q (ReplayFast.packedGroup 6 0x192c31c94e18cee1b32a6fc6450eae1ceaa6ec6770951536e31c8622a9b34cac8ff54d78c961b6c3a154d5879e4cdaa69c5630a4e15baa4cc3d903294c862b39320a7a3053c9e8549387a65262152c03b0549398619294928ceb19d473054d18792081431283bd055d20a62c68828905b1534416528b80f64a2aa61c3d32985533e4348d48a99b383c2358e26a2330d4c88c8350a9970f740cb54c981a20482a4cc3dd2931531ea628a230a3e287a029c1e500a55316292852b146d530e79681969ea305147a854c1825a062aa20c5b728813e166f98f8504523f0a9edc0d927b552fe06c92fa8037006c00880d49bbb37742b854bd87e25132138c2710c45021e2cd826b010d52ee2c08450a9731914a3754af87ba06528ecc54f23b1529e1f28742a94b0f4c74ec40b1d3a2052a4fd32b0ae550b60e0942ca52301d4948549987c22f8a404c4c9101152462399052a1ab063486a54858a9e21f2a41d1b1052e1282a20c04b087150b60e282aaa8373f246fc822f1e5d4f1e8d884a0a747012c2514f51899a3d429b8c3ef28994a4694888311ef53e267e38df704523e229afc5ff22614d362da85b906a54c562db8438a5cb15342a58ca8a5af068c920d0a5289947661e991429f73149c2968b649edf0f949648742996f158424e431d863a0c7ca01409d8cd60274257414987a64b9a051c155050d02760a4809d01461a8418082fd0aba4ea42518435233109560e081c304ad028e0a4809d0cd63ee407680e901ca4c0c25480a304aa043c65b91d884ab19ac25480a31ede4c0c0a791e71eda4b5c920802a814712a42ae93030146182422486a70c4a08142a384c725ba07040e18254a5af3dbc45a8258a5a70efc1ac524189923d427b6c1c11ed93ee60a4809d0cd64c0c969855d095201dc7dc92e50c624904a4288970792081496b86250d4d18c6335818d0c614b9633584a925a602742ae8569294e4dc296bc66b0d3a181431194a4a5a7052404e8569036a069c05292dea51f19ac257526b8a62326a90dc531198547f668189fe829319ac0a484ae819f033c0154f23863637b61fe838290130c7440441498cd612a46f681191bda04446f6866b02921a9c04e8f2301d24c0c0728625040a47662ae8ce1093e151c2288435099247627a8c31d1ea10526791866b1bda03940749303013a12a42ee92010c22162437084f502a20522791c66b095237b408a809d011e37b434e86a30cd6044479151d187a644be1f8840a9bdb15a46f681b485cf3d9c1735129877e3baa78cc0751e3105260a4802a9d4f004c00880fc9bdb19ac257866b013a37b4254866b01ee477c0c6855d1d4d37b66f6809ca1970f8c1aa4e0787c6486a6f6c66b01ee03ec78c930323be100c0d3814f1bda026c96b8e830b32506a6f6c14f10f5363e09b92529437211c26e409d813a19ac25780e924ce12a46c78f6f0232044408a8a1b23ce432c12c4a1b813a19ac25781150222046407484a91b1e3ee49338f6f0eae153c07580d726063c8c312869d0c921904894934914360f4c6f6845125ba132c37a87550a320fac0aa8e0726f606726f6c58d0bce1b8c3aa83bf076e37b2894d42d15fa379c6f88fcb1f8e11e45804f23a51e1a9a6c7c66b013a12a42248757095e0394074926726060464088811525ca52bc34e86351b1e096c12c938703be439c015859b063605140b494909b1f19ac257811909520444a5786350c9203a401c92e5022a11249818d8f2252124c7918497262a1d541df83b7269a0d4a894c31b07fa0e1437b8e830306527a50dc5310a5a286a84dd09b08153dbe7dc90e69edb070c1284f21a0be41dc2338e1c9e3344bc418936e9d4f3ee498a4e07a88234dc57ed3c707420e5c57e4de387fa1bdca4c40538296014a04ec66b013a12ba6eed12903410a1e2b28287034102762b4809d036934fe8c187549a530c6c7534ac5a47e444a04ec66b013a12a2119cac51bba34a411382331a7d37765628235045634fa694cddd045a3c62562cac51a52088c1178d3e9a533e741128e06958b3d1479082291bc521ee0d3818a8be3052c2f8477b8ef621ec11382331bd521ee6f0822d1e3d1dee7b78e27044a3eea2f8c145266517562e086e2813b03dc07d8403031a34a435186a10eae17c417e809d1f7221ec3bd84a12362095c7b693a2813b0bf433591df0bce027424284290856444c17e866b2832477c07b80f101f6100c0c69303158a506c43d94650b324794999925104ae0d2c0d385d4958b100c37b8ac526b6095c695935e958b070411e8ac51d0502762509199013a4b4a2f8c66b23be179c07d8403031a1a84981830307c643ac2f891d1094246c415883c504d621c41a951d1831a0f8c87580d324d60a2a2f8c18d08060f8c875866b23be1a8498194190be210a421591fd2666506ca41831d0d620a248e845f1831a0f8c87584a10be2034c9354d299a523ad2a52c0770e8e179ca5286f508a13ee633593ef07fa114437d87549f1b0f141dd83589a5319ac254875723be179c7c684470dea3ee473586491a521b8c69186109a53079c2da8d289f73100c33584a923be3e3407d93ef10f61bd422385e701e24c0c7dc91e701aa432c353938725b9432e34e8605087212827dcc4030cd612a48ef8f8d031a47a42a480fb27de21ec37a85e726063ee43538e3d25ba) (q (ReplayFast.packedGroup 6 0x41461cb840c9a4305dc6905005831a436a7adc01913e93d4ea1983829d33089c74c4eed8aba13da49ac083126929b61fd8f5294c3154c36790d694130f9c323873c93c70f9c90349c5876e1f324cdd26912a3489c270492b902a3592277ca0907a613bc9a5840d0816278c1d0839d07de0fc44a889c513364b3c49544ef94120f4c2778419102a1ecc529c195032615248df4a4ba18e4b9a51fc3e506a928de33586a8945f0c3c1c986f31005289e20c865101a24402277c019144e13bc5364a27826e285c51f8141003228dc5134a17883210742af84f093db05542ba48f7942e23dc2968a4a91ef106c2938a61243205c40bb8155126a27b41e98575214a4d2a075c021141200640758561142d1dce0d780fc8a430f4c85440278ab61d642bc4021883612ac9818021004e06cc0d7867b01f909260418a2e84873bb47f240198ee60064121852111ee106420e81892245090e20d841d0492145a00cc8f7083200641218a53049e401221fc55b0af109260c388f6848723dc00c841b04923eb41218fe48493106c1248f5b003223dc8148fe5049e41ac0c381891e063b1421f90b92239092620d801911ee09247f240198032008422988f7014e106c828811f1fc9414600c802108a623dc0538419023e40167f884551fb5294e529905308b241da529c45f08aa416a4a5d289118523de47b894a8a4353145298521147d252e20d84191296383c70b84551c39252e20d84191296106c20c905308b6417a6eec56507ea3772041c4ef01061dce20d8419083a41442bb87730a8d020e20c841b0106401494f84ef25b611a447b8475209a093c7eb52db91ee106c20c904908de41841278fe2a53f13bc47b841908ba115c2319055049e3f6247bc8f70836106494f5005a00a13bc96d846b08aa11b4041841b1c2e41ac1278fe4a5b7401404184ef0836417c22d84591c3a41dc1278ff0a00b1064829841b0832412c04184ef08be118420c8e0f20b6093c7ed408389de114c2c785870836008400c84190106029c08a905125b64e5c829904b08be401482d539788a6163c2c3841b272e1154235900520d54e5e229858f0b0e106c82f8459200a41da96dc41b083213bc04180190042114c82880a7022a163c2c392db08d211bc22b900520c14b6e20d841920a2114c2c7858725b64124231861120a94b6e229858f0b0e106c20c845d08ea4134802d42f0c1d020e277841b0832020c802929fa53e382c22e8e0ca53f11a422b8e14a00b387420d900508aa385a802c4191c1d020e277841b0832020ca8f886911ee15cc4a5c46d08c2412a47bc4712009020e27783e10832254404188f7035a24ac504912f12962052924d51d1a85415e18d83e32491354e0de81bf0fc129662b9929f10d123961fb94fc89df239407584ef2a2e28fc9f08a378b2e4e5a50fc2fb03b20ab2478c6bf1a99165e20d8419143d03ae2cb80eb0aaa23c42b985711aa615942b184ef083610744909489146d23c620c88f0948b106ca8d459781d629641f0855508361064a9085971a361ecc3dd8869118a15cc2b893130aca18949d491f31242531c25581a725b5165e05d80eb11ca106482c87250b0e106c2cb914b094212a437186250caa1a4c82b93130d922304522877920361c3c3434d998c4a129252cc41920b2366452c552191ca106c20c8a1f2a4103ae07588e4a59b029430640eb8832106c075848d01424b342ac9521a72e4f842778a3ea72f23dc01689c494b315dc86d40eb883203ac9cb88f1929621a2075c41908361234075818725b503ae2b185650836249425484ab0cd603ac52c84b911e14e5e9cb85550ade14b427794c78a4e28da9cbc4190836122c246858f0b0e02943068a298cd6506250fc0a10919239620d9517144e4e5c4728a1f0972546c5144a1faa2e289c2aa841b2a4215cc2b894c70aca158c50f891b144605c490c552187c2106443487b32156350c85e81370d7e13d48f98a1ea72f4e5ca8fc41912971ecc8558d1b262602ec4a55397aa2e289c20d841d0f7e21a42778a1f29e2288c28b84ab02aa035c0759397123554768779312aa3719ac25455178ab24b32a63c4d30a9a545ca6388690ae2159496d817112354b3620c92cd093e1894a8cc0bb1a25354e26b84d91a9913be20c841d0aba13bc9d4849f0d7e18946a95517a1561ecc20c90bd1a861afc09b84db09ea287a802c41b083211dc23290489ddb40142818eecaa2b114c2d990f2aa271b7c7be551187be18b42a6872caa1f16ec3989196998b33145d785f3174d33162fa85f9198954362f38870aa1701446be92e2aa1300b4548550787c21e7e3cf9312aa0b061c09a5503852e128a383c41b0e0d0d3e028834e87530fbc20583a9058d53f625c80d929f954061f88565228953fe1ef862d105953f62b2854d19f934fe1fc8d3ea9f7205440d87b321562044a7ac8ad2179501e0278045031541a6a03822904463792828d4f520d24144234906ea9eb53d482e845520f953d621d845d29e953e649e8941071e24eaa7bc2231f250a5e14b8d78a9eb416422b9068a9e73f4426b8fc2a9e3147c6a454ef8f66350a9d6d3ad08090af600d82bca9db157427754eb823a1282858c557216153a62fa83990e39539e9f1870508113df618d8f7ca9cb22ac9f1523d87aa18b491e944ca9c706347db914d1a62) (ReplayFast.packedGroup 6 0x16442c481c303824e1c7b69523066e061c05281091bda061c2f681c312ca235c46988e107da0e5c1e892fd11e614c47cd8efd06d63f4a4b2ce4d12ca257c1cb8e5312e24bf6a998d450d3a361a729c531096a40ba726c3d1030e06240e181c12a6639341f683971dce35946b18f271f0639241b3881304ee16aa726c1c70382030c7248e4d073a1c444d18e531ef239541a8873513d104267b68187038616442c481c1066e548c03f89632a7a0424731c4010386071497e4109939e236c73181af19da281406b80c307ba153c0844e63930e236c0e1801f004a244c07e80d91cc554f60e181c703820ff47a95375a3be1a5c6984fd3881222cc38d4edd866a070c0e08f171d9e3cd49ba8e9e86c73f4c76e83631dcd3b761b58edd1f053f4e7e98edd1de953de0e181c11e7653dc7ea553b9e723c9c3858f2eaa730f7c31684b3105954de365890aa84f071c0e08351029e509aa9ac1c7038247168e28352aa67005c012811b01a954c6a9889c90d9e291aa0dc1c1283554c636586c9136554be79b8f8f044a37faa96cf2704523c5aa95cf271be208947c15529802e007c01280d50071549e4e086cb14d1549632883e72859548e04f8f6caa430e3c20648cd835e2332a8fc3f12a3b102ca8bc8152a031ecc85592c89a4b156c692439187220e6c4e751fda3fa273aa7ec7b3102a47426f6c1c3038e37b2a77c567110926be4d786cb145525fe48580d912fd53964ae86cb12f1538e49d86cb12a9460606189369f570e3c8c046338c663eaaa63c3bb0c451ea686d87a8a98b1be43a6508d871e4232a54c66d0ea9527e2f9852f206d3d5636f8f54a867082c81a5431805a2b7aa17c59b081e176424550bf82ba0e4c37983f5217d18062918600a803109c88d53ff87e24deca5f426f84de536a9e1c5b522251e863d0810ca75f158c96e417b899a05ec28c53978df21bd42cd538b8a8215e29b4c1db06614d762b294bea68f0f549a34f618ac2535c0c6913d098e12bc2558f61081e13943a14f61895e12ac20793a88adb147c261856d1ec213823dcc7b321561ee299fc13729dd25464a88194a677156c3a889350ea54cce365839d29c9266e2a9814113351f0642487c0a5ef19dc338859a85230a4415183ca9f23176c35c859a9dbb0d941b08f9086c73bd41b18edca2eb39dc2554ddf81360254015404788be12ec8ba8dde803302cc0238018a5e74bdc95d49358bc21d0430e8934881f18742f1859a821304242078196a5c70f5489752dd8a9615ba966c8b91186428c84c81a3118f350c4638d1aa5971ec445c92c99a364c4c94ec0bb251318946c3525d82d205cc06550b38ce212ba694cd290dfd006600c90b29a7f006469f52598032538a703c0191c0d021e00c80869edf00647b7522f80324eba2f8c0190be1489e00c933e9f6f00647db4f8180323e02457c019115d05e600c8178a41f00649b4518b803252a2378c0190de1084e00c8212a08b006482251838032497243bc01910ed373600c8dcca28f0064a18513780325002079c01901e5449e00c9332911f0064447487f803221fa871c01926b9436e00c9182a00b006492c4f3d80324bca414c01910513c2600c91269a4300649654ce780324b725c4c0192591291600c922e942f00648c549d58032451a49ac0191e11166e00c859a80570064015492587de1fc49e1492180e212146738450923708f4971489f913e3cf2418c04721c5085e4188387042d173602091988afb17342be426180323db413047d58b661f5247bc5df048e4cea3eac69d0ca5165e1da88148b0f2e241cb8b8a89df4a749078c64883b0fc41e9854f2135106e25c91448833006415782ab016644da1b4c3c507760d42067c1cb0505032e00c80cb019d03ae24d83690e85020e00c87d50071008600c8de32089006620c8597004213bc20d801910d21ecc07583a5126a153c0cb80bb0ac2127a00cc0190b2e106c49280830042352427740eb8836165c075802109de006449285630106476220dc0eb004213bc041854f257a035c9664019948a165c20d841d0032145c0aa900511ee161c48d48f78106008427780eb04930fc41434083804213bc2cb841b083a020c293852d124a248428b89350306285a041c02109de2754944856501d60fc4124841b010623dc09b90930f62428c9c581a291ef00842778a1711ed275601084ef148a03ac20d841d1a42145c0aa85752146204c2c3801901d641444ea4f5b874210322cbc249035e29148a692270ebd03ae07585971eb503ae01081b5031a03ac86d53038972527a975c4b90ae54b6e1fe8752a59b092497550058042153c2774de9846a08c46f24ba5974a40141118de8a51314b4a6350059f06089c7e54249948a0922513c119022200e2511c0d713eb02ec090498d87a6259e1f7840a8493008427780190caa106c20e8249251212ac06b81a7200a145c2a480eb0b0e288ca698873103a219c3f683a91319092601080190b0e246c4fa83f1259a204c4fa944d12ce06d451382488b0f106c20c8586a59b428c01084ef083615940d1929f81ae12aa944c41b01f612aa2c7c49f094215843294587891a163c2c3841b08324b3424546d1871e0f3c3688d02a40f153c90352278ac24012903c3d32a0146fe1ea8e4ea23b10049ff50b9a2761022852c09d0f99348620d841d1a41)))) (q (q (ReplayFast.packedGroup 6 0x33848d847d3824a1f4aa14c4c7227922ae2a686cb1156216a9fac5b50b661cea448c03508e222429d3cedb0aba4f04a565357873a392299fc3d30a9e393a99dc655095d0dbe1e7836e834b0f3c0d2421387f2084a363c3f30d8d18061fa860094c305045305335831a4fd2746c5e91d194c361c894f8a59b05dca5042e387f20b8a952c60726ad38e617f8e3893af0f9c4eb525b8aae15e2319c7570c653e460e38f90a1e31a44878518b880252a28c0c3e52a2544de2b094d6a25b16d48cb50e38782438a882c63d2209076e1eb81daa1c306ec92d50c587e64cd26e4c3e11b9142e61f9912ca16317a4986507f831e41fa457c8af27350dbe1c7836e834b0fb40d2424b87b2092a109d45d0425021e6e68086863b0f1c18e50a78532520a171c2f505c504be1e7812e9eef0ff48c542b78b660ada76ac3df274d0ae61f982b89d970ff489b48298b3220a274dc4270142124a73ecce1095606440c7844f019600ac21a915c9cbb3a4413793969cb74e5c3a84e55912e19ec13790da89e313242784e49a17215ba723c759267538e606890e094df0e3c1878e7c93af07140e089d694bb0f4c1f88565240e102c08190a6938f0f4c0a08e9c92bb005c01280d505fa54920d4c1a907ce238471c4739920a10320d4c0ff002e009406a8561093e009c7238ea1009238e407f930f0ac2128c0d4873f14ba0f944e3895d0972030c72e41a98ac2151c2c48017038a00a42cc81c70e7213a41e584d1087206a4a104a5d804e391c7508a6f01fe4c3c2c48017073a3924670843928322974a104e498ac203fc013930f0a8e3a847238591003e00a42cc84d12296114425584a914bb4e5452e4a6f9c8e29bc0138a050ac2397425c84a30c8a2832723ce3911c21cdc9e94e39804e44526f6c54f213d268e262834687230e444d483951345368e0e181c11c72391c1118e488f5f071c0e087ae9a9b50a47404a6f81864e6c4b14a5d8212396ca7b9180949f460472a4a47872e24f251dc5f31fa528ce06b90b493af194415849c9a6ba03647bb49c18e9226ee08c84ae936706c453440a3814626a24bfc56307c215342058e9d268a450ca7d81370d7e14944a384f5084e251248ec1c703820f8c1a848cb872a10220bfc5251a91028e0d889c10a9e1bac1e980a313460fb4828881510363a748558811026e534c52784c50b121664a5b40a393ca1bac26981b1138227240bf854f2a6e0fc44658711014637b2465c1b113821bac26989c902fe54dc2b283f10a9e232c1e981b72a7e530c74e8e4f26520494485c05f218905fe2a788cb07a606dc6a694871172230c46290a310222074a69934b1376268c0bf890b07e215940d1857500be049496646eb83620f4ca9886eb138227244d9854f290e230c4628811103a534c96e934b137615944d1817f12151bae014801702a606c4375897f14d11baea9885890b321bac51d839d0a9e0f4c52390e514964f3c461891d07da20444eb94d302fe28ca51dc1410a5a3b2a515cec323bd27960e181c71a5d25fe9f08a3a92d70f4c1f69467267e4f3a487c0bb223523ee35f8e9a836306c42c485992a861b94a9e859103860704487860d12fe0e8411981af081a061c0c4881513ca42c43d988fb148e49a44e4490faa8654f40d8858912d61644515860b049e071c0d78a5d11f6368c4874a5d87a62724498839d25ce20543d99269148e109c2e34a2b8b12166437281c30382095c0d781870312029485889e511f629bc4e48a2b148e0e74a4f49e58386071c1f58383121d25fe4aa88fb035e0fc4481496b8b12166437285910386070419b860d174a538c49d839d1fa125660d988d0920b0e741cb89a291f715542c485990dca0f4c2059345102a54c43d98ed4919b07042aa83d308164cfc9a241b194ba06c43ad85910b3246a495287cc836306c41e988cd036215541e983f1081a205485591f12a8a1caa466d517081106c62aa839707420e740d888cd04ea23ec49c895307de48f247dc5910b12070c0e0833703660c1a466c1b10b2216240e181c1119a0cdc47d895912d625744af83ef1d2e3c8c0d7881302aa241485190c291f70f4c17d892d137623540d7897f0e66242a466c93b125a24da0d8c1b1119a23ec49d892d87c654d247dc5910b12070c0e082ef066d23360e1896b12ba257c49b8f23259e055448283f10ace22148e841b18aaa06c4aa388cd138e279447d92cf213a0fc449648cd8aaa48f475183f11199551e4a98ea311a106c60d895471206254c1f8923caa8f16442c481c303820bd419b5479a8f221723c5c1c703821e2a52ec3d32a8627241ce8a5d035e24c41f88a2f0ace222c4f481551bd9550eaa1942787c6509aaa1c5950b1235143ad8653002e00940d99542a67f1afc40a933f06ad551635f81c1035e24749bc9536aa8703546c351b587aa46d43955541902a4d2aa9fc5651115292e2a683d5073a292c42d553d8eb63512a99d10929a54dee9bd81a09edb34bc46b48e1831a2382300c15d0c01277e1e98f6c82ff0fec0e181c702fe277a97ec56129bd4b7629692dc9edb15942a784092986204c05d90a30346035c090490f87e20fb44874f118a9a15ba527ca4f137629742a686cb27c53b566a18e9b826e42c2729ce9b1e220cec76a4e4da8421342459c719116610324b2c54d2689238620190ea8213) (q (ReplayFast.packedGroup 6 0x7142cc83b7077a09541f183e50faa184405094a90732273c8c38ea505a254ba12ac9a9021200a40e1806f03822e9411085910b121844050839f2951042646d858f0352284c49681a9142600a40e1806f03822e942cc89a9100209541cf81091e95163e0378029002e00944b180d511b6030c6d142d192ba284a15dc02907de0fc473188e1120d0a6e2b092d084a701bc01494f6836f01bc01481c303823cac7c382231f890426037802903863e3c1118fd08147136c01d87d280df01bc01481b70212070c0e082512a46062448e80a303520aec46a40a3805206dc08481c3038209440c4891d014a01bc14d85890b321b9480a90072a4e14c44d7406f85a20a6c01481b7021216442c481c30b32071c0e08253076e0f8c1f380a30dca1d7c34b82512a463d4c0c38189036a4ec48ef86ff00de13eca988edd1fa10b460db8029270d094e01481b7021250b40db80290b2216240e181c104a61a7419b42bb805207047ea91031d750a6e01481b70212549401481b70212509c0d88a13036e00a42c481c30b32070437280a304aa3cdc1288fd103120cd212ac6cb135106de12a81ad036d0a5604e8d2c836f250414a825512aa070c0e3829b036e0fb4697893c8537234412a88e112820a540d8894d12aa00a400b8025126e03541f49547013a293a14ac255035206b446842559282240c1f8825507a6102c40d88111026428c14a8759129a15942a78e4f0346534c29880d7129250844a2429592060a544a6854f04aa06a446883d307e200a472785270a6225244a2910f0142291c4ef429584aa06a44ac4255920625041f88955036225342b2855507aa4d14205897f1d3a1afca7d8949026e4fa44a341b787aa00a40e0840b1cea2052044c6a31b69018e1e187528053018c2ca85890536047401482fb0b1e018c12a802985a20a6c4a980630232047408f82bb0b2216240e181c1052a000c7928de51cf6391402d802912aa022422984790c1e3dfa044c0ab005e232403180ff036e2514044914b0f061e044a3878f0eca1e4c063813b1b920382014c1c1000635444a980290b321584251849f0366253425989452842452c2688374852b0b44375893905760a6c3c5829512aa3a5c4a0478b92a620543c5895527360c123c5d0ab0f6621746a1824b217a24dc09b893b0d7e1e2a375d11f0577018c08e806310fe1bac2b0849f04ab0aec14d81190956224c12a487f8dd60a56031887f05360a54182487f81a2275a375c2d100c621fc17882fb128224e41f786eb0c4a25544a088ed8aaa4d1a375c0d1038a07048fa82b107c61baa14ac0ed052921fe03185890b2a0a6c329811d1b0e1d7a34cc1371d390b46031811f00c60464110829b05a20a5418242d183860704119829b0442018c34c89c110fe43ac14e82d090ff070c0e08cfa8d3307040e182bb070b41a47d38f4f044a3822168c11929d6360425542bb823e018a14dd28f0232018e031829b255e0aea031c29b00c615a415dc1b501f60a560e181c508024cb2031c29b00c616442c48599038e0aec98788f3005a100414a887e85770a6c03185910b12100415d82ef0c1a06c45068a13125a018c0d88a1311b60a6c17789410bea16240e18599038e070437280a327c21b2c4fc8dcb1f6a0a2c25b914b13e10aee03181b112c6283446d8ea314250a6e14d80630362261c14d81af00c61a6415d829b0362236c50689b30b2a16442c4859905a2244c06c84af2596428c8fe94211a8a27c471f85f3096e3a5214dc8ed036a238403183e305360a7434c82bb0ebe453469880a308060e143758905226605c42539218920b16442cc86fe870b284c9f0908113f10aee15d81c3038e4efa15dc1af11da018c0e181c707fa0e0c1c281b10dfa060c46d8a13130e244c4ff891d0bfa0aec4d4469991da0bf403185910b1216640e38905130e250434c818d0806381c4b889cf03f24c344d48a130b12070c2cc86e50d963e8a4b8c9e50d3323b417e89051282261c46d85950b2216242cc81c105a2244c06c897103f2273c1fe81b50eb61d4c73d86991d3125c60e18e7f0eb606d2498c5990b1216542c882d1038623fc4cf8955126227a406c839503f24ca473f85650eb629a2482c8ed00c606c40da88e107c60a7414d90810dd523b6476890512e226ce0318a1292e3241446d8017004a03544b18f791a221894840895d8d9227e2482c95d120a34b4183495d80c606c44d988f3132e4e344b84905860e018c04e88ed07d22382476c5990b1216542c882d1251e0c1a46bc56527fd1f3e36593448f5f12e4a7f47398a9a02744828739102a42aca4392f329c9156e2a6934680c7018c20180270369018e2ad81a900c61ebc1f388db060e103440d8811004e23cc0da854f29a64eac47647af8ab643ac0c68d930eb206d22adc1a911b606a40e181c70ab61ebc0c18383072e235a031c06312ba3a822adc8db073a2352031c1a90b2216240e181c111a2349446d94b70ab60e84a6b90eb19f61f3c0318d8b23de1d02a6bcd25296e535c3ae85a8a9af100418454b79a4a23840da4d25802e00941f3830306160354692947d036952b61ff8618a953070c0e0952a91c707742d2406f99c2238c254404380de010c2e18f1aa9430df41bb83caa93f049402f8760843b017c055821c9e3b01f478e548399c222daa2ec483116a) (ReplayFast.packedGroup 6 0x27c62f9898323a212dc40c879d0ef21a3c34686250caa361c51984ae9307258c0d98027120126064c18995256a26024f4c6df2199203667088af01d2289a3e3c5590c8a1d747508cb70e7611fe02590ba82030f5438f8411082e104c20a83f10ace1f1c406880b0fc620f43d887bf08fe346c08081a293cb1d6c33591a9095e12a42f392b293af240c8dc49d58b821cea4e7ca4311b229c24e0c1af0366233a4c3d07720be224c8294103930e040c0d78027126526ce0d78932912b127c44a849c933f1b3c4cd49879342261c4cf8103035e26be48f8d1f27c22314486881d20a24ad4488499f930e040c0d789231342267a4d4d517081926868c386252a32452a4cfc91f0a4623624cbc397282110c62238517095212ac26584cd0d2e3e842c484310575225639887370ca213d44188894930f040c4bfc1af1229040e013810292f7109c8c3806f0c9647542074953836623724a2c3d525cd040e08189531289257606b942092a7258c4a949558d924d124a9c9551a8a15dc29191f11402230c84c8d1b0176355c4a98949283125564fd925b12ba159c4aa495392a628024b8c3d50e3e105c20a880b102622e4973871127c5251608181b3120228541e98d4512e214d44a2497982aa0d1a4b8c3f10aee474484e881512f61ecca5880bb1b0e355c8a5863d1492148c52f8447283221c428a8949899621da427c6fd0a35040e427894914be040c2ab84c50826111c6d285468207252450a8949109e297c52483f10aa606cc48083d323a2204c40a90a30f66065c209844720be369405d8103033a15646ab84a91b0e055400f8daa8f8f105c20a853f0f8e1eec0d18103032d25ae06b90a89293213c4a48963aa2e47424afc13712b302840c5494992b225224aec71f082e10542aa880b2595256692d8955940213144a9c447235625363a284a8929327ec20884170d92154426e8849117e42f24a3c44720dd236620884170d9215448b78d1e90af105c209815d0a0e215c3e38d02909f105c42783498de60fd40ae8348909f213c2b38417082610544f5871f036623644e8855512921f8c3fa8505102a230c49e484f8ace105c2098415128e253438f87e30fea205442788c30a0e14140aa86ef10b624f44d583fd1ef525362b3894707fa159c20b84130366240450a83d312921414377875527fe19ec4d0494987e21044209884f10ae1ecc48187c72962369c6ce81a3020604042428e1c928f155450a83d3036624044a2d3ff215226844a0c0d728d124f61ea83f129cd24ee2f38920927310041dc83bb071a24de3a282ec926b1b64015493184aa06aa496c02d15a924760168af4895b17742564913a08238b41148fc0920f0c6c51f490587e649e2481c415082e1f8a47fc3f91fed20b61f0882c91e701dc45a403f808a12242db8ce10871009601f802484f70ebc13d909a91c350c463048db8636432a112c8db1c0a08947a148db844608a46f048d59e3e08bc7cd48d381e60bb2468c5410945005e00b8e5a919b005c72e48c9802e3952457c0171cf9006600b8018912b005c7b047a9802e1ea2447c0171bbd21fe00b925c881f005c2074877802e4bda438c017272d208600b942e9003005c49a47f3802e391a20cc0170831032e00b80ca8043005c01047d5802e54323e9c0171a7d1e4e00b9258810f005c043478f802e3dba366c0170d9917c600b85f08f17005c7db4707802e1c1a39cc0171f011bc600b88ae82f3005c0bc46eb802e483a307c0171eed166e00b86f08b33005c8584595802e41122c8c0172305163e00b88768b13005c6e64421802e451a1c8c0171d9503ce00b80f28577005c8934255802e223a129c01721b5071e00b9004838b005c79e41c3802e4bfa0e0c0171e1106de00b8d208363005c67341a9802e2e220c2c0171489042600b887080df005c4ea402b802e166a014c0170055009667285af1e8d007e00b861d29c1005e03781090742005c01481c300de07045d282210b221624a5480a10c21005e01481c300de07045d28221002e007c2cc81c50352009440081b129523c9c7c18fd11da239e405381b71f86114c7e485d709ae3394410915f08423b9c0c284f52a6106c608483a100dd00960e281a90362042403780290386005c0e381c1004a0f8caa180d51b4606d40618d2f12f2257c1ca896a838b04240e181c7038a23fc1299543119a06d41f68f6c84a7071447f81090052070c03781c1174a166446a88010736528a0e2c1b104a604240378029002e0704012873707ca0f9c46a80d511a60e6ca2d41b18212163c0d481b10b1e00a412a81c1038a070c0378ba504a6164411085890c1a1a7415595290d2e0aec8758e6307fa23841c88595132e22546a6459587fa00a42c881c300de07045d282210b12183473181a904a6042439c89308b1f07040e28029038601bc5d282530b2208842c4860d0d3a0aac15d82550212235446982d187421fca15dc25504a6042401481c300de07045d282210b2216242cc81c706a20d4c09b814f0dc618341e981a90eba0aec74e88f284ab042401481c300de07045d282210b22162430880a1074252a2084c25505a2042401481c300de07045d28253044216442c48599038e0d441a9814f0dc61834308875d014227e4502852d28350b460848029038601bc0e08ba504a608842ca85910b12))) (q (ReplayFast.packedGroup 6 0xe74208843320491af60808a07073a138c528869f13c21bcc187880312520634a14469f87fa1bdc3aa467f820224f4535867f0c1e18e4a6387428cff0404503839d09c6294420989e10de60c3c401892923be1bfc2f385db20ea41c43419064891f040449e8a6b140e1b6c36f89c30daa21dc33f8a65073a138c528848f1332225c95086ef0e6219d430789e1061e200ca3589288cff04042718a51127a29ac3ab832b0e9a0e4449486ef1bbd123e080893d14d6281c36f89c3073a1b6c36a887707a6157c2718a51082222ec40988170ffa1ddc34f87550dde1c6438b85290bda17d4512894f014a123c4f082530cfe1cc43a9467fa1221394811867f2041123e080893d14d61b6c36a88770dbe270c34f875509c629441ae90bf0dfe24a42f3818d09d2123a34fc10109c6294420183fd125242fc4f044e3820224f453584e3140e34fc34f8e910eaa0c5c4cc83bf076e0f0c4f086bd288628f235ec3d31176205442387b30202104420b85530efa06544e181370d7a485426e46bd820214bca0c8a248d3f040449e8a6b0d3e1afc52386db0dba1af2523c69f10ee1afc080893d14d61b5436b86bd947a270c2a98e0710961eec934469f8caa040450383d31a7e138c34f8d4d10ee132c69086bd13860c8c4f0877d147a291ca334d4d82021a7c49e8a6b0c96511a690c4cb269d291e40c8779020224f45358e5b0eae2994271855f0e86189426281011a9a1a2234fc101127a29ac50383bd07ca0f9c4e189730d3e24a4a5e88150f6649a4523469f8202138c34f8a3d02e2348234fc101127a29ac1f289c307721df434f89e09cbb06b447a4e5b89c61d441db8e5b020224f48b88a6a9cb7040472d8a3d09c6281c88789e10e9a24f453586bf211a16444e14e5b8202138c3a883c3127a510c5354e5580c6151a271c1010dfa278437784e302aa39544e1812f140d395672a810107a6281a72ac101127a29ac1f284e30a261be472d887103523954a234e5b89c6144c0aa81010dfa27843388a071a7e396c0b889289cb70fb4a33881321464f242584e558822104c2de85b3209e412c386904c89c7040437e89e1127a29ac5028a3d09c61df44e183e50ac237223bec55307b20c3c367839302821df47034e47861e0e4c51c44e3820224f45358561020224f45358a071a7e281451e86fd13c21be437784e310e2040482888150f6649a44e186338c961e3a271c101127a29ac3198a6520a220543d9926913860f9427186bf0c721d0a271c5530202104420b8815102e211c3bb84e309ba1c5c09b852f0bea289492b894e9c8b19843194d21a3be13146908cec92e31bf48c5493d820225c447a802d138624f4a358999140e0fbc0c685551d2e4d1c9f088150c4a28f43d9855d285252c405d84a5136710cc21a887713e212ba4b8c1ad127b040450383e112520fc449e856714a234fca0893cf147a1b2c4e1802d101a23d249ec555082a105c38f880b1172204c0808a0707c225c4973893d1a7e26cc5284e078822105c0a084e2940b15745024e058ebe01226f2c95d2651378604c90f7012600a26efcfab13c1373686e8a6e945728ac6764019898a5084a3080192295372e266816b0a2d37263a288009b6b14b448f4da58a5a27ea6d1c44f0a2d364e2938a5e9b1705544d14d518a4e14b451a4d4d8be646ac5124d3f82020e5c1ce89e1256a270a692c66529893486253851c99f70e5c1ce89eb256a272a527c417082a15945278e3a99cf0e5c1ce89dd230226f25c4c4030dfa4f124f3c8d90a9a1c9498189e7102a205c855877712ea18946728b8919c2273a5c4cb890cd6027437786a50bda1c6a672cce113692e2633591a923be027448649e787aa1c949a5840907d62e2437e89e7214a26925c4c10114e31d443aa866b0ebd29a68c5875e949f0eac7274a339466248c975886910e642ac40e95111d2e25b49a18994948f338451e4a45882e10542b28e3a907715cc41d886a946715945194a3f880644ca519c415082e1c7c2a687e310d23c4250dd435125d0dce2b18411082e152c96e837313f221a43828a1a93f3105c20a856f13f2219c1d5880a94271534a99885a93e327c489e4a0d8d7e43324fcc417082a39241d88e3a93e3132415d49e582aa10824ebd20d0575261e336949692ff12248354853808a491241cc071297645aa1b9c4170826492c88693ae820707e41b94101820225fc08088391402040c4f98529020206cc46e88391402159c08189f3082e104c4f28a0f096e214c28285070dde057444b89d113120ff406c87551d26129c82f48538202040c4f9883913ca283c25b8853107a261a4e0c759223d26ce20b841313ad261e208841312a717cc23e4839820254f4507855912a6040c4f98411082628144fd8027142a54042f9852f107211f24a9c101020627cca9e8a0f096e254a484cd430aaa399a47dc6370c1504060818101035e24648e888152a02009c51647c7a1561ecc6a188fb217904066a281011382040448481af02061044209891f0a5e236449987c7125e17cc25b898692131d642bb8103140a04044d99501102a3a5c82881af1222242433d8897130712bc25486fb25650406a9e8d45130615644f889f9140a295c294875914e215540804a05a27e13140c8818f13fe05d4227921893ff07048c9802893f3290c2978027139d) (q (ReplayFast.packedGroup 6 0x1afc85e84f30d3313ec6c944f38412105420b82370a9e15943fa88c3085a120435f90bd14be13142989461145910b611b85650a9e105420b853f0f76082409b842d2932053c4e54481841212041e983e11429120627a8415082e08dc2a785650fea230c10484810c4a4c4c21384f9145a13142928a5e890308dc2a78565082a105c29f87bb0ed6065a1b9c415082e08dc2a785650a7e2074897420989020dcc11b854f041229141d585650ade21a43d98195026e0ec41438155098a157c20884131b4e337c6ce84f323961b6c49d818a84130dcc24084c50abe082428992d922f61cfc36a8e551002103c28a4513898a157c6bb42098d320fc41b984810a2608248518813266e4d2c9668708841308dc2b2837307e212042ba81a302aa035c10491ca8e13157c7aa89a48d330dcc24082370a621d5c4f98a0f0d3212e440688dc8d330dcc24092cd13a208dc2a78d8b1bb9144e1e983d90abe3d544d54481846e153c34c848107560f4c2894699846e153c1d883f10a27211452244818e120dcc34c84810a262532240c2370a9e04040cd848110ae06d405088f52812065247ac2370aca0dcc24088570f62202e851895d03451a660cd8101090221140da82370aca153c20b841511ea1ec43d990a3101620540d0840902aa1c2c34c48f5846e153c0ca81370202066c24081b510ae028473788f490af215c11b852d14391a664228699023e35ea34cc2370d32062a47ac481108a08dc2ba90a3102644ba42bc531046d120611b854f0aca15bc439881d050e05541b9848113f64d2c99b89d9136a0ff49a04481846e153c5228d89046e15942a7856f10d2211c20b841109ba1afc24787b3032a04dc24083a1073226ac48389d0890308dc2b2854f0ade21a40cd8101036a03fc3d98195026e055424088f51285120611b85650a9e15bc4348847082e104426e870f0d7e123c3d98195026e21cc40e886d107a0dcc27d800d0016001c209934b02ca46b43c392f10902215c4e989071361215e43487b310ce428c42b48f5813e062a384c2370a9e1c246e38a4490af066c11b81010aea424c0da815512bd1c2611b85650a9e1c2420a84170a7e20748e888459b4a08da384c373082636b411b85310a5a111c50e4373846e15942a78411082e1c246a88a450ade0eac43488730f66211c40e8195026e0dcc4228a01146a4d2c26e88f513b90dce11b854f148a0eac2b2856f10d21ecc0ca813707620a1c0aa8873103a211c433884d082e104c42b924b0dde0dcc4fd89d9266e0ff47bd89b486e708dc2a78411082e0dcc24784dd13a226ac47ac6bf120d1c2611b85650a9e1c2450083f119ce530c4fc80bb0a62452c5104709846e15942a7852710ae29141d883ab0e12450c4e84709846e1594293854f148a0ec41d594d310e6207443487b3032a04dc209841710ce213492586ef050e0554436883d2146460447a93370e1223742fe889713111c26377823708260e244ac89f3116e1c242598dad0eae283a384c411082627cc45b847d0e12360a47ac3ab076208dc2a79143135523269258a5e90bf157c037873a908b28d424789bc8efb02ec35ec6250945138e05d8ea0885b105c20a8908846f04045038101046e28f42a984e314a224f45358411082e0f4c216892907e2148c30089e107fa123c4e183e506361af43d88845032a137409b86bf248d1af62b384170826428c42681a123c21412247c417133d10b60808237147a138c52884170a4606b447a802d133e270a11bc101127a29ac21686bf140e123c1e9823712521af44f0816f035a33b447a80d726fe26641f784091026206497e90cd0fda1e74532897304be030c6e846bd8202138c52886bd0a52289449e8a6b085a1afc50383ed091e0f4c11b89290812204c3fe86f308064f4476b89c3029a051c4f2885e8d7b04042718a51127a29ac2af842d0d7e281c1f6848f07a61024409884d102a1ecc379841708263f4c282853529be065453281370be63b5c5124237820224f45358a07091e138c52883f1046e19fc4f04237820224f453582372302270a11bc42d0d7e04043be893d14d6157c50383f109c629442b3848f07b2537c53284091026428c0d180d710321f743f686bd02aa43344b9894f1332232411b8939226d253e08084e314a2159c0d180d707fa24f4535825f095e42cc32a8745058607dc1c683b9064644dc307477d820224f4535878b0c960e4211bc10103ee082c4a785f5039608da35ec10109c629441f88d5a891f04041ce83970efa270a216c101127a29ac2af8a07091e537c532842d1386275c35e83970ef9275e080893d14d60f941f883ef07da24a44cc89e121aa3574136831b28e205e235ec101127a29ac2af848f29be299421689c3140e1af43bed18113c11af608084e314a219fc4948101005a397233fc3d3212d10b6080893d14d6281c1ce848f07a6157c2718a510cfe19ec4cc88bb1026205440b87fd0fee1ddc21689e10de642fc42f8a6f0e3224a40aa81370a52063467684f5144a10bc4eb442d820224f45358a070cf62664338848f0abe138c5288411082610b4494818d0d86129c4eb8435209d10b61e988bb102e1ddc1f78567111610b42809038885b040438c87170a5217b42fa8a25129e029424984911afe364421687068cff040449e8a6b091e1af42af867f140e) (ReplayFast.packedGroup 6 0x218c55d41018a7e04049cd8af08203104c569873b07c2123c5778e97096653ec080473b87de0f842a791448a7f04a453f8d31229a2b4c54d853f15e2158412683b90e762bbc3b583ef07da2aac564867304a64ee49fa8a8f06164a1a3b5cad3153604a453f853f15e209341f28abb0ac252940a0879315c91cee12683e51576453469885e128fa19143308aab10be0fbc4e38ae48a7f04a453f848f15de5444462881d28d62aac74b8ad2891f04a46968a7e825304a4247853f0aca2bb434cc759273514fe2478ad30a7e1d643ab8aed15de153c1e983f1091e04a49038237a28612cc296823715b914fe094939b091f123c2b28aed15e2258c56944f3902a4b8a247caf1082a2bb456983f1085a2aac9b98941034510b6a8b8e96882f017c06d83658f660d9220ac5691e81104e88f8aaa86b3204c43388b9081209ee7888711290d04a6094827b0aca104a13dcad3153609ec577812906b2104e0138aec86b30fc4a26881b102220543d9854f240e4b74a6584b306b22b9213dc1290eae2714a1a812995362bc42aa8ad307e248f457781290aca2bb4957950127ca2aaa094c0050aaa0fc491e8aef0e3e0f74475841315564abc576944d268a4d1c8a194a51026205413d90a30f661f840d181a11a3604a4199890a88270fc474b84119026428c1d8cd3d251d0eae2968ae486b302ec1ac4365800a0f842aa8d43032e049401b8f7486b3452c56e42378ca2461c572420986b20724a3d410195ba2684572400d84ce4fca005c75713c5001600282370a62149c0058a21140235441b2854f001a1b0c4ee839707da4c74a61400d801608dc00285270a6228845008d5106ca063407d800d13e2034c8a5400b86ca06346708237000a14b41b28403226605c42988a1d088e03c46e58421111e10ac2e34007831a3382002c365080608dc080800514e21bbc00385630016285450086fd13a2082485289ab072622aa104c237000e158c0058a01000a04043af8a0f0a7e13cc4f9400b846e001c2b18101000a0d942018a710dde153c0059333041226f48528a5714661fd2104c237020200141b2840314e2002c46c86fd041215cc439881d20a21042104c101000a0d942018a710dfa08dc2a786ef00164ccc46c83d3031a08242088ce5072e0fb48528d3713ce3f4c34288fd101a273a005c3d3046e001c2b18101000a0d942018a71031a297c37e89eb2696206c4088ce114921a6424792eb139642944e74007820200141b2840314e21bbc11b854f082e104c20a8e3b0ade1c7c1d883ab10ce2854724884d19f62322002c007001600141b2823728d6433421685630019141e05d94c288230d940c68ce113b1002e27d8007000a0d940c6856128d643342a3800d001647a428781618ed6477a005c00b095100361b282370a9e26544b681ad213e23ba005c56106ca06342a384cb10ee192c39d874502e2146a003c00506ca063411b80070ac628041958a0f0a7e27cc422844713f6123c4d583e50ac25064a23854729ba19c432584cb0055001e1b282370a9e105c20a8e3b000e002c1958a0e801708dc2a78417082a38ec6e384131b4e19f42088d9d112636c46dd86830e0236fc3a28dc2800f3704002c6bf046e153c20b8411100215bc434884709ba105471d83ab0f660654439881d10ce21341d88209001a002c00384131096414499b81430f4600140b085071075212e1b286bf046e153c20b8411100215bc434884709ba219c426841313f61b6c36a887723be2114377924b140120061b282370ac62004500832b141e14fc4f9884513f6123c4d5859128312116a258364900308dc2b1880110770f4c1b28237065606b441d8a35148623a49d592eb132221cc1f7916090771afc1b2818d0db61b5443b91df0dde510c67388b2900308dc35f854f0822105c24784dd1096211c40e886920a208dc2b1836510020cac0d68a5725d623ba400c2370ac60d940b8948107de35744c0442d87a608dc2a78417082a10b471d46998d320d923fac365035a23ba3b5c4a719d91a660d6890086cb082411b83650d32149c4914699841208dc1b28a051b690d96104891507a608dc2a7836512461a64499876b102a1ecc85594b10e5a02ec3129081135d1dae104836512461a6448a810120a22444384c3fd0dfa29c21b2c209122a0f4c11b854f082e104c20a85631a9238ec4fc886710e60ec4426881d0a0e492c0aa86ef06ca24441fe8f7b266e243234cca050412245411b854f0822105c48f848f121a0f9434c857310d221cc3d98847103a424c26e9051026e1afc92389108d33082434c8757125e14fc48c891f091e24341f282370972233c223941928421584a6e8dc90ce216440888d571a4200aa34cc209123e123c48683e5046e1a642b984f3123212cc50d469984122454887891110e62074828453f846e104420985f3096620ec23e44f38826251a1b9c7452831082610482370a9e0dcc522871f142a08dc2a78373149d10b61d8914286e708dc2b2854f082e105421684f30e3e0f8429f87f512061eec4618869217a22b41b989fa89e710b410482370a5a2922240c5b710ed10b610482370aca10b438f83b10756120452f84c50a6228b42798979034113ce11b854f0f7e1ecc98e8196890310b438f82090d3208da216c209046e15942a78417082a1fd4461842d0902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206485187b30f3a1f743bc8559033a0654a588155026e049405d80bd0182446c6c38d570c4a18f400484b7020e330ca008ccf24d231cc274823919260ff41298f7a847343141cb825d21be2eb42fa8238801304343479225001217cc3b344e987c60a641a88357078e13a418e48d787b2065a459c84b010e33640808caf116644ac20e8b709167021c66c8101195e310c4598b710aca0f4c9ff48b3810e0f4c66c854f1096192462183ef0806102c40a87b3032e02ec84090a5199e49a4639484b810e33640808cdb097232bc425946b1165212e043884b19b122ce9038b709097021c0808caf19b6310c1f784b90a9e0f4c205881510361ecc40881970ae602ec90d852d2296333a393c585229d021e043872702024abc0d788b307aa212ca8f8b6e909706bc4598ea312060f5433d9501102a4744205840d10960e84a4b8b0491674abc6568ea317ba1564200867b112e12a425780770bce11444d08ca323e24f844618c572132481468d80f3123e02ec215915c8e4f021ca9e80870e4e0f540d788eb2a391c9e2aa8cad010e04044598c5727c243943658ca31186268484c8c9b1a3612dc2f980bb25121c9a459c087184a04040d78b5301b20fdc65692cb2a02428c3cd889b033a05544598b9b061217d446b84b71936268465191f11186426468d80bb020e361c88d86250d1219542548893090a37ea46bd5011136237494e9224916722cc03f80a5021a12dc64d48b3a5be062c6c78ca2810f021c0da47af8c0a0bdc6f092e0810f51ac0da80870aaa04040168c6f261e1ebc61f83ef1d2e4d149f088150d7e332c3d98d43026e24ca247c3ef1165021e3d7848f036a040404388d707aa156c2058625102a42ac3d9854d213a346c05d90811a3e2fba043c08711af0fac1f790a51285021e1ea855b0816189440a87b31d3a346c09b80bb080619ac94784a327be12a40d380f70a8212842f38451085610a42c79135010d123e98787af02020f5449c893b11d6102c40a90ab091e310446b8b6e891f54442478b18927724ec1f78c411d462ef249dc54d07aa259420586bf1036204484e8e9d17f204dc97584db12662fba49cc1b5261e1ebc080875f127224ec4a183ef127a45324a1c863181524f61ea84b90caa2594205881910361de4408868d0e1a4baa49dc86318e124e61f184031a6245342f08857078a24e41f783ed18320e4436185f124d924e61f183d512ca49fc74e493389ea24bea1489b29253060c210487990ba467c43c49238c9e1b8a48fc897123349f42a3483f8eda20fa48ac56528d62d4a3d7d3230f5d242e8bb9080915b1ecc9b347af82023094655890b16a64d743df87b30f5e4b0c5ee47af82023094655890b16a64d7485188670f7e42ac3d985650f5e19241f08d1b217a22b405d90811945242e3d78101122a2f74688862512152456324890b9956100c947866b214a29c407b84a918ae179c22893e1230e328a11ac2351bdd1ebe0808cab195a15343d784b916a60f843af8d31229a19543458625121624462ae85e1031a19c4366890d88661272485cca329662962484c3df07551dfe2b2877f26b9240e1ea951f16312406214849c91fb156498c84a88fa7156433d8d57220a1f4a425c3f110950cbe1978438800b0014a4f421d800a0872463c005118d1d9e0028766850b001414248f5800a4d62477c00521c1003e002800e8ee300143b84761800a1d8241fc005107d15fe002857e90eb001443a476d800a1db23b2c0050ec923ae1f883ef165523a62f9871a8da7361c922911a86631544369833091b3361c46c911a91bb425468d48d99d4e4912467c75b0f99232625784c901e51ae613382f307fe06348c5866d243e0f2c87a86b924061bfa459c3ed183122ae187921290af4944694484b87da2d1a208c3f10aca1044a26484581ae4a3a3d7cc2511ca32b220eca5d0839123e2b288e50f5e2ef211bc85d218e3592094c3e70fe504060948a7f035e04a453f8ad3020214d41e9848f046e2a6c9a18aab07de102c41dc81510031ecca5880bb1a751fd629e85ab1a6a0cfa197c01509a108de0948a7f15a60404576848f07a6100c29e8535031a1584a358547155608dc1f7825f10262054a5285ab0f661f9c09b830d296202ec3fa8801157649a4197830f15ca0a0456484c90c4a05bc9e08435084120062b084a304130f94312873104111fd62b0824d0f260f9457281411575123e578812914fe2b4ca358aab1d2e123c40a476b87c6076418d91c4820304045768129035e29fa11bc3d1269608dc56443aba3e6442496e4237825229fca26840d07de0e841ce8aab151e4b3c55d41018756040456983d30eae2bbc2a7812914fe1dac54d934315560fbc11b91448ed70eac0808ad307a61d5c577854f025229fca358aab07de51348a29143102a12cc29687b315ba2b9498e94b08e77191c0c690cd0ac23a8465b91570b8213a40698589010e10e429fc4490951104e8eb94ca87572bc41f0841315de0eac54d854f025229fc9a18aab15a63a5c1f7873b29f64d14a5284b315ca1afc09b8ed715b9123e3d990ab1a364c4c8f880bb0c4a4204572441387562a6c5788ad3025229fc20183e1225642945558abb07de45921d5caf10a9e104c577862d2a2253fc2598d1311862b7405d881122960eac2b74413825229fc2018ad3214a) (q (ReplayFast.packedGroup 6 0x3b0a036c06d00e24862500c18b1b4607022c1d0e70b05244e2c691308b07160c2ee82588b0709642c1825089af3e144f984d709b2244c8dd94f31bfe08a47c749f39bf23f241148f8a9227374c75982291d5523567e48fff04563e2a112c9f3044a235211ac96b230d08b648982351c1208b47d349d792d6275a3dec7bd2625279e2a289e693f71efc85187b32156219ca7a41539cc2054a4fcd0e7231a146a4f9c2251bd527ae8c78073089e146a4f3d49d079527967228871005619943a649e388f611bc70649e18cee53124eec171126127662af8f5493af0f8c86949d3937a03ca4e8c5410939272e2c4844d095127260a7946293670fb41f78aa2935f09ac695499b87c644824b9c5e70bb61242003c5691392001a42dc74510b501ee262851500f6472a003c569000e06d24a5c53b25b9248e37789a4800f001c51f80f101ee0f8c7a885f100520794069888706a239c418f86511245250e2b0878e90b7441443847d58b2a23323dac0a510f51cee8f8852d1295198e21a80d30941163e64c926918a5160e2dc860a826b099ca5640078ad206d40038eb50b0619240c68135088e5064331866702e2522428d854112021b3209ac5830e76153c09a897328a62054434856f0a764fbc3ea858f1302266c55a458f93661eec46289af20a22b3209ac5830e761b9c696866b27de18c451f93f10952477c2a0844d0dde1bd421b858f026a26049a489cb096a41e209ac54f128604d43da87b30f761ddc40a88c510b6347c90b89d0826b19241e981349287153c4a187b30f762054462852d10b5250e2a7864912860f3c09ac135032d250e32489431a3604d684980bb026e128409a91b107720f149c749d1a0a2314242dc85b20a2323242dc85b27c5273e55a8ad127c22b624e5cc9918a64f8465045838b0615a44e4c007036925ce3d990ab12e626bc5759269158126c655c89b114f927169348ab4936749a48288ab28fab2b448288ac68b0715a40da89b30b06145c2a28541147e257c4d985830a2e132c28d86f90fa9160e2b481b50b0628fc4e1c4a722991f562a0896b01a6128a359c2bb017110de4b580d3094e128488284370055160e2b489b30ebe194486685610b0626f43ea86b30a361d1c21081b48fab111c3ea90bb093926f60c7944e8fab034c25287d502c206d2359d0cd0b064b1c32880d3220210dc08486e90d6614524dac4a91aae21da4d9c569270102e605c80cd005126c61f894d4935f45e49f14481888e50642e38481092126ae1cb91b4934b477c34d8d309333159467e49958a5a308a4c8cb291a3e2cc24c4c1d905fa428242dc85b07aa1b249a58c4a92db390c4b64981a33a31743648c548d271a4c8ef4979879e393a4b9cad115b2361455a496d86360e324b5c64f0c7a00aa05cc0b900510aa613382ef055108d611a891289cf127c27384a28f431e842b944e18d9213824afd44f057524c61ff89308173285c05c494f872e4c0a49dc1751275251e1908618928731b4295844718c924f62968b50927705ac01449398a5a4bb248ac369243a0d5a481c4270919225622494dc8183002401380c090970074228483f8a5a2fba41dd1050055030606080090f371d5c4e29434891f0c6c99a86c302de0fec9488d2e818303046558101005a31bc004848f17ee030c1ce840d102a4bcc29c83cf0f66064c2839323187d141e3f383cf07de097c69983b4891f32ac66b802d18de0e742068815102e1ecc3bb92691996194486686bf091e30fc33a806f1aea2eac2fa8d60891f00b4637839d081a20543d992691996433436a86bf07ce44dc32887f710260f3c1f78877220a183c647830f04722db49ff85350a0e1fd211cc403031a34ec89e80d3019a13243758420839b07340e7883e818304040608239195a153c247934317f242741f680fb0d863242247c41d16dd08e606081010972123c11c946b10962504a42448f820212e4060823917ba24549604239a5560302085c10b0dd64e72060c0090202030425c848f195903060808009018208e4247cc4107a6153c1f7909f081620ec5fc42398182123c08081b50a9e1e6c5de9485047242723cdc54f07a60fbc84f840b102a206c3d9881129624bac05d85310a5a2f9c8a58bee891f03040808009091e23ac32883d30a9e481c205881510361ecc40894b125d602ec8408fb8891f34ec05d80cd01a61bac67680d702161e6c3d9854f296108e691c848e81830404004823917ba030c96180c10f66063443485610ae652cc3c9892f112908e60808239020200240c68d3b0176033406986eb19da035c4f894b3257d23f60b288dda35a003a459c87719dd212e20e8b188fa71adc09884d08823193431d802a847332b46128b530972153c3bf40c1984a27245a9408781a634ea004c087195e0404043800917f60f740608239188610445b883f109d319ec84e853512d612ba208c1af018108e61ee81af16e2427c29a93fe8183021c66c8caf1096021c0048bfb04724d540604239810e00245fd81011bda310a060c41116e10026004953d116500260438caf0012021c45983d301822dc48e888150f6619ec44b84af0952035c07c85e72152114429a94b101761f4c88d88fd0dfe10ac84440c1835e22ca004c087195e04044598cdb18860f4c0d78b7101b20fbc52d90a923a214d429e8813102a) (ReplayFast.packedGroup 6 0x101440a87b310261fb4851835d02a6035c8b981a3033a293461f853d27ae097c28382c1027a04e405f806511f9054e1f883d3080a20543d988132146054c69281a10a6a159c46b8d890176240425784ab229605cc8bf4d2582a60554480c4ab216624024eac9d5093924061de83b907fa15841c18387116e0e34480870682a70fc41e98405102a1ecc93488150f66204c3f690a3095e42cc0a98c391b12097c2b393dd1a030ff42b0907f1b92054c64683c70646500a0a9c5611b921b6a096c12d07a6054a582d0c91899054e09b83f102a61ffc0a7878f0aa6475c0ca478f991636b46654153826e0fc42b084051026205485187b327ae068c06b84af216619dc0ca81930aa602ec3c784a31aae054c39b83b7077a1b343a8478f829e322c33f8cca82a704dc2b084af1b92064c05d84a3093e355c02788771a4e50a48ab81528f170ff42b0814f028a3a0c7bd85e90dee37241c684d121221e3a3a0c39d1b250e3631c864b04a504b609b83f10ac20f4c3a083bd0a8e04b4a268561077a151c1dc83fd1026205485187b327ae068c0d080d702aa42cc25784ab0f161d441c6873700fa032c251478b8dee1d1412984d10c961e2a3a0c13707e20f4ca268813102a428c3d993d70346068406b81551a011cfe39f87410b760e4236dd1370db62c12680d46913370ff42b084af0956372483f8389070e01f419180cb1aae166a135c25f26e23404a3d4269931207644cd82eb04d237ba130cdbd04d61b5c13042c98fee1f8412e82c893cb06b459e45139c8a1d5c28989e5002e21c436a91288c7f2f3c5fb8d9d17e106de722875710be01bc31f8da7036d29ae3ab8d2514d52976722875723461bec52e462185ea18826e1c0e9005134ce1e98d32843331fc5ce8399196217d461381f91caa160410c8e491f3a48fc30985b71b85395663f8b9d073232c42fa8c2703f2395472493eb136e32ac379903e9c932e741cc8cb10bea3e947ce86f31c92184a72ad29908463e72727c55f0e861b6c48bc26b122d39267168caa9c7743b49544e31812200a26f5cd61171d06666f590ff03310b261f382c89c5b028467e4deb828237aa67ec44719f907ae1fe90351ef607ac3aa4e078bea3d226f7c145029600a20ead0a303a937ae3678a6e8a2713142894dbfa59a4ad45f88dbf179d377e1ce93f69ba7047c0c54dd18aaa48f2507c2fb141d372e338859110ee21c46904a0f83b2283a6ddc3d3183636ec6454dc784d2497a6e1c0a10b8d37065968c39181a36fe1ce92690fbe05226ddd3d524d136d61e986d1071e4eb45b34db196362f5c6d6c3970cfd369e12987d69b4b32c45ce85f5193a184c2948ffe9b3b130c291899e9b270e845c74d8f8e3a140438b4d8b8f4e050a0dfc1bd037e16aa6c4cccb24d231ba6c1c56726f5137e2b392d6854b130c29184df054a1372270c4c309c135ee261924323e535de0f280289ac30e842034d5b8be61a1a6a8c0d723351fce1f287f29a9b23cc2574d3fa3f252fa69ec6c71026232e1f788ca9a6b049c18c876f028524ae2aa909c819f033c1cd87e7125534ce934839b1e59165e1f7838f061e165c45d46618eae1982695c8dd02c5137e29184de9a53094c3aa4cfd943a5062326c3e70c9a16d43a14cfba0aa41dc2388e1e91c70f9c32688e2928f099c1fc894699cf04944634ce58d960e74a4542a987c60aa266fc3ed14c925d62a68974973716045cd4c8d87fa1d54a15838c8db71b5436d860e94bb1bdc12981b714b92e6e33287a8968f0c6c4b683e3168d282613680288cc3453433286611a620bfc3238a091736217c3588c8d0dd1324e0e5937c82f305e44984c9187fa08461f3821085930aac164874284230c6c9cc8210991b16d43564c1987c643525f7c11919d92eae201818d07c634c48a69465247e178401588570d620a249ad4b9b8eae28247228d31229a17840d4421186360ff41084b47a1561ecc718496d83b20f8c86a826907fa0c6c0c6939903ce0794129817923be25b467642119b3606a437d821120691ce61fe90a48c771934398863b0e722c163eb860e95a709b45694af1878a0eec1aa420984be0822154c1d905510b8e13382e28f2b1d943ca4aef896615ca576c54b1c9125c688789710ebd144e2af92d90a252b961e883cf152919a617b866928ad2b76105825695a70fe48c24ac985f203b494641038732040a2f2ccbd24d231920f5c5e527210546370815103d519fe1fa867e8adb158c2b649e58eae27921a2c34b068924be0c6892e92ff0f8c927423f890a25fa021c23f00852aee00380c09073121441c4aab9afa3c7254dc3f928652a3e1e890ce8f730f843dc456d8a9615b2410c61d1041222e1f8888a913f11c444f47938abe1e4a53fc3ef07e22cba535c7571c8a0f9452f81a90a821cf431f81b710e24d3a532c54f07a6392252fc3e503521cfa3d3c7a7001d22b61f188ac94bb0f9436e873c91770f4445d4a5987b2469a52bd493032d29461e18ce0915b42ac45645158bba1452527c3e1075529266bf9082948f3b241158eae915b488c4564a4590e21462521ce85020a37e22bec22b0af905d60ba8da2947b24ec1a34a359bd238b2519c605005528b63678b6a944b34249f5884f82ee213a510cde71a12124250ec491091a286e2db9166942b390c78c4a0f86d2437a503c3170dfa))) (q (ReplayFast.packedGroup 6 0xe6c07182ff234a0be431286950d42190431a87a92502101c40a87e70e9e2ffc6498c468e9f0e6c07182ff234a0be432086a10d2a18d43d49281080e205485592228d4b1b44352472187d20f2a378c6950d42453236dc2330cd64c5a368c6d113c633ea368c46908ea11dc70846cf9c3e3c842318e148d4b533470e436f86de2c6a31fcbff10c62f7a06fc0610f2a037a319c3c11c65098617f86471312027c1308d228a3b24ec28e40e386b6038a2d8c0051ee50f1e37891ca86b7034469d42eba572032a167c3e5059d0ba632287571c8a50d442f83b70cca1d3c2ed86a484ef07d472842198642051c91541f19f264a6480b40e38f36038a0dbc52f1939054e25081090ea104b63ab8e451a6245342f0885e81cf1d5c7228b9b036d038e0968cb1035a04b45ef80e3025a2d52071c2eb03e204b40718b9d02a609dc63f8cab07321bcc3008803274a3292071c12d05ea0f940a9840104ee31fc6558601194a1b7c0a7835b1ad20ba41e283c701c6039c91341f185d604b42d88219025a0f742b083e523020c6c95a8ca528e632ac36e84c30a46165c0f88d791a1516c609683e50b6231fc0278cab0c02329436f835b047a35a407280e9245d16c695a856107ca1cfc2d892470b221cc42578111094516c61f281830f15165e2a9831b111a0d4c09b86bf12a10bae0968b5509be0baa1a1c6cf028249a487f834285d704b462c859705d631fa2cbce47145e32945028caa85d704b461383f718b20ff42cb8ca5259a32ac2d882eb173a18cc31f91871b4918ce2b0913724de509487d42eb87fa158404f8633077a44f426482eb0c7f0e3439b875085d7127425181f505d6032a319c3fd07ee097c2b0823d01ae45cc3e187f123360b0432a81f70eaa09441c681f5093916c696683fd023208f4255811d077224048a5928a8b2f49a46ce87b119561fb418b84f70caa3542283c3991c0d04b626f812d17fa31142838c950b2e097c1f783d1072e22ec40990a303aa340c06b84f719ad141e09685070b2f06b45b94507825a2ff462283ef1ae204b428392b519ae159c18d83e507fa2ff4622825f07de428c2d888048a0f04b45fe8c4518ea0f442b09371102a1ecc19e92690176355c251850719a104b626f81ad025a165c5eb8bbf07a62c6c31985ef179d18ce6d8804f17ed17be1f7838f0da210145fb88150f6649a45028bf08b2f04b45df83ef07a606b458d8dbf17ee165c2b383e50816204c85191730b63068406b81551335165e5e781ad16360f4c5fb85670b2e2fc41ce888b2652055406b89010479165e269863e86df072c58342858a72165a13fd47b0efa09fa0a9c5610636054ca539473071a2a6a0a9c3e508021b740a941cf8a5223a2096c4df039e013c0e781ad0c664a0409683d3167a2d241c78405102a1ecc9348a0516cd073e09683d3039e0a140d692810ac22cb45b68b4926c2097c379934b102a205c3d987e70eee0dbc5af93d116ce154c3db81950d7e04dca538625277651ea1b7c52914750a162b083e507a646040d68b2d16da2d9c12f85530986148c9b888150f661f9c4238195032e04dc05d9247111a1afc0e484dd28f6076e20f8d98839f04b42b083d30c6606b494087ff080a20544938b2d16da2cf45a4833d0de60c3c6da8597017602fc062812f06de076c3908723093e128c8a5815f02b6080447788f5083e18945af8285039e17bc2d84633825a06b459683d326e220543d98561035a2cb459e833d24d202ec5b384a31aae141e31c838d07221cdc36d4341824a04fc10e433d8f66532c0c985390a0d04b626f812c84ef09dc31c864b0faa21c436b8d2084ef1584a53867512861b7433c88cc84df04ec47e412d825a0f4c1378277009f0f942b084f7137a039407480cb0052128c24f8d57009e18e40288dcb10e21d343aa873125a509de3ff8277140a0fc420288132146068c29e819b1b82097c8628dbb189909de06b84f683b71fdc3d9819503260cf41a0853904fa09dc0ed44f78ac212bc25589bd2166113c06584a31aae21dc43884cb1a4e151a137c12d0ac20c5c13786710cee18cc6e5426f87e2513440987ed062e195437e819b259a05dc6e0825f058607dc1c442158f8a466a0a9c6d71a02165481a826f042a06a2096c3d3025a054c48684df0f1d0ba620083e51ad213dc174478f87e20f4ca2683e507e215844098c8f0f1e035c2698b05895e0c742c88354921b1ffc1f884051026205485187b3160a49a426f878e89ef44dc2b086730cf237242ca806f098e3baca2384f7078e0dd23c7c3f10ac21e3c64780d7095e08f41de942910ee192c4864c8fa14645cc61f8c8f04be075211ed1370ac212bc85986771b9221dc037948d2851054e0968153120e0fc46c48155289a204c851823c9b13241c1f2888d063649b41fe85611d063dec37d8dc904a6536c1e48d258086062a11ec19d01ae1644257421786360f941fe823d28b23a0c0088216847b0f941fe85611d0622347bd8241047a37241c6943a82a7137c0a94d018ac23724137825289bf03b4a34415382a6137c0aa83f1073a5134a778c6e949b49040d044df87fa0fc41ce8c6f181a137c12f83b91202513406b88051025137e1f8899b01ae137a0a9c3f107a6101440987ed2146054c6378c0d0ace45cc12f81a101ae42cc0aa84af120234020a9c3f107a6) (q (ReplayFast.packedGroup 6 0xda2203c54f1a922004434428f851e0f9414a8407178212e420b80c129b20e841cb8b79176a0c6c86a86c30c5e47948cc861f27a5105e4ec92b51776105c5da4407852a0c1c20344178a5a253a203c4030a9e4b0c84e92f30f660fb41d0886929a603047a88171256a101a1b4c2dd082e2aec29383e3031a100c2b482950ebe453433b8a71000e215c6a4886910e61ecc40e90931eb604dc1e283e31ad60da40ec8b86882f15a414a875f060e0f4c8a68655080629c42a7841717862f0425c868b0e7618944888bba882f153c2018569213a4b0c97983ed0f660e8443494d301823d440b88709080f10849f391e717010b76203841b05ba0fbc0c6854f07a60cac55f840b1026206c3f6881129a6030455d8a3f152a035ca21919b1572195429694190ae612cc55b440785ba106c1f78627031a0fbc2a783d3213e105c4b384071036158c40880c125d633842968bca85bb106c16e8ac107de25942ad91790c4a10c62ae892f09390b762f7841b234e259c40d88110ad210c43af914d05ba4bac6f68bd085bb100c1f485690a4e03040b88709147e0b7425389e70a2d10c68d38967103620442188573096a153c84f8d49179228a4060443188061f342938531018205c42188ded1791106e2d4863f08351a6e1f791d88c7f0fbc31f91d90ac603040b8854f031a1a562b085470996058432b465983f23e2a32bc3d3081620543d994b1017626d20b0c18d23d2058231fc527018218d61f2824d13b205c4a298373145516a62d4841b051f001c1474629910e24a41ab428f87ca06342b08651219a4e6c69d946f0dae100c2a3831d09a20f2c1458145051e24522d4c54f07de106c29e85a90ac20f9412686290c6a4bac439881d131918d629385310a5a03040b88a2b0e8a506484f8be48c53100c1f786290a5a427c1e991d912ce158c40a881b01821ecc40881711ea252c42b98421017612d424f842b17d518a684f8bf28b5327642fb80c08a7b0f9404e85a887b7063436f83da8837106c29e83d50a9e0fbc2b4840b12ca204c40d86bf10222554a6980c11ea205c42018a3f256a29c421080d70dde086c5028a8d0d8e2b1a29ec3ef0a7a189e55d85f78ac6138a29ec18d07de0f4c2a78569153e097c9b8881310362044a6980c102e2338457592dd0a7a100c14a8a3f256a16ac538875f060e34345668f9306ce3bda20dc41b0bdf2aec2c5c56307de138e29391d888370fbc1e9840b1036204420d854d09c6534c00444e387de106c4b286bf0a9a0f4c20588130fda15a42718955147e0a5406b875f060e453432a8ffd233612e45f944e3829e4fa220dc3ef07a6102c40d8811083600242938d4888370fbc1e9840b10261fb42b48a3f052a035c3af8307229a19547fe919b0972300220bc54f07a6427c4b38bd1102a1ecc27194b0880f153c1e9841a87b7053c49943b583b20f8c1a88d9b026e1afc2b6439b861e0fcc1da8e728627155438f8d712a0e476ca6143118aba27fa08bc87f0432032a056c119015a189418840ad822e02b462c80e3196647d4a4a4311815a045c17d8b9d18b2038c6598823095612bc2f19495046f47d4a14896a822f045c056839b18b107361fb825f0c5a0f6c38f855510ba344c05f8237117223043df87ef0b561fa40ce919b0582195c18983111daa019432c81cc8737047408c84af01c632cca4a836f8aba42048c8849e846f0f6c38f90ab26d102b60d68237015a0bec3a042c587e23a5c40988152146068c20b81a0815b02b40718c77022e31d459e8bcf04970fc46e84237815a2cf408b83f101c631dc1ea8407046e2f3c17882fb171e205485587b3217a4c4c6a1862523ea3d5c6348edb09b6047c08c84ab1a1236043bd4237815a2cf41f880e318ee0f5408b8c750c5a0dba056c39d035a038c08b80ad19ba0f3c5ba83f1080e204c40a881921461ecc3bc823705f62ec4125926919a5092e06880e3229647d466386250bee20343448cd90caa4be42574237815a038c08b8b7501c608dc26f8c46846f038c1e783f1080e20543d9926919a615745ff833d0176080e251849f1aae452c8c8865309522034257858b01d21142056c1ad022e02b417d82f5079e343c20588150672343c10180e3046d080e2068815215636143f387b3079e2ff46228cd104be1574125827e815b0e6c1788d0f0736045c1e7840b102a42ac6c287b310261fb406882750e3e03fc6a98635262642f468d8d430c4e18a4362803702720ccc2d580ad018e1e343b088750ec6080c32c82c501ba17ba31accd1244647d211bc2370c7d17be5b3855d0d7a4c4a1cdc11709be0c121b7c0e30f3e31da13bd2231215045e1808117171e0e6c08b8c5905f230341f782ff01c6469c5e78301167a21141b7869b04ee37ac18b881318de428c8b9436f822e0be4606884505fe2f3c18093ed04ef097c62c83ef171e402462688bb03f24a6a08bc301022e0be45c28b9d07de038c6728bb0822f0be418082ff01c60e6c1b78bdf184e32cc5aa81cb04be1c7c1fb85ef04ee045c9f6830120121d422f7c3d70c4a1a5435086410c6a49ec3d4943c87370c0417f8bef023e269437880891ece09dc119436f86020bfc3a7827706de045e35182f906021b6c08b928e86df4fb43a7839b01c60bfc8d282f906021d440e5836f177e17bc5eb475186020bfc13b8f4e8e9f) (ReplayFast.packedGroup 6 0x4604611854f130a0f945db83dd299606542cb80bb006e02fc09b81c9248e1afc26e841f0ac20ff41d18287042e05542fa94231ef50e8e1d78d990501085e09b92ed050e05540028217100e0e8a20bc0251d690ed689d94bc85bb01f4791424d964a2cc459583e50a4e09342a783d31a9221a443987b30fce211c40e909329623d6c828813701762be45919247141e460435f8b0d111a2ca4a2681c909860ebc14084dd03b715840ed424d8a4e158c5978a73049a4c0c1cb83a116462be418d918116520ed48858b0c8573009415c82dd082e14c4296848f986a272461e4417a67e30aa1edc56523b10d8e614832787e2476216ec2dd256a27642b285310a5a308c60b8c2d072e379216ed2b50aca0b746148c1d07e20e5c53242dd809e4ad44ec8565000e0b745528aa3152626cc554839707a22bb216ec007097215cc439881d0aca0b74a5e841685bb442c5db42b996622cbc59289d9165214b495a8b23072e4c0c0278a72852b00dc10e4211985615343ba8210849b29cc25c8b2e842330a4a888bb683e305746ee415b8c4a47d2085c62d10ba344c46180bb1022452c2b984b3164d021e2b18b2b14a24292017cc23185648441d54025835a00bc0128c05010e30ac1f08aa50a9e042c5db8abb0ac6534c1d5886918461ecc8558d1b02b64c4a085cea3052a30a2043c3e5154a153ca1a8c290972021c5db8007157643344f494b329a61afc611886b0ada1ddc09b815f27ce304c37994e90e2a2e0c2f685f303b24d446104087954a12e42a792c110fa158c06b8a3f184900be0d6802f004a2ad40f8802f004a2aec108856318b612e42a7857110da1e7412680871a7602ec066810a849b153c62d84b90ae221a485584030ad23174538875f105a42f48a6862512222602108c02f03e22aec012854f29a621a43d990ab0656317468d9313217a02ec312824d130107c60178025156a00bc01281f1178e316c2a784b910fa4b0406b8563147e315a0f8c02f004a2f1c961854f06561ecc62e88691ef2534c4c08a0518ad058e35d832682b702ec312824c8207442c5e9402f835a00bc0128295020627a4081814f02be058c0ad415f87c60b720adc5690ebe45342018a71031a48fca1488768207058c0608403031a149c081815b03e208440af41f19a9203020afc1630182040c56186f327ce056c56884c30a4e158c201886710d621343bb83630a1217c40aa83db0612189a081c1630182149c201818d0ad2123c108856902c60304293854f29a6219c247886b0eee21343fe840327ce040c2f880d70a9e534c435877710ce057c25c80d70a4e0ae20afc84d0a4e320465386f303e216b45cf815507b5040e29384030ad233b49d8836302aa059c63e86f302060764314815f04ad123e1f18403031a1d7c538914d0cee215c1e2848f0d8617c4993448f9756401a108c211091d0f6e0ec897f0c52108435f8099254642ba1b1c3e3080633b40aa8167030616b437791df0b2218a41aa81e7063e21da15cc1a7267a1e820f8c6f30571057e35f92a282b7158c56c8a4f15a102f664191f118f900be0128295005e058c18380c10a4e0f6c31a402f8ad200940b18295060e0634a59802f06361b0c0b78a6d0be234bc37d81f107ca241c6928350805f058c2a794b3060e03049f38659005e2b0c3798ad107ca153c0608563080606342b7886710d2213442385610b52498c18e863902aa0f2c8f28cec805f158c885856f12c22f545f08bdb10ce1bcc25c884d24c605540af815b19da035c3d082b9257e01fc0178b7d017602f412c876706c654549e94659a96618d62b481f18ebe401a0b1c569147e05c414a816313b248643af89c282c7001c14a830717124f9c2b48a3f01ae05c47a884fb0a9e17c415d91e702c61af436281f10d162e2456186350cb107c65ea81f117b51b16545865716f91af66408ca7173e07c6296865882c7100c0cd8a710ebe1bbc8a681f11d763bdc2538065024a058c7f791ad0bae20cc222468b897221f2338cbd519023a8c6414667873248ea32bc4b9290918fea1482348c4f2b0ca0e8a8a8c3f149c935410398fa040c5cc42b98ffa1fb41cc90b9057224122f7c51f221516a60c685610a8e13041f294470d7e1b5c45284dd09a206ac20f80152332440214fd187053e452a00cc0191345101e2039187095e12a447986a6804b06b4012443181a219249e38e38883722b443444078cce50a42c481b106d310cc9d442dd92da2232147c0bf01bd05862958aee81bf0b0c16381bb01bd009616e8025051e2ecc55d8527080e0582147c2dd004a0584550854f213a0fb41958c03181e1b0c25c80d710f9058616e8025182215341ea816117662aec2b194d3075621a460487b3215625d431294b101760936497946c82c30b740128c1115423de468886c90c4a10c4604402585ba063414780250806153c0b08abb29a621cc40e90511eb62a8c1088a8682c32a4c1e9854f07ca158412681610182158c29394d323b221a41d789b30f661f9c18d94b1059e4c6a0b0c561031a151c2a78171256a058426589b30cad009616e828f1562009400380090a4e35244348873168e20748288aa2804b0a3c16e8ab107aa2a4c558854d0ad20a543af8aaf060e453431690130caa19c48788d5528be464434592871e7640547f084b30d920092147c2dd051e)))) (q (q (ReplayFast.packedGroup 6 0x6f6043841702b6013c11e83f70aca03fc0de83db07a6102c409881521461ecc3f381a30aea036c06e854f294a52c409280370a5a050c3d187a50ec21e440dc8a5b1daa031a0dec087082e056c027823d07ee159407f82cf0a9e0f4ca52840b1026205485187b30fce068c2ba94b101b603740928037064e134c2af81430f461e943b08791037a06e413f80c6864f14b45188d8a859f09ec11ec56501fe32b44fe823d195e0f841d58ca3052a268430f42958a9e0fdc2b2828725da15bc02f80db10d242ac14a423d847a52cc9e8861e847b0f942a783f70aca4bb406b823d0a9e15bc43487e70ac212ac25790b3063a178c2c8894314be43345ee825f07ba0b3a027c08702b6105c027832706ca09ec50283d307ee1594296853119aa32ec405835886cb0fdc2b280ff04f60f4c903840b0966204c85181a301ae508429688af197a28641a0c24b05890c9e0438565064e32d41f083ab194e0d042988363193d0d061f0854d14160fdc0abc565050e4bb42b7815710d10c9e1a0832686c7131422380a1091a10bc51e80e509550d0640693491ea2085e22380a12842123407480e5042d0c9e2b4875f010e0fdc2b2854f050e4bb42b7805f01ae036c43480ff28420c9c259907c864f42ac65089ef052b21741b2427b87ee0f6a104c5f309661a3a0adc025010e105c13d8b6f16a6153c1e983ef294a102c09b88150f6652c405d820916e248f44aa855b1632056c5b2420984123ee429886df20762d72104c3e507de102c40d8811102a211c3f391430ae614ec2598b5d0ac2452c251849f063a2d94328841f16321374104916884f7009404384170ad2013c3af827b07de0a545bb854f221e2d2c1cb94111a6e530ca078b68852b0c9c502854f07de0f4c20588150f6652c485588130fda52942988294864f0fbc2b4875f0a9e0f4ca52840b1026205440d87ed0f6642ac40894b10ae612cc14a8dc519c10a5605d813701fe0a545078e2d16c6347c5ad429587de0a545b5923d162d0a5601b83ef1a3e04ec58f8b6304be02fca0c865501bd09ee5ac827b127a14c40a784c528c22d3a13dcb570a9e0f845028b51075647cc364873b0a7622fc2598849169e1374050841f0b8d013e027841682af1ecc1084087805e0094590856512fa30141f88087182215341ea83590756428c2ba81a300be055c60594d302b20e8c434415780be30241ea897d259a055c6014087805e30140128b2107e209ec07f897d0a9e0f4c043852729a64af4143886902b21ecc0cb82950329021e0178c05005e0094590897d04f603fc19380871812302c1e98565259a300c1cb888b02aa0f1a043c565010e4b72193c02f180a00bc0128b2107e21594271802f17660094590897d18160ae45028c0885730fc42a785650a5a4b7495e8a65050e21a402f83970f6609ba13dc02f180a00bc5508025083a2c820f8c4b903e109260a5818a810f153c1f8856510ce021c4344217885600a2043d0a30f6652942ba81a3068252c2017c025042e00bc04385650a9a09241f883d506b20eac85185750346055413d85270a620ae420b8327029e256495a8c2e864f15342b283d507560fc41ac90a30aea068c1b182b987aa263c61b8211256a1eccaa08c1684f7085c1ea856507e20d64851857503460eac2a6871f0ade21a43d98d530421092613d85310492265213dc025042e00bc04385650a9a15bc43487b321560f840cb91f11846503c9894087964a09ec19382b9010e3c4215cc2b9076e429215cc3d510d221cc855881d290e4d2c35f8f7d164509ee1ea8725165226441d588c50ac62074595934b256a2c8a085c7b309e500be0128217021615942a6802f133a30a41f883d5049b0d641d590a30aea068c10887b30f76205443488c504f62512108c05f19ce0652017c025042e3ad408585650a9a084429385310a5a00bc1f1824d07e24dcc0d081a302aa035c15c814f10120d8c446818b03ca024405c436386c626846174157a696055c40a83a38f66231a1b1c4c5029e272427c8c150d7e26aa15ccc37284230b2126c99513423082017c5650a9a1c9401783f1247a2ef45dc89c9177500be0178249849a2724610421181fe15942a6856f10d21ecc8558211237e1c942b4875f0a9a0f840cb819523e24c4c05d81371846189450791871706184c2fa9086842315942a6856f10d242aca8887b30e4a08444ab83d5257a09240cb805f01560d92085cb25165e0ae408583278a622684593410b82162c341f1832716460c6c95a8b2b1ad6533a193c39707da29942b18a0516550ae63928b2507aa15a45948991075623142b1881d16561c241934217842e0ae41b185270a6214b42478c4286c729ac293852d297230da15cc217004a0ae41b183a31856310c2cb8537069215b22cbc3f1050e05742b6c739183d142601b8d8a87474cfc1d1426985fa09a21d1cc250746219ca7894b918450e8e8518d0314ba304a1b1d43f16610c9e8288b228573085c01282b90aca29ac193426f87ba532c05f8195006e09ba15cca6b1661085e15c821706c6149c62143638a4e14c42968c2f27a230da126c5271849085e01282b9049a159410b8327864e30aa10bc56506c64cfc20b8c250a9e3524433886910d6428c3d987e7108e1ddc6818c132302308c26182170ac2433432880d10d7e4bd426e42179826) (q (ReplayFast.packedGroup 6 0x5bc27c4505835a02f408094f110d21ecc4e281ad020253c443487b30a0a49a40124505835a0404a788873103a21a43d98563031a02f45729269152a4ce4559816f07562b042b08f5b151213e687b8919256112c605e80c1156a17bc5e3434987a23582104d107264106a60e98159831e483205ec349065206a4012820902b2153c05e8063005e534c4348873103a4dc413b8b5886930ca40d48025041205642a78063005e534c439881d26a62c4a104c54f065206a40318527069202f4a378625065205640d480630ac60094017856f10da21cc3bc881d26e252e49e88b5704122d3a1a4c329017a46040ac81a900c613ec01285991625056619481a900c6149c2a7815883b7256479188b70955056619481a900c6158c2b78873103a21a43d9802f07ee0a1c0ac886725da037406d81db017a134c1a49371292613e4a5794cb142214221a4c3f70652524c27c8195032e25dc28441db865206a4031854f0a4e0ca405e9181035200bc1fb84d300c6158c27d92ed0ade0a1c06d886710d221cc0ae90a30f6620740ed93710c6a532c062856c83b702f48c084b0817b0ca40d480630ac613ec012802f017a3ee46a4886910e642ac40e81db0a0a4dc41a48b588a0b2c7c8f88b1683b70ca40d4806309f6009405e8fb91a9221cc40e88690fce1ecc43386370a9e00bc1f2866904be0f74a6594af26e202ec06280bf026e2d4409d85051686241c44686bf0392152c0ed82808a0b130c42687ed0ac60fcc3798505087603fc7d480de8cd30ca40d480630ac60094017869b162502f619481a900c6149c3348329035200bc12f868107ee153c03185691a920a1c433886910e605540ae87ed215620749b880bd07fa3c8c85281f70ebe3b643a94681865206a403185270cd20f9419481a9005e0fdc2a7806309f64bb46a480d710d21ecca5781370ac22c12334c3290352018c27d83bb09620c6c01783f70a9e0a1c0aa92ed07fa0e1c37784fb0776158c8ec8d4910ce213406b856317b6130c71a850489630ca40d48063005e0fdc2b184fb23b212c2332c52702ad18de19481a9082d166658c93771622149c2b18cde8a7722e446190a3213214ea2b6c1a30342017c09281430f461d844e6815d13f915ae40988150f6613e229dc1a109f3428c38f81a3037e0842279ccaf02ba320a258cbd517ba0bb629382ec83e32f8454b81f117a90ffe18d8d668777149c41f41a989be06a20abc5650ade21a438f83e10756354c0ab434996a22424589431fa3e22d42176c3f502ba0d2429b828685cf0b9c51a8e0885cf0b9c8f58f4e85cf08bc6f48f7e84930c6c4078def041b064456941a98ad206d40d681a90ad203ec9d841a985da0f9434082490d1633b40b3816d03060b9c10691df0cf219cc0d484f306ae0c7c2b6420d99da060c1f2923f28ca0eec1ff821b041a06a21ffc16d02ce0ffc0c686eb0b3209b442b43bb87ca0ffc31b8f9109e50b9e676947d07ca0ffc185856b0dba1b5c2ca82e685db15a43328681049248fc3458ced03060bb425883bb0ebe45342ca86d90d6e13e21ddc66907761f4457844b18d1633b40c185690cca1a04124923f22262bc46a783bb85ee4472176c68b19da060c12485690cca1a04a32923f07fe3d9c17683c507762bc4a2c93270d6214ec2ca85e709610bb6a2882ed0cda0c2a345c0ef01ea37bc43d4681863605bc4078ced10f603bc6f7466594d234c2124c17104921992337c099031519967a889dc8a97152ca7884c31ec51966336855d1d221bd437c81b10cea21c43708433222d18e63378ac88c6b14f45ea462987ba5114a6546279d1e124c30685b3230d178e3d58cea8b5b274ca1045a9a7b221a22cbc46120d516465218ff08adb07842ca456b9c9615ac1e294708ad72824725455b9e0e140c82f4385845a3d341c2453d87ba153c0ca453ba8e2054449a44f387fe06348fb81a906a90b9e17391de841b083485744e38ad2353a247c54d0bea149c2b186f307321c6c45388a911621fb43fe90ab102242e4909856b0d020e9c39641d38aba03a407280cb03a600a221bc6650c2110be65084b319690ec61b784ae874708440d04365812e38c21acc3472356061c37a8480864f19ac355415787c2055a13bc7b3215609da15cc3e113f5018e1d18327009e021c217853d00c603041fb82b906b20d9485243598a9e46fc1fb856506b20ec215cc56514b6333c29682b914ca2fec1d0864901a2287c5d6442f87460c9c0278565287e32bc1f083ab1946018e33590a5013a018c254874d07fa50a498f43db84be49e21d1c327009e021c1d1853d07ee159404e928f0cd646a485280d700c612a42868365034633842a38549257a0d661e983f70aca428c409937106b214b45fa43c7814204821d1c087064e013c1fb83a2878302cc01443a394d60274947866b1452035c0318ce125ca4d24976436587820edc6cf8aba864f013c0438025064e2d4c1f783650a9e0f4c20588150f6642aca5880bb05d246245b8436587de2d942a58955287e2dc2193ceb5013a4a3c33591a913c21bd40d881190d510b3e85189ed031509fe2599206849b2c5442e8b62847b03446e384af257212a4014844d086d06f625c877e82b70344156404f882e021c0ad856507ee013c11e81bd14aa153c1e9827f049a336a13fc27b0a5a14c466693d11981) (ReplayFast.packedGroup 6 0x534c1f7825f058e2d9432a941909522d6c21d84b30a62254a126d51116d620348a58b7102fe09320b0c54f020602f459f808707de097c9b8881310361fb440894d3058e2cec32a8a0528322ce40b08b3684d705dc503421d8c8a1d5c35441ed871a461a002c1030ad200140da40df86660c4a002d28f0009036e5258c34800b036c06f8005101a42cc25584af0cee087430f40db89be07b406f80ff04d615942a7856f10d21ecc05e8961178e2edc46b949907ee00dc976828701b616c2135c1ed0aca153c2b788690f6600142ae94cb0176128c6ab90b3095e09ac329421d8aba02842139187092625ec87841ed81be001408181ed040320342938b5283db040c06f854f16ae2c4c002855d101a12bc5a986551a9221a443687b30ef2532c05d914b09462d3c31284b31ab5037e00281ed01be0804293880d17f1080600281ed09be037c1e980bd0a4e22bc6208c7126e2205419e80bb2296080206fc0df03da0014137855d0a4e09fc14080a1084e2684747848d06c608745fd428f832244f2140c80d17cd09be00281ed01be153ca5e88150f6652c405d92070966092c2ae914b172a10cc293880d094612bc661826b90ee20a4a14421da1660872100c5270a62330206fc1ed000a040c26f80df14fe529409b852716de518c2988b6081bf040c2ae80df04022c3458f93531342205458a87b90a4a2c62100c54f095e0dbc05d94b10f661eec40a88c526e2544459840df87a603fc08180bd09ee149c59d8b1911d62caca2694a504be204c40a813d02721fb419e80bf2676037a0f6c00503da080210ec97b095d080626f80050206080453f91d90ac628145b7420189be00142a78103040212c4081855d1a9215cc25988af216612bc2558b5d0cee26844bd8b70840302f42828b0e83db153c26985650ade21cc40e88690f660fc414392bd297a25e402f80bd12b6424ca588037024a050c05587a6800b4a3c002400f820602f41f4400589be003c081800503da2d445ed85652966329ca1084f7193254e465441ed8a5a00162a780ff017a0fa42b2856f10ce21a443687ed0f661f9c3bc800518aa27dc6538bdb18460f5c46b9499052a097c1fb80bb018a02fc09c8ca9050e4bb42b0805f09ee128c3b68ca3095e18943ec8a2f0caa0a0434482c3039646da002c5650ade21b43bc88692156211c3f387b3017a49a462d8bc7134e021c1ee853d2996217412f83f7027e02ec05f8c5d050e4bb42b0800509ee128c24f87c918ae12bc312841f0caa0a0434485f50549003e947828f0aca03fc99f8201001e09ac4b484df17760b145fa84f70775003e1478201267e0f4c1f8856501fe09ac0f68a4109be30ec9b88813102a481ca5290a3067a04f409c8575034602fc002805f1082003c25f91ad0a4a0594666830f071e13dc1898cd483db09ac1e9854f07e2159407f80bd297a204c40a9207294a428c3f687b3096604dc09e81390aea068c0cb815509be087412f84af0caa0b0c0fb818b023e027c05081ed1746184c5d2421d931e0872135c3f1138d080699f80bd04022f2c28f852b179a50845e44201a67e153c2b280bd076a15c41008c6b0966317ca10852718cd080607f851f0a5618d4295851f07a6153c1f88565297a15b4409881510322074a52825f21461fb43d9877909b604ec09f84d50aea068c02f80db095e195416181bb04de1dc41b5820106ce1abc3f087230afe18ac13585a30d1118d6631942118e115b61e9854f07e21594a5e8813102a529485187b3027604fc2ba81a3032e08744d6942113710a3e94780ff020615b431b83cf09be12bc32a8635162e2ca49b8825f07de204c40a94a50fda0cf409e8139051d18d628f86348c6f02f459c851f0a562ceca108b368adb040c2b684df096235242b9863516d22d94259942116b518d60a093e1294a0fbc47584f7166115b62a780bd167e2c3c26f8505810e1a6c1f78563247a2cec27b8b4087d32cd427c8b50829b027c18081208207040c0c68ce102061574201818d017a15a4a35892f0a8e50a4264814d07d229c42b6875f229a19dc37f816f0a0915b6947856d093a1bec0d8414d820602f43c9818d0aba151c264892f080618d48ef863719da10840a684f52a1e4404020887a8c6f18d48ef8793031a15742a384c928d6100c0b7816d095e15b40788735038224ca31ac18d285224bc43b864b196d17be3498d308b334f04891456da8ca471c6ec454b82de48da284c183029a051c498412d8c8a04b2282c421029a10d46828b9487272b6431695391a264c74567431787261bcc0e7412f9e1641ec27f9066820706b4081946b004a04bc5688317147e2f6c06b92c30cae1eec65388c5065643946544317835a040c0978ad101822f6c2b181ff8a4e442a097d46b004a040c0d6818d0a0a05c409781ff1776153c1f788630d2a2fd20ffc0250a9e0e74979412f947e035c27d80250336153c54c88e715520e741f7937104be530ca528813018a02fc09c87ed058e0b0432a91df062e1bbc563812f03fe34aa282d46b035a03042b180250962149c6a341038206009427cd2690f6621a4296894b133d040e9d5810289630e749954103835a040c060856329e221a43d992690961040e28281ad031a02f406085630a3e53c443488730f66207493483d3221600941d590511eb6040c5e28b7b0ac2))) (q (ReplayFast.packedGroup 6 0x4364599404f81b600bc02783f709f20ca4002856901560bfc17d84370ebe038437380df173246741cf904681bf13e41ec802f0a9e292c06f8e2d199d038601780a103e102ae01784f90aca02842a7800504c20eec87280d122960d6c654405f8cd6071434f89170d4e180c307404f85da15941ec854f01fe0fc41ce804f11160a54a6180d70156017ca52942101c204f409c89930f290bb627c800518460d8c61282ed1426304c1da8c2a877722e446190a32132068c51188d684c30fc413040db805e00140d684f90776036c20d8b5107de33941ad8b6a883700bc0d683bb000a0d8c1ad841a877700141ad83ba81bf0fbc06f441b96562d4c25a8b708777153c0d694d3142613545ac4367802a0eea14ac3d90a9e037a130c39d13bd036e5948363165500be002924d005d013e2b283f11bbd00be25f8261005e03fc21b82b301b6021c1b389ef193e328462982950a4e013a1b3c0870aca4cfc29382a518ca26b416240db8a9e0f6427c80db07ee0d9c20d8a051931106e27c8a4b140a32f21b3c3671496284c64d43679942037c66140db81b63082130c261005e0d9c0d68087166e2d3c1f785f7009d0d9e017843706cd098600282ff005e153c130842f035a2cdc5b182a50836534a217c261005e0d9e0d68b4f164e12d45b14261805e0014330800b0abe2d6c27c8261166d00be002924d005d05fe62d9051189d00be2a780050ad214c425f842f0652013c017817f10d221cc3d990ab103a10dc3af831f05da0fdc0ab933f196a320c2f983910636504c843431f800a06b41f18367131a0c7c68d90bd16ae053c05d86bf141e3df457f848f168510be25f853101fe15a40d684370ebe11f499f842f010e316c4d3829518b910be2a785310aca15bc43490ab21ca10bc83e447d8a62135c2b984b316ae2ddc53f847d167d135e43490ab09ae2cd48728b5889af21cc40e84d5010e3a5c5a0443786b60012130c2ff04c210da1b3c54f16b20f4c84994b106ce04dc05d8a0f16151356439881d10d242ac872810329a912fe1f48004896b0fbc23ed4d5218e4a5a21bc3e70c8e1d5c39e86ad0d5216d421b43e98c9247d421843db8192370a1ddc4cd14790ed61f3855f0e7e18ec1f38e4e851f0a3c188439387de0b0a1b5c55109c10d9e1f78d6086730fcc1ed41598aba0562031c4fb00c50cce07492928627063c4a34135831a04d215cc08718190ace13a8004854b0ca403141638266058a017c329005d03260648dc68503011424290bb09ca01c40e1913c84ff088426b423b8442288210ec18d12bd080e2a88954840306344f841ff884e526446b8137017607fc76b85bb0b3107fe76b9461098e1b920f8c4270c4d072e4d08a84837b157410141a98aca16a42b74153889612aa089cdcd2935037e2b180de82070fbc59840df8a4e4d5a007c1cb073e08ea002c1031d6a054c06f8005001e09342b280ed0a9e035c05e811314b206a44c081bd02c2308c39583f72661044e3358ea102260872007c00501be093400741cd98ae0bb4624416189f232a20a9c0df000a040c05e815302c22f845ab8c5b196a15949f08ca7049a2b5c96084b51342327a0b0c15301be001406b81030ad205840e6856503e207fc5f18a9711ca353c5db41ff8cae0e4a0f8c103000a037c0a9824d02c10736081800501be054c0b080d716262d6432b951114f2230c137820110222bbc5a74161817a05840e68bc717c64f845ed41cd81ae195c0e680ed139d07362b281a9037a32a44fb81cd184506f693493e10f6230ac85192fa8353159462a8c5d010e0ae497d4161966a2d449f08b5882a7037c0028103017a054c5f08b5718b6159427c8ca7140a06a465681ff15ad054e2b0854f01be001408180bd02a628140b08b13178e2f742b283d903522a5c0f884b9037a08642b88bb710d203cc3d98435112e065c1c682b2835315840d4416182a628142b0854f01be001406b80bd07ba195c0b0815903a62ad40608a2f0a4e534c56192ed10d20fdc3d98aa5032e225c07980bb071a10d42524161800a035c32b8153140a037c0818a7904022d4c1378d49169e21b4259816082a7037c05e8153178e13e45ed41538a9e037c00280d7020602f432b828102a613e45684153817a040c00280df0a9e035c32b828101da0fa42b282a50966054c3d887b3214621a40d1856f07ee26520a9c5610a9e09fc934858f07ee054c976852719450a962b2854f133215c41fb88690f6609fa140c0d7156a2cd462a80ed010e0fdc49c427f810e49a4611426f81ca03a40e981c1084e132489141618be620f43bc868d0d1e195431284a9196e10ec20f847c82a726f410b40df820615a40da83d3000a035ca028005020602f40b0827f01be2c3c58683ef09f2339458b82e9163d037e08180bd050209340a980df09f20e7440a88bb1651054e32287571c8a50d497e83b7258e04440a940df87a61ecc137909324d22ca45b583ef01be2592140c54f020602f404383ef26e220543d994b101763a845a0895504ee2ce213fc0ed000908660b4821884df1ecc19c926916d505860028103017a03b40b08b0f161a0fbca528141162e09362ae81a882c303b42a780d7020605843a58813102a206440d87ed0f6642ac41e8811296249a405d824d16d2534c4068b6e849b153c06b824d0ac2127c20f81a91652) (q (ReplayFast.packedGroup 6 0x33641ce832080bf017c0d981ad000a038c1ad814907560b46002930719c9052600280e306b60524431836a82930014071835b06c60e744318b75000a159c1f880ad01c60f4413a81491116204c0aa90a322e6035c3108bb103de0b421b1c00501c60d9c1b143ab96ea28bc64b43a58de605741cd4363800a0d8c1b5cd9d19a50d9e002839d01c60d8c5ba8c470ace001407183d104ea0524994881501ae0cf494780bb07610d8e0028d0f19c90d6e0028b3d18ee0fc41258d7118ea0bde851884522e50b166ce8b5a80bf001402f867d058a0bdc0d980ad0ebe35b2189c0a10c25017e16282f700be00141898005073a06cc190d0e5118a20740a481ad16d9017e00282c505ee0c840d98cdd17fe017c0d68b7480bf00141ce83cf145e325c00283fd07e202b4538866b00be07143778cc70d4e14a42f68fd286430b140d981ad000a0e7487288c5103a052458d8ce5249a343a171c6f31c810b1600282f706b600141908005036627940028bcf137e03fc1f885671b5a0b1462682b905c60a1ca08831e86b706cc63b4321836631ba18fc3f10aaa0f4c0a4856b11150c4e0d98cd885ef00140d980e285db19ec46942e785ce2ce43648b4085cf1b2c51642e5859e29246bf903d0e16422a167c6bf10ca35fc8428711207d06de00281b719490ace35286d1056633ec236905a856711e4a4842af820a3a02152c00517be45f462c42a18d4a1b4481b847320390a566f88fc308da3f1a143c0050e8231641cf8b9c84f7001455e839d15a909860028c9d073a318211ac0051f4e4d149e54225800a3ae205ec005157a02f457a4217842e3f2c3888ffe842f1c3c3868fc8841b001471d41fd800a38120e6c5670e3e15446bd41a987f2082c9588633126d05e6336840105ee082c47f8de305ca1bec13687af21c505ce3af802e82c3001463f8a2f16a904e6291916d06d50436002891c805b001401640df800a24b205ecd8515cd022e229808a81570fbc98885fc810f159c9ff402f800a012456a4025893a10d4100400b82e64ada003c19101f900160868139000a02f41f1802f000e07f435c8024800b04e400282250049001601781390ad2001455d85630016021c05580df16820f541d581791671037e1f8841d01bd02ae0438005021a0bcc336912501ae002c55d8563000e04e42a78b3518ba073429394d3130e4bb443483a521560eac396872b18aa189435f8e750cb606a415093a6810f04e404380051576162c05540df9582037c53a40ab82722ad42a780ab1669002e55d8563021a04e400588890a4e1524043856f10ce428c34d8139156a4d7459a410d821a058405e934303f907c61f181d91aea25ac2d241e787c60834124831b111a203c6bb410d821a138c0b0410d805e00142b08161042e04e455d810d157e149c20e8d49167e21cc40e817f1eb6079c1778b90821b058410b8abb02720f9c328826109721074a6c91ff07420e5c436879d03e2433409a86b50a9633b406b8235021a1ba403f850910f507c657d81f1166509861338abb0a9e534c43488730f662074a588f5b01762a2417782ae846b433432883e704ce170c85a82b0842f04e410b8b3502c208969a18004842f00bc20a4161805e105c09cc13903fa085c0b041e784ce487c1f38403031a1b0c189913901ea079a10bc2390009079e2088743083251fa09cc02f0272149c6a484b103fa058410b81390a9e0ca4a6988690f66079c25c832b09f2329a10bc13902c20ca48ff88690f66079c002886d0f3a07f4866856109f6063469d88a5017648d20fec02f1d6907c6471802083cf2714568410387e2040a0bcc26702b2447c3af82f30c92447433180f282c305840178005000e284c0604161800a0584017854f000e03041ce932b29a50586017800702f230ac060854f29a621a43d9856907b2065c0b080bb03fa353a0bcc54f005e001c0608527005e2b649ed8b5929a621a43d983d9032e058405d855d125e127a0abc75f221d04f619081788043525c105802082732aec00240e1a852225411a40df8a9a1992055c52727b502762ef838880c70f3ca33404f86ce085a017c005009e0bc401780a101da532200bd2a10ce6005a027c04f010e02741fb8565005e02842a780050ad202ac1f182a500c6149c0ab828701be0bfc17d91d9086e1d7c2798ba107220c6c0f3934d05cd037e2a7809d01560a94027808707ee149c97680d7000a00bc05094c881b70c6c93640ab805e027402780870142001405582fb01b6037c62b8b8b06c6171c5128c551db614b411240df87ee00bc05083d3081652944098137059d036e1fb85650a9e0014293815723b20d6c62e40ab87ee00bc2a780ab01b6315c1b18c550a5a257497640db81560fdc2b2802f0142001415980ff0ad2277c1cb827b0a5a0d6c06d83630e12312a06dcc7313720b12055c3f7005e02842a780050a4e4bb406b94c8813b00bc0278087000a06b4050809d05fe0bec05582a519fa2cea055c005035a153ca69858b10d221cc06d8b34813b00bc0278087000a06b42a7809d01562cd415294d310d221cc06dc7b3215620741ad831e8157021c00281ad07de162c1528b3b06c62ce4101835b168102760178005009e06b4335805f01562cd404e87688157021c2a7800507a60fbc055840910362044a6982a514522cea055c39715fa) (ReplayFast.packedGroup 6 0x32620193de818f10746d6862a815f13145004097873218ca048c41b06421052029c0c90256025c1b28053064a024449d8189252902460958053015e02442c684510229014e0578123018e03240958365013e025c0578053024603442c081f302b6127c21c8147099254141dc941482b704ac04b8091015e03242a0815b02d245fc98041698256045608a84aa82b7113428e85e1095104ae05780530246034409080ed06b604ac0a280c781a2534411b896b018d051622694dc818f034406384a08257014c0688123015e0fa4a6880e328521d7c10640af80a6048c06880c90142013c090805f015d014e09180d1028a283c11a805302561284368864f09263a3c306412b8192034409181fb00a609bc074814507c6038c215922f232a0324068812303f603a4029842b0052038c1f1814504de48bc0d694d101da08d4214835112b205a40578005141e163434d815b04765174a8d860c80a70344091814507c6014c0958051282d04ae06480d103f603a40a283e3245e00a41a881592361014e06480d1024607ec0768145141e08d40d680af000a03a41f180e30942127c31285410a92157411e8a1500a600a4a47812b13e609fc7c48f8508d2189a11ac0c901a2048c08a81fb8242061c1b28f51291e20242a084ab1072127a0a2c0c9029605141b283db0241048e09181190955056e26a9411097d048e4dd82f105f6342405682ff01a20324071815b03f612846c0812307c60ac41e28e7104660d4c09b88f109a9048e0d682f1019202b40ad80d103f6048c00284a30a92150c2a084a123ea0bec68483e301c6429c0288289089648bc9138def0052523c0b483550d7e1d2434d8234847b4d1c26a41fb85e20bec68486250c9e0a6476681fb0466135a0fdc1ad05e2001417d80e311da08cc26a415b814202441b28f5122fd048e06891f502460bfc21880af078d048e05780d1094247d425581230242056c2e2916a8247034425084ab01c6047c17d82f109ae34246c08572818f46c40ad40af849a03a4513811901ca035c05781ad0ae203b423983f701c60dbc06884a1093e1894327863d0a821ef406b9173033a163c0aa8a44815f06b42b884df08e60fdc06880e306de02bc15685bd06ea125c73a87bf22e6163c4de84cb10ee08f2057c60301c60dbc1f0855508e60fdc38f80ff04ea15ac8d89141009e048c2c7835b0ace130c8b981d90f7e1f0c26b87b30fc61fc40ca8197015e04fc063878d092a1d8430d826303f60b2a2b9c75f0459044620f85730db61b6492486250942044494746d9883e1b6236dc6db0ae500060008785108612f2085c10b1a851b6e20f86d90db6158c92486250c5a3d5c28246db883e1b646a192490f66189440a8f570db613e49b884df08f91b6e1258e9709be199236cc0e30ad20f4c1f8938314a51b5e2c78d030c6515ce07181ad083a350c3dd88c50aaa15c41e9841f0e561afc36586c90ae6409c30f46d181a2192425045318912011421c43bb87fa165493b417f82fe0eec59f417f82fe35142984005800a343a362c0050e8102b600280ac81c7001407146bd800a4d8235cc00511c1011e00280468d6b0014a8446af800a3312024c00500911ab600290088d57001487646a9800a1ffa352c005260d1a6e00293888d2b00149404693800a2182347c0050ff51a2e002896e8d0300145334673800a2b2a334c005155919960028bbe8cc700145964661800a311a25ec0050979196e0028a628caf00145794647800a3372322c00515a914ce00285328c870014665463b800a306a31bc005189918d60028c868c67001463f462b800a325a313c005197118860028ae68c3f00145b34615800a322a301c005194917de0028c388b53001466945a5800a2fda2d1c005197d163e0028caa8b17001466b457f800a33622bac00516bd15ce0028b3c8ae300145aa456f800a2dca2b6c005150115ae0028a028ad300146594565800a32722b1c0051961153e0028bce8a9b001455e454b800a31a229ec00518b114c60028c748a5b001463b452b800a2a72293c00517ad14960028bfe8a3f001458d4505800a2f7a27cc00517f913de0028bf089e700145c744e3800a2dfa270c005160d136e0028b9689af00145ce44d5800a2ec225fc005175112ee0028bae8973001454844b5800a2e9a259c005097512c60028af4891f001461f447d800a3112239c005184d10de0028cd0885f001464a441d800a2dd220dc005198d105e0028ade882b00146304411800a30c2204c00517d10eee00281af18e905fe0bf8005036631d20bfc00518b631d43ac8c7907aa2afc1f88555213a2f441dd8b9102fe00846078087040631c49668c6a82ff001462d83f118ea313c0bf8dad072e205463894110f8e31aa1ddc00518ea0eaea8b8f5a80430bbc01092750c290db6321836c874b1be4997436f800a06cc659436b800a39d463b436780e211421b1d48323610d6e002805f035a0d6c5ef8c2716aa038c659871f195631641b18c7f0ffe0e921b1c00500be06b41ad80e3196615546558c5921ca22fc461884921322984652821903a64a3c257836f0176295a1adc005184e2d5462c8cab02c200141fb8cab000a31640718cb30ace155405690e5117e21245308ca5043203241b283ba864300149f08cb8829309dc9da405f800a017c0d980e318de))))) (q (q (q (ReplayFast.packedGroup 6 0x385a0e0c5f5073e1c5a0bdc5590a8d003e31287dd230e003c20d417187da54841c7830f2986204c29c85aa824700fc06040c98ba23ab2057c5d3070502262ff8a3280c719044e581b0809b0ae493485f6807f06bc0d693ab02e2100c6768a071456032406b86ef007e00b47a885f10cd219cc210818b07a6026469e86b4807f018c124818d02e206b46768a0701924eac34a817b01e24f9c51586f9005e00fc04c80af10f6013412b8251011207f430583070246193201fc063049206340b881ad19da281c06493ab0d2a05ec06b802f007e08742a481c100fe0a5414c824f24c23f242348fc2852b1a5420a86350f9e391c20d94430c4d07060b88ced049208742a48063031a06b450380c927561a540bd80f1145600bc01f80af10f604dc09182a103a61042091c123036f15840fe41238656022430291970d563f42031c24902e233b450393ab01921a5451586ef01ee03c406b86f9035a00bc01f81230312070403181b705420a540448612824700bc165829907a6048a165c6130c220cac04485b51fa213d43554249831a05c40d68ced140e03249d5869502f628ac5148373009105ee339854d19ca391c25894430c4102f629e80918c66391c301403f82e2501c01f83470a82087451f403f947e06bc0b89407275603c415d8f5102f600fc0578439236216dc37e8256807f05c4a0382bb099a145c7a880d7035a06bc017818d00fe062494a83b9050200fc0648ce1081a20548558249017a1aac0489261207211d481e42ad8a7a180c9f0856884af062c8fd89f904ae08cc356806285330a6480d901d08ea407a14cc299205e11ac81b429988de11a481841d387a6074a031c4d709b613cc25f92690fbe018a0dbc6b91a66189a095c3cf11964b5445541238aca104431a8d3d0969032606481ad0c8903260c680ff0246141401285631a5a032401786930dde04ac6708a29117e180c0db877724c9048e016853d268611cc07f8a3f034e00bc09180490ebe512c3018e4724d228e431987b107660c341d686fd0fda3232091c18d1a5a1a4c9f08122804b19f40d686451d4615a4a3584730ac209d4183802d0a7a06342a3802f004a18cc723860319c20304379829919da05546b1839a85330fcc322802d0a7a0c3c12f80c307ae035c14c853923da47248e987991cbd00960c681ad0c8a3a8c2b4946b08e615842a3825f0d860a642a98603285200941c682ab8c96166a012c1ad0c8a3a8c2b4818d0d8651ac239825f0ac2151c14c8553004a180a14cc0d70c8a3a8c2b48561018609d4314887d0c4a12dc4e884a30aca10ac8cc42898c1a3a3c309427f84f6117c713427b84de09cc23a845d1c3109ce23c84770b2d09be3678f2108f61194830426b88c212f2134c3fd1a51098e27e84ff1e2909360d980528493491485d9446847b06cc11e83f101c610dc1018646847b06cc0d6856e8477038c323421184222a0c0d78656846f25b47c68c1884232b5c10880270cad084657b83f107c208dc20588150f66204c851855511f208ec08085670e660684101821084770f8420588150cae1f1c1018ae8846f0fc467242358ace0e8a10ac3b3074e2494163420fa02609cc80741fb8a4a038c29541f38492491a0f1d1871c9907762ac93cd1b0d05f600d917f0955056e2c0817c800f0634003414787ee036410a85fc810718b4856885c807300e404180f587920ef410286250556368206fc18f0a8a0644014893b00ee145a062c6c90a4900be0ad835d005e03d406f8329005a29741e984b107421c7c2aa86b502f219a41f781470a56097c6b8937104064d142d588150d821ecc68d8d43018a34d20e3c76f0631051e13481b5038e17ba06fc0f502b600bc13d86c502f2051c1e983ef12ce20540f1875703e6037c4d7839d0d8a0bf4855852d06d6155468f934503ba152c35f87050e1e094c3eb900d0bfe00aa0f9c7b307a6030c7ac833d0a59078e0ad93ed01e9074e1f79230835305540d440f5836a00bc1e9815b02de1b0c06b80f514da477c1c4865503ee0b840a38e3712cd03d60ad86c301ae05bc01783d30df6074c0f9838d03f603bc07a867504a6250c36290f72772378401483b903c6511c2da8adc83f700bc1ce83a103f61ad427941fb82b600bc0b786c301ae0f4c0e981f3071a06341ce81fb04f6152c0a3855307de102c84e88151002153a0fdc561063632441f2862f2332128a0f9c15b03fa12c46a5827b0c42347c32a83a1063622e446284b91ace1fb440e83a90cd1074e0ad816f005e074c0fe84b104f60e8418d8f23029e12e46b381f702be19a49c9852a83a7056c37d816f005e0ff48c0827b0d8a01243a281fb04a601bc89b90cd0772359c1c1814703ee0fbc4b388130fda0b0412f80df873a153a017c1d3005e056c0e980df0a7a06d414386c304d6163c6ce86030c8a45340f981730abe0e3401241fb843205bc1c694db04e20f148ac8029038219ba0f9c6930d9642f47bc88c30a0a426417e8d1b017626bc1b68252805f1d14335802e83a7056c06f853d036a0a1c361826b0b1e3674301821902de19141fe8d3123be0e241c3820f07720f1419181d3134a4dd42f7869308320b3c7bc850483a705cc89b887682d32274282415b8d52037c3548397005a19ca0a3c39d057104ae3f2812399c2180a08ac15903a64a3a068c0e30ebd) (q (ReplayFast.packedGroup 6 0x10420e7c1ad0aea0fc4029840901c6106c9b88203102a09dc31341a7a40a079a0d2c1b3159d050620a81410c4d05be642888e82db058c3904167a36244620afc851119d054663d815f1912059c0a88b4482cf06bc31a415f8c6a35143ac863482a34744a8b8634829b038c330824d060211cc3328113035a092c331413d81e602e2096c0a5230e109c7478625040a18fa075c0eb0939048e01680e7836a048c9bf86450cd20fbc073852b02460f4c0178405102a1ecc096813d076a188209ec3d30aa649a40ca854d026e057a096c02f0c8a12c4672948b1a86153435f8137046d039e0738621024605bc01786450d86035c09e812d0cd104f69bf8122825b0fbc12f88bb102620543f687b3058249a40fb8f230a99039e13a81230c8a00bc073840d1026205436187ed01ae03ec33483071ac62a3a073c1230c8a04f42a680e7025904f6091816f07f6460474181f70962048c32286c301f6035c9c9866882471914017867307da414440a81230cfa0034a0882770c41048e322867320a2205c3bb88150fee1ecc40987fd022604f429581510a9a391c3108167029a105c18b8122829b518c76b81010d7e1bcc962814d27f1059e1e981370a120654142866882a3044c322867320a22054855813d0a5621742588561102e1ddc3d9802f02ce0f9401f81010de6073c20b93d10c421edc35f831d06a904f608986450ce6414440b8777102a1ecc409802f027a05440b3812301ae1bcc0e7841702da18849de887b014a026c25c82550d8e19a20b6c6f30f6e148c35f866706ae076425c41678c8a0f4c09b814f032a154c310415187c61914339905110261ff420183ed005e063451f8ced020205540b6818302ce1bcc1b8830d07960d440f28a16827b1914339905110261ff42a6813d147e33b41718100827b191433983ed0a9a33942588e470c42414440b8777102a1fdc01781a7027a512c08081cf082e28340a6ca6f038204dc3da84b8827b1bbc37991cb018104b643184b0825749a48778330821b1d7421f40cf87aa0f7c28240c787b20f4c29e400d8226031c006832b2229003606380ff02260034067810d0a59033e31580cf083a391c2d4812b0aba18c2095c0a522c5033e3158e470b5228bc502857e801f05742bf400d8226031c26a862b073203fc2b4800f0a4a033c29681b509aa0034315866127ce04ac4919362819f03fc086400f8c5603fc08684d50ad20fb41cc852d0686030c9b585a9019e003c40c40c7822604b431584b10ad204f426a815100a614940a685a9029e06b406381a50afe1964330414d8ad218ac0f0856907da0d2440b8777102a1ecc2a983d3072e06940ca866105f2462c33683a50dde1bd47a481b1250904f6096862b03aa12c4089814d0a5a15a41cb813d02250536180809f0ad218ac1cb814d04b606b430486051c7e1a74063857f1ea2077c71c852483bf0baca2d414d8ad2077c3158397035a107433f857f1ea20ccc065802901ca05320eac12d0962044c0a892ad03a907862bf81ad018d07562b481ad083a0f4c330862b07da069426a809f06024a3c06b81e10a4a097c0ea8813072e22ea0f0d4391b7a01d49af41a587a6232c40987ed00a614940c9c845067105460968569096218ac089852d044a04f61878a39022a16a2096c1130eae038c0178673022604f431091510a9a0c3c071851301821bcc401812d0ad904f6089829b0d7e038c3398645211a50fc2a6411383d2044c10880e3032611f40a8813d05ae4db20a8c1e90226047c108413d8ac604f421781e9022608440c9847d05ea12ec1ca840107da08ec12680ad01c61d7ca088385045a50340a884368327044c10881ad0ade044c10881e9049a0ad427c825f027a10bc2b183ed04760f7c05681931ae208ec38f813d085e16ac1af81e08327097c09e842f07da08ec1ef83290e3e196c2028813102a16ac0ea87b3062a037410188c6822707f409e842f005a158c0bf83cf1c8e10dc2b08193047a13e41f390cd0d7e044c0d281370392080405d85990562139484742018ac604f4217802d02fe03fc11e84f9219a1afc0d281c9079e0f9c0c98e47086e05c412e82b101a603340da86eb040233b211ec0ff03d209d49918306832704f4217804901fe00b40bf8e47086e158c01781e9081a20543f387b3079e1c9431287310e6e19443478307018610040b881930506097409b833b1cb2364424d83cb02c63bb20f4c13d085e158c0f480ff009207f40178725005a05fc1e79521102a1ecc3f3823d0c4a1a3c061928303260cec141423d83d203fc0fe802d0ac600bc0bf813d085e0fb42b08e47086e548440a87b310260f3c1878d631f9a16ac16484f9018609e40c981a51e4e04dc35f81f509e907a610880e30ac604f492a842e83c311f409e842f0fda075416180d7267504f60f081b5047607842b7856307e204f4672817e83c306b410881fd027a05fc9bf847d035a08442b183cf12ce205409a84f90f6649a411c8436826b0f3c09a413d805a084411d8555035a15bc95a858b0ace158c1f883d501c60ca43af823d09a60c7c29d83a1217a12ec35f937903c20e4209ac0c3067903be0778267026a0f9c328813d01a60ac487481e905b2441413442738ac600949a1850484df00b405e400d85e6003212bc03f036909262a994c2843b09bc13d827304fe) (ReplayFast.packedGroup 6 0x17ac4908081024201f406580f12411020600084af0102039c2e280510ab235f42bc85eb1556041c01587450363455c17241078102039c2e280510ab235f41b180010bd624842c9861d0a8e03c40f140b7899e1652000c0010b8a01446be808105c202dc16d86230bd600ac07980ed099e05ec07340b7800201446be85c50bd6248424b854701e203ca000c0511afa0d8c22385c500a22aac6be891b2a160d8c04080b7000217ac490807d0a8e041c07294c10051041e0288d7d0b8a2aac48d950b06c602040d880010a8e129c873807d020e008c34f84d0820f1dcc073400188a608842f589210ab2125c2538000816f02040288d7d06c6114ca8582210b8a17ac490891b155602dc09884a704ca05ec24b80018d4e044c7fa800103a902de0288d7d21ce041c1bb821f010201f45558029016e52840e781f5069a0b920efc50f06e9073e05982910946156407280e6836301446be842706c5041e16f837d21cd02060288d7d020e07d4016817b00a235f42e285eb12420204078c131298102062e280511afa17ac490891b0362373c03e802901e217140288d7d0bd624841b1891b0362373c03e8029016e041c0fa802d0ab2109c07f8aab039e0d3c1a5834505be439c04082e483ab37dc6fd86831bf9073e0c5850f24fa2294172410780a235f42e285eb1242246c0d88dcf1556073c05b810711a225ac15186bb0796129c16f869f21cd073e6be85eb1242373c03e802903aa041e6e784a71cd605ec1ba8113039e3fd437681071bf506c607f80511afa17ac03e85c5036202cc0148499260a151c0eac4cf094e20ea0d8c0511afa17142f5892112362aac2c881b10e2607020e7cff50d061a1480841c19d0e37ec0828ff283633f1c1578df0834b1b548ea419d851206661598493002505467e581511f8d057e71f84ad0c1505463418fce828f038c091412980a6039a07ac18d007e101a055c72f036101be248821d002701bc07a806f028e326c502806f025202ac64f8ca10aca051c64d80ff10a215647518bd90aaa0f8464c93e123e6314c46181af213235140cb80bb2236355c369804510b6004c00888970eaa03f443b8ce322ae3482055c06f01fe02ac2b2414780de15940a38c99025232840a0c5230281051e03785650ab204a4650953d193e54043df81470f76231485e90e52626217435f8c530c4a2f6424e83e3125e2d3c6818f7d02a1051e0378565025232842ac95010f7e15541f081970176446c2518d57125e2d3c6818151034a3d642fe8bd9184218f41298896828315541f086c923e6130c45f88c31092426426e8197083e243a094c06f004e159207ac1a50ac903be33d8897095212bc07c8d588157057c037c06f036601bc0d780ef07de0f4c20588150f6642ac03781410156030450292c90156030407783ef01ea04a41e9840b1026428c40a87b300de2b8c65e80d90ab235146af8553033a2fb4a5881550176355c369885b1d4e12bc4a48518828303bc1f7812907a6102c40a81c100dd02ae09483d301de02ac2b3808711be0d045714129804e01ba077c0f500de050459391d1102a54040138c34815703d403780ab2a7a30ca055c06f2a7a02ac037842d199102ae077806f0eb24e6c09480c103320fbc0558ae117d6073c3df88150bfa35945b0839d08061fcc0bf40ab81de03040cc806f0eb24e6ca1a943f05d2468432a81af01562adc5e48147166d02ae1e980ef073a367416280ab15b5066607a8c33287e0ba46038d9d185904a60378759273603bc07a910f02a204a45538c33177250fc17480c3180e0664616412980de1d648878151072e03d486083d301de101440a812915c2073e037875927362fac3d981351abe05fc8a88cba825354f403740fb8816204c38f81bf0aaa218c40a87b3214608d439940f581f60fc407a8129125604a4077806f255e03d407d824b042104a6077806f0252009c571412981ea03ec1f883d109d103ee03781b301ea01bc95780fb16c229ec0948ea316c504a64e0806e81eb050403780f503aa27045f640f580de10040948267039e03fc0a081df03c20f8c0f28b0105de437c0ec81f101ea49420f2c1df028201bc200812907562d8a0f0cb6310c62cda0efc1cf01fe0fc40ef80c123a2204c851894122e5077e03784010252077c1d282670ab219ec44b84af0dea275c4e941dfa3a220543d990ab140a13bc85e85e4839f01bc4e083d30282073c40a81e103be44bc53d41cf839e0786571924d17d9077e0a0924d03ab01bc4b18b1481f7357407d867b24e2225a0e7d50100dd05f60ee84a302fa12ba0e0d50116c505060d7806e81df06cc037c1cf082e01bc35c83cf03be102c40a909d026a104429a802d04c219eca358575276e4ca2037c1d5083610240e786b9079e03bc0378411028215d44b388150f6649a411c8626828310240ea841b01de01bc20881cf082e1ae41e7802d27fe14d42b381d30b4628140a0406f87ce073c35c83cf082e00b41308889022610144098815102e428c3d987770ca2433493486750d7e189c03791370daa35d433c87d5096a1abc06081c11b1e1bbc86191df0ae903be0ea841b08120fb41f783f102a210442ba80ef0d8507560ea81df87da0fbc1f8815108224dfc2ba41d5839e339435c41cf839e06b42ba83f10226038c20d80531ba210220e7c1cf24ce))) (q (ReplayFast.packedGroup 6 0x4bbc3c28843053100c60188f2a8213042408684891cd9011e3428046821b3cbc084810d090e3992086cf2b0212122c0868f2f0b9e175c79a8f17048e3c9c3888f37239a3cea086cf2b023e20cc42c8f2900fe0424797810d09b20a5208fc07f050a042203fcf2702123cbc03f8f2b090e076a088c84304fd01fe03f8f2e82133cbc0848f2b046e000a084c0031e5e35040ea81f51e5233a479840579e5e3994797825b00ae04442438f2b00ff13fc0c38ece80af3cbc12d84fb2a76015c76784ff1e56121c6ed807f1e4e1c4479b80272786053c896405780ae0422088cf2f037e3cbc12d8e6d1bb600c479584831e5213ec03f81371e4e0444017410d83123a7a084c1871bb503b64518f2e80ff4cf402bc0311e561e240c1805680633cbc018825280af00c479584831e5217746a08e9f1e4e01fc02b805b1cd23c5c7b38381043e181ca32911f01da1b342bb802e80ff3cbc03f8f671d1a08844488f3680ff3c9c03f8f2f1e2e09441148891113e3cdc2ce85a70d6211042c48f330dfe1a7496d40319e5e54ec0188221029a10ec03f806f00620884a9d813b039a00c4110953b0876042479b8441036603040869219278504260c98f2e80633c9c0188f370e223cba018c1bd1e5200c479781091d9e13fc0e6953b087601fc03784ed004e4f0a084c183006301747978e9f0062022c08f81090329047e02e8e9f0062022c3c0915f04ce3cba084d53b00fe25cc0de8f29021210ec0378781216e16dc02e811f28ca13ec0d381cc823f0d741c0811e834f1ac43c0915f1e760a0c3ad81a70c19099e76784ff050507e69c58516839b54ec0de8f2900ba01fc0e68f2683b71c4c79841cd88763cbc03785b7050620cc42c82950e22134c79b81398d6204e488941bf9e721c2c79341bd887601fc20f848c834f3cbc27d84ff0dfe3b3c1c08336832b3cdc0c9c7111e4d053627f8ecf02773d9ca964139828e1ba208fd1491e2d046675384ae82174ff446c40dd96a2031630f80c501ba187c2168b2881bb02fc53e861f0aaa0f4c06e92af16d23a8c58b82ef04ce042c0cb80bb21be218c59c410b81ba1c9430f92af16d202fc53e8ea3162e0bbc2aa83d30f76231439693e30c4a1afc69182e681bb187ca9e80dd162e187c34c8b0316a20e8430f89a916d503765b48b510c3e2c0c1d09479018b009c5b540bf8366187a058c56707e20f5438f91f10216073445c88c3027e428c0df90992186068c68d80b10b6102b61fc81a6812f038c06280ad035a107404b8553049a14941ee836f225e02fc1f88813102a205c33090a30f661ddc17c82f5032a044c26a80dd0c5625c42bf90c302aa3d7c37783a11c0d037689788170eee044c200875f254e141a05fc24d01c6031429280970aa60dbc9b888150f660f740ca81371026428c1f780bf0afe430c0aa8dd2817f0314071836f049a149405680970aa64dc440a87b3296202fc1ee8195027e04ec40987ed07de097c34080ff023e04642578655058e0b0c06e92b5251e1d94315875f0f0607e41cb80851c110316062811302324a3a085c13923e5031612680c5021618b4282410b818a093428280c5021606b40a683f70ae1053608580970aa20f8439688c10fd23b540e4877911721fb412f82b50cfa05ac04f8119095e195434492290585031608580970aa2038c12683ef247a0fbc2a880c52689042e0d6810b0cc6038c33e8d4e821709341f080970aa202b408183f1225e4d1c91e9345102a189433286bf0f660bd408594b1026e02ec9cf84a08207137c239409781c6093404b8301022606b41628097035a0bd405680e3029a0dbc20e810307a6102c40688130afe428c8618d0322e6055431580d7029e076a0a6c09705ea053412683010226064c12f80e310f202ec0de4193835a03fc345850503f6147c1a08567101a169204bc24d012e038c0c98113035a0b120c9c097035a093427b80e30b520f7c25f80ad05f2180c2fb8005074222ec40987ed059e064c30a42cf8c06187c07185a901f64ad432142cb8a0a149c2d2867f0a3d0476859860e812f045404b411784ee205204bc24d015a05ac04b811d2295025e071875f0c261abc82080970636203c08b80ed07610b2627184d509ae092c27040978d36025c26b42c58c0616a427b824b0c3d0b0630f85f70c2a12fc321856702ba221446540978d36025a159c12120ed0ac60c8818f111d0abe7ee8fe7044a3ffa151cfdb04863f5a150c447109d0a6e22985fa8533114c25e429588a614ca148c45308490a262298442850b114c21e428388a6473a13fc4530965004e238801284f711bc00942798a5e004a135c4b700250996236801284c711ac009426188ee004a12dc52900250956233801284a71194009424388c6004a11ec461002508ee22f8012846f1174009423588b6004a116c4590025089622b8012843b1154009420188f6004a0ffc479002507d623a801283e317e400941218be6004a040c121010107a6082826a807345d401c41a59cee00e2087c55f0349032608785cc80c3018406441e786de2b620f2c5110fa5078e2db853083c30ca40ff41d588d2004a0b5c305049a0c2203dc4c500f6472c0b5828e839f090c27f84fd1de904861318f0d0a064212083cee9048614047f640819e0a41ac280907280a314dc285400180a235f448d80010b8a) (q (ReplayFast.packedGroup 6 0x182a09dc261046e0754705408980ae1a741388088824f40ac0f190188247184c06d90f281b303640918db3040233d2091c26103ea33e206cc0d919ed043e1f88a4c82070fb44cb40cf91f6036c30940bf800a18ea012c0250a0902f62a58d5f0a9d016602c805380a602fc3928123017a29c41db83bf0cd6025c06786a70c12059c04f804c819f02fc093810f0c4a04ec05e91a90d3a189405f8725024629c41fe83b7077e462c04b92491a2604dc05d809f232a4c2c4898258817b137c002805302061f343358097013e02f434e82591a1a12ba05ec053017e1c94091809f017a0014562821b0cd6025c3538609262a0132029c0bf00a6049c06780bd021e0014352869b0c725044160413b800a1a9409d4103817e049c3358097017a0fac1fe8747020628dc31284af095223cc304813b8d36541a093c0bd0b1e180c0878571017e00148f882090c65048e05e810f000a017c31985710c06163c905853c8207025c19340bf8cfa001400640bd8cfa02f49f7800c817b02fc00280bd021e040c2b881270d7a1a94a4541038206001431986a50405040e09d81230cd64ae40298f51012e001428291f111721fb426f84af0952040c06b80e521ce0ce401491e709ad04ee1fa8996817f02f40918097000a155408780bf0c0618541f883972986541c05d862500a613dc13e8031094228a48d841278d92037205ec005021e049c16880bc824f1aa429e854b0d4a5042087c1ad00b3048c33e8005001a155439280e7005e1aac13791b500b1041e07f81230a9e031c2828967102a1ecc93484f7102e1ddc01f80c1000a00bc29386f32296065202bc05701b638fa071c1cf020d036e06d80e31ffa093c2db80db0c0e031206dc0db024e039c2da8605021e43340fe410f8c0a049c07381b70c0a049c30385b70b66129401780050036095c2db923f116a225c183810e824f1814068410f9f863f141128fc88027004c8298e0d04a64122009c10f002608d482f410f9c2a089470e40eba74247c2071c5b30b6e181407188bd0225038e30385b70b6616d407180eb0942093405d810f1a26025c316849d0aba13dc3648fdf04ca027c6ff410f836603ae303826b01b6039a071c60704d616dc2d980db01ce038c0d681e7083a1284126849d07e202ec29285490825036e2db85b3117903666d781ff1b71025e0d980968193346ca58855318790316062905d20fa099471540c5818a41641308e12818b07540098e2480af1a5c309404d80ae3f6c7f882651bf1001606d804d01c606b4029870900be137c002832901c603fc1ae80c5019207ec332868b0b4a159c058834109ee045408940c98192123c330824b1ae20bdc08940c986360ca41fe835d26e2097c409881521461fb4402812701ae15fc25790c30caa05541c981f71e4503160028663083a147c9b8825f024e2052026c0db01ce00bc02692cd01820ff40629187229603640fe866b0f9a12bc0e280c901e903668c3842703da043c15540c587fa0314089826b0242103440c88170ef21ddc3468d8d032903161fe93df0cd6260a026d38501ce00bc09180db07a6013437786fd0dee03040628d9d0bee0fbc43184050b52205409a84f70ac20e341f380ea818b0f4c15c854b07de504429184050a5a205440b87b30eee357c38c8a0d0a9d0136073802f0246036c1e983fd14e21d5420688150f6601342b080c50a96154c6af81970a9e02ec69c40c58246039c06d802f081a20543d985610caa49a409a84f707ce194486686bf01b203140c6915701d703ac69d40d987de103440a87f70f66204c1e993ff01b214d410a819701761fd206dc13b02ae048c29e802f01b6163c0bb86fd259a180c9348a390f620ecc18683ad0fda323423982730369036e09d815702e6044c091853d01b60ed428280250369055e9f6813b024614f407387570d2643941568169118642649d9414384b607c438e413b828604ec0ab93ef06b5055e07185690a7a43944619099117e1ddc42487f91172428c365855507c206b42b8897102f2163c14384d70ace2984301924d054a0cfc1d681e1034207c46c7414381c604ec0ab875f223e0d6a09dc4df035a15c423983f7256a163c2b3832901c615a41fe835d00a629c428286fb04be049c3df81a30342035c0aa84ab05ba04ea093c3e10e3e1ecc85587e11a86346c85e91f1006e049c0a186c1038d04ee04b928f0956044c228813b014227d20d3c00507a610746c1857e832b048412d871a8327038c0734185835a039a0b0c7590ab2468c1c689d50721053e06b8732829b34fc95d413b84be21e209cc2af054608b413d8fe4825f04bc2ad850109fa3c0208fc06b00dd02de079817b016e12a207ac49b0d3a0662076c04126c9036e6ce86028117058429e4061830a1b9c88983e301b501768d784aa80b7192407a40598c6e4f8430a405780ae09840ea8df280af37dc0098fd8806b185c03085d1057e1972018cf2f0212376c0188261000500c60188f270212376c02d8f1700ba3cac2f580591d9e3cbc388870b1e6e3bec79c40319e5e06fc0848ddb0062047c0768f3100ae04246ed8f2f09063ca401a889101163cdc3c385b510b20a5426993c3004e04e208fc0ed1e62176c0848ddb1e5e0884793871104523cdc79d8f170b6a1ac4220869d0056047c33a8d08823f04240188dda821b) (ReplayFast.packedGroup 6 0xdc77e8f0d045604a414480ab1e0e20d478788830b3e1a1414d41299dfa10ec90c804d236242ec72983570b0d00de0918187087648640f185d700d2062427d8037088a0d840fb8833106e46b43ed8165040e049452340378246061c21d921902ce175c03481bb0132062427d8ebf024a04a4144888f106e02a43b880370076395c7a182971f9104a60f19037047640ba089c1250217470c14440b5816a07d408540b5816a08dc0ea904c816b044c82a40998246024c04c8187015602d428b816711a200a405984aa816b029401f80250126070c055804d01320624502811b00ea0a048d884cd06ae00a405980b5019a12bc013874902d9048e055807a823704540bc854682270894830410b81b6090c13d9048818b06240cc40ab8156031406384c528aa53b49f4811306ea062406c40c7804e00b601f80ab00b2031c2d985bd0c9e06640858d57005a03bc67f82bd009a0ada063c0c70216132c0a2896a818f02ac32990f900a6016408590b3283203bc0634119891a122c052857a822b00fc0c885468227003c0918514821f2a14924812b020604dc53a88db14ed042e01f80ab00b205d41ac8547137a064401c8029089a003c06c81c3020f010400b40c58b7602ac01f80790e622814a2491130dc6132c8ab91ab1a3a003c06c40ab81561a8403c40ab80f21894102804f015603140c386f91ae50316062810b020e01bc06c810f098a0dd2087d24503be501a085c0c528ea1a4424184a8818b066434e85c70189041e34e807881ff025c18540e781ce08dc0ea8fd681cf3f8c1128fd881cb3f947f8821d1fb5036e06d9053209608ec82d40db81b6417c116907681b70874131906a800b05cc00240d182320012065c1f9000901860308004818f042c00240b7816e001205fc161000902f60a08004814305f4002409f82f60012048c1dd0009022e3698004810b54f40024083a5960012013c027000901ee45e800480f3351400240759b0e001202fc557000901660d9800480ab1d640024053835e0012027c577000900fe2ac80048067046c0cc402f899e21da016c447091500962bc8004802f446c002400d8e8a07aa002c053009e003407380d1000a044c01280970326403c2fa81210592028474d820d005e083c7b8870f0e4e1b8c80a400f8c26036c3054005800a003c88f804f001a0344073400f805a005c01f8241044223dc2ef85ed009e0034073809721ce44c402a807900ea00c41ad832901a2013c089800d01ce025c7008fef1dee3a2c0198085001e1e0c3c287cb108607440f48082807f005c47b804f001a064c8f187ab26da28743094017802e013c00680e7013e0c4a00bc005002e00b6027800d01ce034401f802d0c25005e00b805300be0244007805880bf009402f400f804a00340c9841d001e18aa02cc025001a064c07381a706dd005e012800d01ce0164926801700f6024402fc2cb0a0a0e5c2934017801a039c926804f01a200942008113012e064c00b80cf254a16e4a1b82c880b3013c00680e701a2025c02f801701b616e4a1b805880bf009400680e700be022a048c04f0226009442e88b92146024436b85708123013c08980250d4a374203dc025001a064c073841d06de18ac2bf856702ba493408781fa80b7166c307891706f618941029398802f100400b4059809e003407380d103261354279828719e23e52029c00d0251013e00680e7022a014a01fc00d01ce027c04b8333005a00bc3548f5101964ba42c18ffd1c0208f47f7402f801a039c04b8fd4805b5084072804e804b0614006c02d005e14f4012867d000a00343658633007e031c85e8169117e230c17e86490ff24264939922d1a3500be01f80ff005e009402c867d222a0014006840d102a1ecc04882fd00b501261008fe6807f01ec88a8049004a19f4002800d22561a5401f407b8a7a009433e84d7000a003487288c3213222fc3bb80ff005e1b2c2aa872500b207840f881430e2e0024377807a8117022c2c740919eb20242024c0ff005e009433e8049000a00342aa92f30123218c2a7404981fe009402c82a503de00c49928302807f0f54012814900b1009607f81b5007e0014089802500921d7c11c803f012200fc016853c807f01243af9115000a051c07f80c7005e103440a88170f661f9c3bb803f018251ac2b080bf0c6e0ae405e8239125e153c24e80c304be488205fd11501fe00bc2068815020e1ecc934946b000a02fc30a81350472149a083c147222a00140c680ff0092031c017840d007e03042b0854702c651ac40987fd08064b140aa81ab032e09740b880bb1a76041a0cbc5610c320f2c39b84a32382274205ec1470a9602f450687b6820f044c05d80c3020e19920bbc1990b660672082ce89020a3fe20b9c0b3223504666c3854722361b4c07791910231059e266851682af0a84026c177009a0cb40028177009a501c88d404d800a059c9c5804d089e12a42558057023d013695a804c813b08040fa8df6811337ec7f982611ffd01360b3804d000a1d649c5404d82ce133401480052716132c9668157007e05dc0b98057013a4c5435184af04260224a05804c82e74b343738167099a00a400286d3016612ac28682e482cf05dc6d1817302ce06560c88179831e00a20b9cd450009059e00285770a8d055e0d98004813b184c06d8123013a)))) (q (q (ReplayFast.packedGroup 6 0xc6021809a80030884000807d007a00c202dc0590251000604d8001020900c602d8031045e08c46fd407d8136342403e8f6b09d5016e02d8030813712ac72184a880b748cc6f8402198ba014c5a083f107420e5c5c98c5107a6474440990a300f200845028c7322e6021c86180d703523042010d1d100f220543d9803f07a631b48de8d5f01762f4c2518021005a30440438c7280271234009404f813a37e40ff8ff0809b00f42f68491009100f602d80a500b200d4060804f009a00f4094818701c602564a6807880b7016401a80c104b6026c02680351ffe08ec7f2838b1dc1013e029804f020e0252027c059010a04a401a80c1009e04245cf404f80b204a4026804f00b60ac40908d6e809f013c24b820e80b7013404d818700b200d406080e300b63ffc34286832002042c801405b809a026c0c38059006a0304071805b0d0a1a0c08884ff1de6042c77841119fd23fac085c5bd003d04261e98b09253e1cca04ac04d021200f404a4109809a01640538071027102560268189012a3f247e18fcb1d66168440f8ee122223f54440874502a20a6c2e48fce812b0254084810580f6075c00b409583120254082803f28c213d427884c713a200a42dd8005104212ba082c04d1dc207240c4807900f6005c71e80bb06ae0cd457d8b8b171a47443ef91bc813701347fd405b9fce13fc777404d80b2016c082809b009904160c38489014a13ec87e818901c604142d9923f13a204540b7410581c6176c042860c81370164042848903c616dc50290f3001e030403fc18701c5016e01a80c0809b0134021c03521f900f60cc848b0562025404d8189008600f475987131d6d010e02c8035018208847e48fff11aa08c42f5810500fd00f67fd803d1f863f2c40f85f50222209201ec2210332122c01a809b05621c4c7ee8ee1042e0e7c2f3900b201e1ac43a387d1007a010c7b285c3069a3c8c02d91dc807b136401e8031174a16bc1c08291104e3bba082cf1b0b7e01ea00ecd59003a49f207ec4d10229003e2ee800e81d303a425540fb807e1c1c25440e787e2080c07d40e580b2030206dc05314f1032e0828dfe816b353425440a98a864e8c98a406d80ea027c02584390b0a160442584d08093012403640998bb2003a024c09904a6012204ccdf5048637ea036cfff1bf209547f240699542456c558406780a603f2032c0b501b5013607380e4808f004c029803b808200fc255849d00d6463c2d981a5016d00de28080c08027004c09d8013006e383c10e8e16806f004c11e8265209500d602c81870132048c09492190a36145c0b38545099600d401b803b026a223c0238fad047e178c9fd837f04da1c3c6ca906c808f0264091818700b204a490c813502ce223c01d8037006a145c265854503c6146c7d785e327f60dfc1368d950e261c44838403b8246016404c8129008a01b427d8189030e048c02c8099025248640f18035006e011c02681670a36223c05580cb015201947de8ee31f763ec42cf80670b961a1401d8289106a220c1cc829a80cb1c4c7d98ee500ca173c3a28fbe80cb0494033803b1b2e20bc4198859052a0e5c1cc893f027e1d92026ceaf0e263ac2023c18700b2026409181290a361bf42f1403b80ce044a01bc0350246061c02c8099025248640f1818909f600dc01d8f9b1d7e3bf481490370bc6049403385cb06ba042a01dc18700b20264091812902ce00dc44780a9006a145c2a2921903c6146c20f818909f6011c0938f9d1d823bfc41585e3024a019c7a2835d059a06e401d88dc808f061c02c8099024604a40b38037111e00d428b84cb0a8a146c90c80471f2e178c9fd837f04da3654386902c808f061c02c8099024604a401b80ab02ce223c01a8517099615142a0851b2432011c2f193fb04da0dfc2f484290d9a3a9413887970e1a3f42023cedf1f323e7c0338046806f00d4091818700b20264094921903c601342f18f9b1f2e090c7ce4035830e016404c8123025248640f1803700ca050401a8237048640c201ac14100ca175c03480370376061c02c8099024604a428b85412432078c0b3851b031213ec44782890156032c417803502563bfa01ac1e30e1a01a42148075016603346bc80352086011c819403583ee444c3cd830b0e8a05447408fcd174a00d47e7412b8152078c76081250eca00ec251812b1e89050603285d700d200dc0c380590132048c09485170a8248640f18167031213ec09a888f051202ac4198837235a1f6c388871302820d8416982cd04463adca818ea8828304a428b85412432078c28d8f130b82128c88980cd0f360c2c77741358246016404c8129008a01b2032c12300b20264094804500ca01b69b284aa80cb01b401b8123030e016404c81292432078c0b38189111e02ac03287131e09019605481bb0a2e150490c81e309f601941b087131d8e049416687ad0eca00ec2518f5d025703346bc406d806e061c02c8099024604a428b854102ce146c90c8045083e062475e8ef9024e01b444780ab0e1a40b42e084a3222603343cd830b1f8901b68d890bb1e7e40b411380a2806f016404c81230252061c0c4803700da40a2094c04500e21214053406d808a13ec09480a700da01c40f190bb20d61c3c8364129890a08fc781857d1d8900de09180450132061c0c484fb087601a42eb921903c6) (q (ReplayFast.packedGroup 6 0x234183810d112e36dc37f81f322f1003600c818f01e2027a002c05300b2004c0328007002a111c224896b0202193c31e80190c4a009c0028059001a2bac6ce8ac0801b01648bc86e707a61ca4462881d1362016413a80b1021d00160038015088e112c0198079000a0604056826920ae0032002c085000e005401f80330892112c0a58def211202e400286cd22ae224c1724013810a016432784a9005e12ac0328007002a0064009842b057612442f680810cf601e43a2865501ae000c312802700020844063810d020204bc34389db0306226444d88a120ae1fb4855881d22f20ea4034401980b2001c00a802700f2006425584a929ba01ac3a2867b0e9200e404f801d0c9e25ac01784cb0d76040401280170856285c1e5829d00fd007604290f12322014200cc08500b2001c00a8027088e112c2248485002e010400c872701aa008c07e4019819a25ac0198028802b016400c801510a6005c020801d00e2014c063805d014e463c8cc8d7508a1007602c804700a10056042801509520264037401580b20214013803f001e066406c849b248a027c00a850f003a132c2268a2b12d6034200cc059010a01ec03a9441009610e42c0801901b201bc04f806d01de1334227804301720c1c01d4019803200d41b3401980b201d425584a9016601ac33d8066800f02140ac8007230e01ec03a8369125e10d404a8191078600a4067898b01b1001e04280790032013c00380d7095e12ac0af867710ee50a406c8a0506cd013e2c0804f086616cc262819906ce0142003c085003201e400384af02be21dca148d171a3207d468a400780b2021400c81590136005c21a80f3013a0f0c00380cf00d6036204ec05902b2005c21a80f3125e0064013803f00ca027c6709429020226d403b809d13660f4c399840b022e2a1204dc6250936025c04f9429012a21dc8ef80f71ab212a204bc0590a8a0b54891409580b2027ca1480ef1165006602c802700ca0064080809500a60f4c04b814f010a452c25784ab216621dc2258d07211250a204bc059004e072a04ac4270b7616cc06284f480cb02540ab8059010a02541fe82110202026c5688159012e0484067825b1b7250a404f8065013a01c403b81990866047204ed17f1ab24dba032c03f095601bc4da806500d6010a04bc0590136025c568409b80b2025405f81e7017a040204bc095017e26840f3409580b2036c02c8ac307ea009c0f38095020218040ae90c315a209dc3df409580b2009c0f380ab140a2b448f888c32132346c05d807481130c741a84081810a287203ec03f123d018e042817680bf00fc2d6401588560052017c18f005d0076286801c80b7021407f405189160192027c05f25b100ce0c78032809b02140b540378a6a014200fcde10315000e0378059000612a403c80c1003e1d1401b401f80b2000c00f84a900f21a5c009842b08520304255803f013e02dc04a805310de13448ab86bb004e1d24027804d00ea02448c7828b00e6038a026c0d70e4e01341e583cd07c60b9c3998980809f38a471784fd1c35013602c828d22a6038a01bc24519e5007e254807900ae01ba001c003003e00dc04f808d19e6189411d807b015233e201bc4ab007e171c215834700e6046a00fc4a90956007c039804c803f133426584a9095600fc03780130bb216dc021804e8007016401f8cf5013e000c0f28131006e12ac254801f00de004c03980c10bb216dc02184cb009f00ac7b484a2806f387467a809f00060794711803f0a1e22943818e208007375c001804f1c46016401b8e1c809f016403c8cf5013e000c04a85e724fa04cc35b86ff0e8a12bc027805310dd013e1fe8027010a013c449807b0b6615ec87180af0775013e70e81991c3e17543868e20800733d404f80030a1a12a4026d41f00f1000e6eb8dab0a36113470e8003018e01ea001ce230006510423f8e1f0e023882001ccf5013e132c000803f0946127c27380632362375400180a31c42434470f87131c0501164d08b98802b005400884352955010e02583c08067133c04f402f807e00bc2a3402585260a9a00fce231c3a13f470a40018442007c012805b240200cc0088077089612bc0218031000200ea018c5bd081d0006012801f0442480402d8001007e00c425140438b0a10e406c94288067088400f8025007e00cc224842908560214021809702d60c2c022859321121b348ab8e6102790116015896b0ce9010e012801f04424804000805b1bcd00ee02780888067088400f802500b6000401f80851b02036404f80330946355c055845122fe1634257832f086a23248d98de680670094110801f010a360402d80011bce009400f822100b602146c0800100630a5c1194025800200fc110807b093e04140128033174a02147694025844201ec00f80790bba1a742bd401f804a12a401f82210062128c00f865f00dd007e02c803f0442009401884a30156030400b8d57010a12a4255806b1cf2061c022801f016e02040b5804c8063014c02c84a9095600c400980ed00763e82018c05300b212ac025803100de4d940358429016e463a018c085143612a2012c4ab007e08840c8818f10461894251807b009600a407980e900e601ac04280df02d601bc06085b70846038a000c221013600049008221000200c401f807b093e16cc01280f5136d) (ReplayFast.packedGroup 5 0x340314009813e130405580090ace126c04080a1087600fc0cd80a5033243c4257804b01ae02cc41888972632007c37781550a16418c0cf4003815600242b380790176189468980010082000c6548be31742154c3008d9d0136007462e862918560fe487b820b04360974176400380f2010405580090ace02ec3128d13292601fc005867b095e035c02e883126520d5c1ce80028043008405580748043452c03a806d007e005c21589b5089612140ca809f01e21342002c00500f100661f1876b248e02b403081ea800f02441594005800a00540ac8007002719ec07784af022a03e41884007800a005450281590336001c00b8013095212bc05a8077051e356427282e48027005400b8435007e355c02b88772852422406c804701260132003c15901a60334025802900ae001c255807101b206642198094800f129c08f4005807e066c02a804500d2001401694192842017c251874500dd001602a80e500420f4c07380e50ace0f4c0338069008a013c04f80050176002c33d88970952441435b8449000d002ea7e80c8800b03942b38069009e027c6d683d300ce0114000803f00ea355c31e8019000a01f45c38c1f0016004c290406981a610ac00b404f832a112c25580d70a410116070914b230e109c31280968043000401f80211742011414f812c808b32a42a98d9d0c023174641831d015a415c6cd8c2b026e1afc02787c121ad00862b380010106268405e90a3008a01a46818c23296a31f2007c00f013212a2001c0210005003e042800e8143021408c4099810a026204ec0cb0005026e0a6800280b30164050409184d6000a046c1c10005021e02c8090810302140ad407f810e000a039c591000501be02c89ea80db0214393400980b20022035c059010a4e52034d4bf0005019e9ff800280cb4274001405d80b24c1200dc0590035016e7bc800280a30164984404f8bfa000a025c05919dd01266718002808f0de40014043810a224a020c08522a900f60618002807702145bb4039810a2d2a01ac085165d00ce0428b56805f02140bf402b810a2c72012c08500b20c1a011c03d0091007604286710005004e06b80b8801b029402d803c800f00ac4b5842913a1001642d927c800701640008079000e0054002807b00ea10a4215800d122e033400980190052223c22584ab0952000c07980730e8a04344f5812f02010066019802f0a7e00aa009c18d002600bc07d91de80271acc15d8152801b01640029309007e001c00a807b085201e404884af09561d1443b8da9036100160428059000e005401380790002189400c80050e4e056c8aa8481001a134404f83bd040a))) (q (q (ReplayFast.packedGroup 3 0x2403c83732356132c6d581870901001e001800701d62d62003c00707da0e5c124400780062d349d08d1e800b003c0018053000a037413c80070066009c01d925302061b249f081370072016c0178019005500160018053140a039412d800700660f4c013803b04ee20548288967007200d410c80128007001400180790012002c00684a900ae01ac011400d8012002c01f805900ee11440138080801700fc02c84ab095e45fc008801b00e2005c0458049285200c2004ca050029000e0028027007e000c043805100f612ac2578429090a010c33d8877004a455c039808d0e1a0272001c0210936189400180970012) (ReplayFast.packedGroup 2 0x2c2c1e991bd000e1ecc40a89671662082c87b83ff1bc601f40c183bd2329001600180050002009c00480e500162c2c05283d3008a452c8c3808f12062c7c87880bb0c4a12bc21d804b1d2220c4377818b02aa00341d7840b00ca204c4268036801b18a4a3b803710aa1faa005c003000a268405e80dc8013)) (q (ReplayFast.packedGroup 1 0x9c0058b0b000a03742a98d9d1682001c05d803d163e0f8c0ec82a901122cc409b81d2800f000c002803f00120394005802701ba36745a0831d0002) (ReplayFast.packedGroup 0 0x53004e000c0008b590012002c072400180060024072803f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41010 : (runProg 6 (evenMask 217) (s41010,get4 s41010 0) p41010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h80 h92 h96 h102 h103 h104 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s41010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7668 u24 24) u108 108),(R u1 Z3 1)⟩,⟨Z954,(R Z4531 u96 96),Z954,Z954⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5504,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2664,(R (R Z6828 u24 24) u64 64),Z2664,Z2664⟩⟩,⟨⟨Z148,Z3794,(R Z7806 u104 104),Z148⟩,⟨(R Z1117 u24 24),Z4779,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1842,(R Z5659 u96 96),Z1842,Z1842⟩,⟨Z2843,(R (R Z7107 u24 24) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z354,Z4043,Z354,Z354⟩,⟨Z1246,Z5198,Z1246,Z1246⟩,⟨Z2199,Z6030,Z2199,Z2199⟩,⟨(R u60 Z3054 60),(R Z7362 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,Z4371,Z564,Z564⟩,⟨Z1406,Z5328,Z1406,Z1406⟩,⟨(R u113 Z2506 113),(R Z6498 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7565 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7692 u92 92),(R u65 Z27 65)⟩,⟨Z989,Z4567,Z989,Z989⟩,⟨(R Z1734 u38 38),(R Z5532 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2720 113),(R Z6860 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3832,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1138,Z4813,Z1138,Z1138⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5715 u96 96),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2881,(R Z7204 u92 92),Z2881,Z2881⟩⟩,⟨⟨(R Z402 u104 104),Z4228,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1292 93),Z5222,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2244,Z6182,Z2244,Z2244⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7495,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4415,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u60 Z1431 60),(R Z5371 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2525 49),Z6550,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R Z7584 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R (R Z7722 u64 64) u92 92),(R u65 Z62 65)⟩,⟨Z1019,Z4657,Z1019,Z1019⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u102 Z2772 102),Z6953,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u14 Z258 14),Z3877,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1169 u24 24),Z4836,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨(R u60 Z2947 60),(R Z7242 u92 92),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4270 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1330,Z5245,Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R Z6354 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u125 125),(R (R Z7514 u92 92) u104 104),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),Z5427,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2556 113),(R Z6643 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7622 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z7770 u104 104),(R u1 Z100 1)⟩,⟨(R u29 Z1056 29),Z4688,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u127 Z2815 127),Z7054,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z323 u39 39),Z4010,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z4864,Z1193,Z1193⟩,⟨Z2159,Z5935,Z2159,Z2159⟩,⟨Z2992,(R Z7324 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z533 u12 12),(R Z4325 u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1368,Z5273,Z1368,Z1368⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6450 u24 24) u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3317,(R (R Z7539 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z924,Z4495,Z924,Z924⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5460 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2612 113),(R Z6799 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,(R (R Z7651 u24 24) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7674 u24 24),(R u1 Z9 1)⟩,⟨Z962,(R Z4536 u96 96),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5514,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2673,(R (R Z6838 u64 64) u92 92),Z2673,Z2673⟩⟩,⟨⟨Z164,Z3814,(R Z7830 u108 108),Z164⟩,⟨Z1122,Z4786,Z1122,Z1122⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7115 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4199,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1252 u96 96),Z5204,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2212,(R Z6070 u104 104),Z2212,Z2212⟩,⟨(R u60 Z3061 60),(R Z7371 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4379 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1410 u92 92),Z5340,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2510 113),(R (R Z6507 u92 92) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R (R Z7570 u24 24) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R (R Z7698 u92 92) u108 108),(R u65 Z31 65)⟩,⟨Z997,Z4576,Z997,Z997⟩,⟨(R u102 Z1750 102),(R Z5538 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2745,(R Z6866 u108 108),Z2745,Z2745⟩⟩,⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1142,Z4819,Z1142,Z1142⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R Z5736 u96 96),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111)⟩,⟨(R Z2890 u104 104),Z7209,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4235,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,Z5228,Z1307,Z1307⟩,⟨(R u60 Z2250 60),Z6198,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3180 u64 64),(R Z7502 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4426 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1470 29),Z5398,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3418,(R Z7589 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R Z7733 u104 104),(R u65 Z67 65)⟩,⟨Z1027,Z4667,Z1027,Z1027⟩,⟨(R u103 Z1797 103),(R Z5587 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u102 Z2776 102),(R (R Z6971 u24 24) u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z276,Z3911,Z276,Z276⟩,⟨(R Z1173 u24 24),Z4843,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z5784,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R Z7272 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z495,Z4290,Z495,Z495⟩,⟨Z1343,Z5253,Z1343,Z1343⟩,⟨Z2329,(R Z6370 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3246 127),(R Z7518 u92 92),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R u93 Z1496 93),Z5433,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7775 u64 64) u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4702,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5633,Z1829,Z1829⟩,⟨Z2820,(R Z7083 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z333 103),Z4023,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1198,Z4885,Z1198,Z1198⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨(R Z2996 u124 124),(R Z7334 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4341,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1375,Z5294,Z1375,Z1375⟩,⟨Z2435,(R (R Z6462 u24 24) u104 104),Z2435,Z2435⟩,⟨Z3321,(R Z7543 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z928,Z4506,Z928,Z928⟩,⟨(R (R Z1552 u78 78) u96 96),Z5468,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2616 113),(R Z6807 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R Z7655 u24 24),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7678 u24 24),(R u65 Z19 65)⟩,⟨Z971,(R Z4545 u96 96),Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2678 u124 124),Z6842,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z172 76),Z3821,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1128,Z4794,Z1128,Z1128⟩,⟨(R (R Z1869 u104 104) u108 108),Z5694,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2867,(R Z7137 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z381 80),Z4207,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1260 29),Z5210,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2231,(R Z6122 u24 24),Z2231,Z2231⟩,⟨(R u60 Z3068 60),(R Z7380 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4395,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,Z5348,Z1415,Z1415⟩,⟨(R u113 Z2514 113),(R Z6522 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z7576 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7706 u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z1004,Z4649,Z1004,Z1004⟩,⟨Z1754,Z5546,Z1754,Z1754⟩,⟨(R Z2757 u38 38),(R Z6889 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1146,Z4824,Z1146,Z1146⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z5743 u96 96),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u113 Z2921 113),Z7221,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z5233,Z1316,Z1316⟩,⟨(R u60 Z2259 60),(R Z6246 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,(R Z7506 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z812 80),Z4431,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1476 29),Z5410,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2548,(R (R Z6603 u104 104) u108 108),Z2548,Z2548⟩,⟨Z3451,(R (R Z7605 u104 104) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7740 u64 64),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),Z4675,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨(R u102 Z2780 102),(R Z6978 u24 24),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3986,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1178,(R Z4852 u96 96),Z1178,Z1178⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨Z2964,(R Z7309 u92 92),Z2964,Z2964⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R Z1354 u92 92),(R Z5261 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6398 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7522,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z904,(R Z4471 u96 96),Z904,Z904⟩,⟨(R u29 Z1502 29),Z5439,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),(R Z6736 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,(R (R Z7640 u24 24) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7784,(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4715,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7087 u104 104),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u103 Z341 103),Z4028,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1230,Z4892,Z1230,Z1230⟩,⟨(R Z2184 u108 108),Z5990,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3003 60),(R Z7338 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4350,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1383,Z5301,Z1383,Z1383⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6471 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R Z7548 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z932,(R Z4514 u96 96),Z932,Z932⟩,⟨(R u29 Z1556 29),Z5489,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2643 60),(R (R Z6818 u24 24) u92 92),(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3540,(R (R (R Z7660 u24 24) u104 104) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7688 u92 92),(R u65 Z23 65)⟩,⟨Z984,Z4561,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2688 49),Z6850,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3826,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1134,Z4806,Z1134,Z1134⟩,⟨(R u102 Z1968 102),(R Z5710 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2873,(R Z7162 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z387 80),Z4215,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1278,Z5216,Z1278,Z1278⟩,⟨(R (R Z2238 u108 108) u111 111),Z6146,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7490 u92 92),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4403,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u60 Z1422 60),(R Z5366 u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2519 113),(R Z6538 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,(R (R Z7580 u92 92) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R (R Z7715 u92 92) u108 108),(R u1 Z41 1)⟩,⟨(R Z1014 u24 24),Z4653,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1762,Z5567,Z1762,Z1762⟩,⟨(R u102 Z2768 102),(R Z6947 u24 24),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z244 u101 101),Z3873,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1161,Z4831,Z1161,Z1161⟩,⟨Z2050,Z5769,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R Z7235 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4258,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1323,Z5240,Z1323,Z1323⟩,⟨(R u45 Z2300 45),(R Z6266 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3202,(R Z7510 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5421,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),(R Z6630 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R Z7611 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R (R Z7747 u64 64) u104 104),(R u1 Z90 1)⟩,⟨(R Z1040 u92 92),Z4680,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1821,(R Z5603 u96 96),Z1821,Z1821⟩,⟨Z2794,(R Z6989 u92 92),Z2794,Z2794⟩⟩,⟨⟨Z308,Z4003,Z308,Z308⟩,⟨Z1184,(R Z4857 u96 96),Z1184,Z1184⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨Z2982,Z7318,Z2982,Z2982⟩⟩,⟨⟨Z525,Z4314,Z525,Z525⟩,⟨Z1358,(R Z5266 u96 96),Z1358,Z1358⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6414,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u127 Z3293 127),(R Z7531 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z920,Z4487,Z920,Z920⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5454 u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R (R Z7644 u24 24) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R (R Z7800 u104 104) u108 108),(R u65 Z128 65)⟩,⟨Z1102,(R Z4773 u96 96),Z1102,Z1102⟩,⟨Z1837,Z5648,Z1837,Z1837⟩,⟨(R u127 Z2831 127),Z7093,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u103 Z345 103),Z4033,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1237,Z5194,Z1237,Z1237⟩,⟨(R Z2188 u108 108),Z6006,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3042 127),(R Z7344 u92 92),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨Z1401,Z5313,Z1401,Z1401⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z6486 u24 24),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,⟨Z3335,Z7553,Z3335,Z3335⟩⟩,⟨⟨Z941,(R Z4526 u96 96),Z941,Z941⟩,⟨(R u93 Z1590 93),Z5495,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2648 60),(R (R Z6822 u24 24) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3566,(R (R Z7664 u24 24) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R (R Z7669 u24 24) u108 108),(R u1 Z4 1)⟩,⟨Z955,(R Z4533 u96 96),Z955,Z955⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5509,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2666,(R (R Z6831 u92 92) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z160,Z3799,(R Z7820 u108 108),Z160⟩,⟨(R Z1118 u24 24),Z4780,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,(R Z5661 u96 96),Z1847,Z1847⟩,⟨Z2846,(R (R Z7110 u24 24) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z357,Z4190,Z357,Z357⟩,⟨(R Z1248 u96 96),Z5201,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2209,(R Z6054 u24 24),Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z7363 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4375,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1407 u92 92),(R Z5329 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2507 113),(R Z6499 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7567 u24 24) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7693 u92 92),(R u65 Z28 65)⟩,⟨Z991,Z4568,Z991,Z991⟩,⟨(R Z1735 u38 38),(R Z5535 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z6861 u104 104),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z186,Z3841,Z186,Z186⟩,⟨Z1139,Z4814,Z1139,Z1139⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z5732 u96 96),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2884,Z7206,Z2884,Z2884⟩⟩,⟨⟨Z406,Z4231,Z406,Z406⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2245 60),(R Z6186 u24 24),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7499,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4422,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1434 u12 12),Z5375,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2526 49),(R Z6570 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R Z7585 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7724 u92 92),(R u65 Z64 65)⟩,⟨Z1021,Z4659,Z1021,Z1021⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨Z2773,Z6957,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z261 14),Z3878,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1170 u24 24),(R Z4838 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2084 45),Z5777,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2950 60),(R (R Z7247 u64 64) u92 92),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4271 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1333,(R Z5247 u96 96),Z1333,Z1333⟩,⟨(R u109 Z2317 109),(R Z6358 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3209 u125 125),(R (R Z7515 u92 92) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),Z5429,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),(R Z6647 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R Z7633 u24 24) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7772 u104 104),(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z4693,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,Z5613,Z1826,Z1826⟩,⟨(R u103 Z2816 103),(R Z7056 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z329,Z4011,Z329,Z329⟩,⟨Z1195,Z4866,Z1195,Z1195⟩,⟨Z2161,Z5954,Z2161,Z2161⟩,⟨(R Z2993 u124 124),(R Z7325 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4326 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨(R u45 Z2383 45),(R (R Z6451 u24 24) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R Z7540 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z925,Z4496,Z925,Z925⟩,⟨(R u93 Z1531 93),(R Z5462 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3525,(R (R Z7652 u24 24) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z7675 u24 24),(R u1 Z11 1)⟩,⟨Z967,(R Z4537 u96 96),Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5515,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2675 u124 124),Z6839,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z165 u12 12),Z3817,Z7840,(R Z165 u12 12)⟩,⟨Z1124,(R Z4788 u96 96),Z1124,Z1124⟩,⟨(R (R Z1865 u104 104) u108 108),Z5688,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7117 u24 24) u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4202,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1253 u96 96),Z5206,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u60 Z3062 60),(R Z7375 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4382,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1411 u92 92),(R Z5341 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2511 113),(R Z6510 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R (R Z7571 u24 24) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7699 u92 92),(R u65 Z34 65)⟩,⟨Z998,Z4582,Z998,Z998⟩,⟨(R u102 Z1751 102),(R Z5540 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2747,(R (R Z6868 u64 64) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,Z4820,Z1143,Z1143⟩,⟨(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R Z5738 u96 96),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111)⟩,⟨(R Z2891 u104 104),(R Z7215 u24 24),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5229,Z1309,Z1309⟩,⟨Z2253,Z6210,Z2253,Z2253⟩,⟨(R Z3181 u64 64),(R Z7503 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4427 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1472 29),Z5403,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2530 49),Z6582,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3422,(R Z7597 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7734 u108 108),(R u65 Z68 65)⟩,⟨Z1028,Z4668,Z1028,Z1028⟩,⟨(R u103 Z1798 103),Z5591,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u102 Z2777 102),(R (R Z6974 u24 24) u104 104),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3923,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1174,Z4844,Z1174,Z1174⟩,⟨(R u109 Z2121 109),Z5838,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),(R Z7275 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4293,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1350,Z5254,Z1350,Z1350⟩,⟨(R u45 Z2330 45),(R Z6374 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3255 127),(R Z7519 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R (R u93 Z1499 93) u125 125),Z5436,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2578 49),Z6662,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,(R (R Z7637 u24 24) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7776 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4703,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5634,Z1830,Z1830⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7084 u92 92),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u103 Z335 103),Z4025,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1199,Z4887,Z1199,Z1199⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨Z2997,(R (R Z7335 u24 24) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z542 76),Z4346,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1380,Z5296,Z1380,Z1380⟩,⟨(R Z2456 u64 64),(R (R Z6466 u24 24) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3323,(R Z7544 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z929,Z4507,Z929,Z929⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u113 Z2617 113),(R Z6811 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R Z7656 u24 24),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7681 u24 24) u64 64),(R u65 Z20 65)⟩,⟨Z979,(R Z4546 u96 96),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2679 u124 124),(R Z6847 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u76 Z175 76),Z3823,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1131,Z4799,Z1131,Z1131⟩,⟨(R (R Z1870 u104 104) u108 108),Z5696,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2868,(R (R Z7145 u104 104) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z382,(R Z4210 u96 96),Z382,Z382⟩,⟨(R u29 Z1261 29),(R Z5211 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2235,(R Z6126 u92 92),Z2235,Z2235⟩,⟨(R u60 Z3072 60),Z7385,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4397,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u60 Z1417 60),Z5350,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2515 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R (R Z7577 u24 24) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z7709 u92 92) u104 104),(R u1 Z38 1)⟩,⟨Z1005,Z4650,Z1005,Z1005⟩,⟨(R u102 Z1755 102),Z5547,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2762,Z6903,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z4826,Z1147,Z1147⟩,⟨Z2047,(R Z5745 u96 96),Z2047,Z2047⟩,⟨(R u113 Z2927 113),(R (R Z7227 u24 24) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4247,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R Z2264 u12 12),(R Z6250 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3196,(R Z7507 u24 24),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4442,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1477 29),Z5418,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R Z6606 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R Z7606 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3721,(R (R Z7741 u104 104) u108 108),Z87⟩,⟨(R Z1037 u92 92),Z4676,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1818,(R Z5598 u96 96),Z1818,Z1818⟩,⟨Z2782,(R Z6979 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R u102 Z292 102),Z3990,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1179,(R Z4853 u96 96),Z1179,Z1179⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨Z2965,(R Z7312 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),Z4298,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u92 92),(R Z5262 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6402 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7523 u104 104),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z906,Z4475,Z906,Z906⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5441,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2589 49),(R Z6752 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3498,(R (R Z7641 u24 24) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7785,(R u65 Z125 65)⟩,⟨Z1091,Z4770,Z1091,Z1091⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R u127 Z2828 127),(R Z7088 u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u103 Z342 103),Z4030,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,Z4894,Z1231,Z1231⟩,⟨(R Z2185 u108 108),Z5994,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3009 60),(R Z7339 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4351,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6474 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(R Z7550 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z933,(R Z4515 u96 96),Z933,Z933⟩,⟨(R u29 Z1564 29),Z5490,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2645 60),(R Z6819 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3542,(R (R Z7661 u24 24) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z7689 u92 92) u104 104),(R u65 Z24 65)⟩,⟨Z985,Z4562,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2693 49),Z6853,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3827,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1135,Z4807,Z1135,Z1135⟩,⟨(R u102 Z1969 102),(R Z5711 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,(R Z7181 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u80 Z390 80),Z4216,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1281 93),Z5217,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6150,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7491,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨Z1424,(R Z5367 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2521 113),(R Z6542 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,(R (R Z7581 u92 92) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R (R Z7716 u92 92) u108 108),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),Z4654,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨Z2769,(R Z6948 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1164,Z4832,Z1164,Z1164⟩,⟨(R (R Z2051 u38 38) u39 39),Z5770,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u113 Z2939 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4262,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3205 u125 125),(R (R Z7511 u24 24) u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5424,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R Z6631 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7612 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7748 u108 108),(R u1 Z91 1)⟩,⟨(R Z1041 u92 92),Z4685,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1822,(R Z5604 u96 96),Z1822,Z1822⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6991 u64 64) u92 92),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z314,(R Z4006 u96 96),Z314,Z314⟩,⟨Z1186,Z4861,Z1186,Z1186⟩,⟨Z2152,Z5858,Z2152,Z2152⟩,⟨Z2989,(R Z7319 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z528,Z4317,Z528,Z528⟩,⟨(R Z1359 u92 92),Z5270,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6422 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 Z3298 127),(R Z7532 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z921,Z4490,Z921,Z921⟩,⟨(R u29 Z1507 29),(R Z5457 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2603 113),(R Z6794 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R (R Z7645 u24 24) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R (R Z7801 u104 104) u108 108),(R u65 Z129 65)⟩,⟨Z1105,Z4774,Z1105,Z1105⟩,⟨Z1838,(R Z5653 u96 96),Z1838,Z1838⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7094 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u103 Z346 103),Z4034,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1239,Z5195,Z1239,Z1239⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u127 Z3043 127),(R (R Z7345 u92 92) u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨Z1402,Z5314,Z1402,Z1402⟩,⟨(R u49 Z2490 49),(R Z6487 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z7554,Z3337,Z3337⟩⟩,⟨⟨Z942,(R Z4527 u96 96),Z942,Z942⟩,⟨(R u93 Z1591 93),Z5497,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2651,(R Z6823 u24 24),Z2651,Z2651⟩,⟨Z3570,(R (R Z7665 u24 24) u104 104),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z7671 u24 24) u108 108),(R u1 Z5 1)⟩,⟨Z959,(R Z4534 u96 96),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5510 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2667,(R (R Z6832 u92 92) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z162 u12 12),Z3810,(R Z7821 u108 108),(R Z162 u12 12)⟩,⟨(R Z1119 u24 24),Z4782,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨Z2852,(R (R Z7111 u24 24) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z360,Z4194,Z360,Z360⟩,⟨(R Z1249 u96 96),Z5202,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2210,(R Z6055 u24 24),Z2210,Z2210⟩,⟨(R u60 Z3056 60),Z7364,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4377 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1408 u92 92),Z5335,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z6502 u92 92) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R Z7568 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7694 u92 92),(R u65 Z29 65)⟩,⟨Z992,Z4571,Z992,Z992⟩,⟨Z1736,(R Z5536 u96 96),Z1736,Z1736⟩,⟨Z2734,(R (R Z6862 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z187 76),Z3854,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1140,(R Z4815 u96 96),Z1140,Z1140⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5733 u96 96),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2887 u104 104),(R Z7207 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4232,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R Z5224 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,(R Z6187 u24 24),Z2247,Z2247⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z750 u13 13),Z4423,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1468 29),Z5376,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2527 49),(R Z6574 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3415,(R Z7586 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7730 u92 92),(R u65 Z65 65)⟩,⟨Z1022,Z4660,Z1022,Z1022⟩,⟨(R Z1791 u39 39),Z5577,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u102 Z2774 102),(R Z6958 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u14 Z264 14),Z3879,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1171 u24 24),Z4839,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),Z5779,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R Z7258 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z488 76),Z4274,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3242 127),(R Z7516 u92 92),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5431,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2558 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R (R Z7634 u24 24) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R Z7773 u104 104),(R u1 Z102 1)⟩,⟨Z1065,Z4695,Z1065,Z1065⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R u127 Z2818 127),(R Z7060 u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u103 Z330 103),Z4012,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1196,Z4883,Z1196,Z1196⟩,⟨Z2170,Z5958,Z2170,Z2170⟩,⟨(R Z2994 u124 124),Z7326,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4330,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R u45 Z2386 45),(R Z6454 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R Z7541 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z926,Z4498,Z926,Z926⟩,⟨(R u93 Z1533 93),Z5466,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2614 113),(R Z6805 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3527,(R (R Z7653 u24 24) u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7676 u24 24),(R u1 Z16 1)⟩,⟨Z969,(R Z4538 u96 96),Z969,Z969⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5516,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2676 u124 124),(R Z6840 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z166 u12 12),Z3818,(R Z7841 u64 64),(R Z166 u12 12)⟩,⟨Z1125,Z4792,Z1125,Z1125⟩,⟨(R (R Z1866 u104 104) u108 108),Z5691,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7120 u92 92) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4203,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z2229,Z6082,Z2229,Z2229⟩,⟨(R u60 Z3066 60),(R Z7377 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4384,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,Z5345,Z1412,Z1412⟩,⟨(R u113 Z2512 113),(R Z6514 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z7572 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7702 u92 92),Z35⟩,⟨Z999,Z4583,Z999,Z999⟩,⟨Z1752,Z5544,Z1752,Z1752⟩,⟨Z2749,(R Z6873 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,Z4821,Z1144,Z1144⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5739 u96 96),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R Z2892 u104 104),(R Z7219 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,Z5230,Z1310,Z1310⟩,⟨(R u60 Z2254 60),Z6238,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3182 u64 64),(R (R Z7504 u24 24) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4429,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1473 29),Z5406,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2531 49),(R Z6599 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3424,(R Z7598 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7735,(R u65 Z69 65)⟩,⟨Z1031,Z4673,Z1031,Z1031⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2778,(R (R Z6975 u24 24) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u102 Z283 102),Z3982,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1175,Z4847,Z1175,Z1175⟩,⟨(R u109 Z2122 109),Z5839,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),Z7307,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4294,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1351,Z5256,Z1351,Z1351⟩,⟨(R u45 Z2332 45),Z6378,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7520 u92 92),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z900,(R Z4469 u96 96),Z900,Z900⟩,⟨Z1500,Z5437,Z1500,Z1500⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,(R (R Z7638 u24 24) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7779 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4704,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u127 Z2822 127),Z7085,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u103 Z336 103),Z4026,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z4889,Z1200,Z1200⟩,⟨Z2182,(R Z5982 u24 24),Z2182,Z2182⟩,⟨(R Z2998 u124 124),(R (R Z7336 u24 24) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4347,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1381,Z5298,Z1381,Z1381⟩,⟨(R Z2457 u16 16),(R (R Z6467 u24 24) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3325,(R (R Z7545 u64 64) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z930,Z4508,Z930,Z930⟩,⟨(R u29 Z1554 29),Z5471,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩,⟨Z3536,(R Z7658 u24 24),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R Z7686 u24 24) u64 64),(R u65 Z21 65)⟩,⟨Z980,(R Z4547 u96 96),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2680 u124 124),(R Z6848 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u76 Z176 76),Z3824,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1132,Z4800,Z1132,Z1132⟩,⟨(R (R Z1894 u38 38) u39 39),Z5698,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2870,(R Z7146 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u80 Z384 80),(R Z4211 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1266 29),Z5212,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6138 u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7386,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4399,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1418,Z5353,Z1418,Z1418⟩,⟨(R u113 Z2517 113),(R (R Z6531 u64 64) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R Z7578 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7710 u92 92) u104 104),(R u1 Z39 1)⟩,⟨Z1009,Z4651,Z1009,Z1009⟩,⟨(R u102 Z1756 102),Z5549,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2763 102),Z6918,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R Z4827 u96 96),Z1148,Z1148⟩,⟨Z2048,(R Z5748 u96 96),Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R (R Z7230 u24 24) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4248,Z455,Z455⟩,⟨Z1321,(R Z5236 u96 96),Z1321,Z1321⟩,⟨(R u45 Z2297 45),(R Z6251 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3197,(R Z7508 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4443,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5419,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2550 113),(R Z6610 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7609 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7742 u104 104),Z88⟩,⟨Z1038,Z4677,Z1038,Z1038⟩,⟨Z1819,(R Z5601 u96 96),Z1819,Z1819⟩,⟨Z2787,(R (R Z6981 u24 24) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z294 u78 78),Z3998,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1180,(R Z4854 u96 96),Z1180,Z1180⟩,⟨Z2140,Z5848,Z2140,Z2140⟩,⟨Z2978,(R Z7313 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨(R Z1356 u92 92),(R Z5263 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6406 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7524 u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨(R u29 Z1504 29),(R Z5443 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2590 49),(R Z6756 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7791,(R u65 Z126 65)⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨Z1835,Z5643,Z1835,Z1835⟩,⟨(R u103 Z2829 103),Z7089,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z343,Z4031,Z343,Z343⟩,⟨Z1233,Z4896,Z1233,Z1233⟩,⟨(R Z2186 u108 108),(R Z5998 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3037 127),(R Z7341 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4352,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6478 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3331,(R (R Z7551 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z934,(R Z4516 u96 96),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5492,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2646 60),(R Z6820 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3560,(R (R Z7662 u24 24) u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7690 u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z986,Z4563,Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z6856 u104 104) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z3829,Z183,Z183⟩,⟨Z1136,Z4808,Z1136,Z1136⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z5712 u96 96),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2877,Z7202,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z393 80),Z4226,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1286 93),Z5218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2241 u111 111),Z6170,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7493 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4405,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u60 Z1426 60),(R Z5368 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2522,(R Z6543 u108 108),Z2522,Z2522⟩,⟨Z3395,(R Z7582 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7720 u92 92),(R u1 Z44 1)⟩,⟨Z1016,Z4655,Z1016,Z1016⟩,⟨(R Z1786 u39 39),Z5570,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u102 Z2770 102),(R Z6951 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u14 Z249 14),Z3875,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1165,Z4833,Z1165,Z1165⟩,⟨(R (R Z2052 u38 38) u39 39),Z5772,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z2942 u125 125),(R Z7239 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z476 14),Z4266,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨(R u45 Z2304 45),Z6274,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3206 u125 125),(R Z7512 u92 92),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4447,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),Z5425,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R Z6634 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7613 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7753 u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1823,(R Z5606 u96 96),Z1823,Z1823⟩,⟨(R Z2810 u39 39),(R (R Z7015 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z317,(R Z4007 u96 96),Z317,Z317⟩,⟨Z1190,Z4862,Z1190,Z1190⟩,⟨Z2157,Z5864,Z2157,Z2157⟩,⟨Z2990,(R Z7320 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6426,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3304,Z7533,Z3304,Z3304⟩⟩,⟨⟨Z922,Z4491,Z922,Z922⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5458 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2604 113),(R Z6795 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R Z7646 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u65 Z130 65)⟩,⟨Z1114,Z4777,Z1114,Z1114⟩,⟨Z1839,(R Z5656 u96 96),Z1839,Z1839⟩,⟨Z2840,(R Z7095 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z347,Z4035,Z347,Z347⟩,⟨Z1240,Z5196,Z1240,Z1240⟩,⟨Z2197,Z6022,Z2197,Z2197⟩,⟨(R u127 Z3044 127),(R (R Z7346 u92 92) u108 108),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z555,Z4369,Z555,Z555⟩,⟨Z1403,(R Z5316 u96 96),Z1403,Z1403⟩,⟨(R u49 Z2494 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩,⟨⟨Z944,(R Z4529 u96 96),Z944,Z944⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5499,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2660,(R Z6825 u24 24),Z2660,Z2660⟩,⟨Z3572,(R (R (R Z7666 u24 24) u64 64) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u1 Z7 1)⟩,⟨Z960,(R Z4535 u96 96),Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),Z5511,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2670,(R Z6833 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R Z163 u12 12),Z3811,(R (R Z7822 u64 64) u108 108),(R Z163 u12 12)⟩,⟨(R Z1121 u24 24),Z4785,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨(R Z2861 u64 64),(R Z7112 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z366,Z4198,Z366,Z366⟩,⟨(R Z1251 u96 96),Z5203,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2211,(R Z6058 u92 92),Z2211,Z2211⟩,⟨(R u60 Z3060 60),(R (R Z7370 u104 104) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4378 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1409 u92 92),Z5338,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2509 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,(R Z7569 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7697 u92 92) u104 104),(R u65 Z30 65)⟩,⟨Z993,Z4572,Z993,Z993⟩,⟨(R u102 Z1749 102),(R Z5537 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2736,(R Z6863 u108 108),Z2736,Z2736⟩⟩,⟨⟨Z190,Z3858,Z190,Z190⟩,⟨Z1141,Z4816,Z1141,Z1141⟩,⟨(R u103 Z2022 103),(R Z5734 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2889 u104 104),(R Z7208 u108 108),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4233,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z5225,Z1304,Z1304⟩,⟨(R u60 Z2248 60),(R Z6190 u92 92),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3179 u64 64),(R (R Z7501 u24 24) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4425 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1469 29),Z5377,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),(R Z6575 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R (R Z7587 u64 64) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R Z7731 u64 64) u92 92),(R u65 Z66 65)⟩,⟨Z1025,Z4666,Z1025,Z1025⟩,⟨(R u103 Z1796 103),Z5579,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2775,(R Z6959 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1172 u24 24),Z4842,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z5781,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2957 60),Z7259,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4286,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1342,Z5252,Z1342,Z1342⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z6366,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨(R u127 Z3244 127),(R Z7517 u92 92),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4454,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5432 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2575,(R (R Z6651 u64 64) u108 108),Z2575,Z2575⟩,⟨Z3467,(R (R (R Z7635 u24 24) u92 92) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7774 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4701,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5632,Z1828,Z1828⟩,⟨(R u103 Z2819 103),Z7082,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,⟨Z1197,Z4884,Z1197,Z1197⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R Z2995 u124 124),(R (R Z7332 u24 24) u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4332,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1374,Z5293,Z1374,Z1374⟩,⟨(R u45 Z2395 45),(R Z6458 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R Z7542 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z927,Z4499,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5467,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2615 113),(R Z6806 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R Z7654 u24 24),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z7677 u24 24) u64 64),(R u1 Z18 1)⟩,⟨Z970,(R Z4539 u96 96),Z970,Z970⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5517,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2677,(R Z6841 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z167 u12 12),Z3820,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1127,Z4793,Z1127,Z1127⟩,⟨(R Z1868 u108 108),Z5693,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7127 u64 64) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z380,Z4206,Z380,Z380⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u60 Z3067 60),(R Z7378 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4393,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z5347,Z1414,Z1414⟩,⟨(R u113 Z2513 113),(R Z6518 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R Z7575 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u1 Z36 1)⟩,⟨Z1003,Z4584,Z1003,Z1003⟩,⟨Z1753,Z5545,Z1753,Z1753⟩,⟨(R Z2755 u38 38),Z6881,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1145,Z4822,Z1145,Z1145⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R Z5741 u96 96),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111)⟩,⟨Z2916,(R Z7220 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z446 65),Z4239,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5231,Z1315,Z1315⟩,⟨(R u60 Z2256 60),Z6242,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3183,(R (R Z7505 u24 24) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4430,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1474 29),Z5408,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),(R (R Z6602 u104 104) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7738,(R u65 Z70 65)⟩,⟨Z1034,Z4674,Z1034,Z1034⟩,⟨(R u103 Z1809 103),Z5594,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2779 102),(R Z6976 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3983,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1177,(R Z4849 u96 96),Z1177,Z1177⟩,⟨(R u109 Z2128 109),Z5841,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),(R Z7308 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4295,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1353,(R Z5258 u96 96),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6382,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7521 u64 64) u92 92),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z901,(R Z4470 u96 96),Z901,Z901⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2587 49),(R Z6719 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3495,(R (R Z7639 u24 24) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R (R Z7781 u64 64) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R u103 Z2823 103),Z7086,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z340,Z4027,Z340,Z340⟩,⟨Z1228,Z4890,Z1228,Z1228⟩,⟨(R Z2183 u108 108),(R Z5986 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R Z7337 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z544 76),Z4349,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1382,Z5299,Z1382,Z1382⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6470 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(R Z7546 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z931,(R Z4513 u96 96),Z931,Z931⟩,⟨(R u29 Z1555 29),Z5488,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2640,(R Z6817 u64 64),Z2640,Z2640⟩,⟨Z3538,(R (R Z7659 u24 24) u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R Z7687 u24 24) u64 64),(R u65 Z22 65)⟩,⟨Z983,(R Z4548 u96 96),Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6849 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3825,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1133,(R Z4802 u96 96),Z1133,Z1133⟩,⟨(R u102 Z1967 102),Z5700,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,(R Z7150 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z385,Z4214,Z385,Z385⟩,⟨(R u29 Z1267 29),Z5215,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6142 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7489 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4402,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u60 Z1420 60),Z5358,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2518 113),Z6534,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R Z7579 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7712 u92 92) u108 108),(R u1 Z40 1)⟩,⟨(R Z1011 u24 24),Z4652,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u102 Z1757 102),Z5566,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2764,Z6946,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z4828,Z1160,Z1160⟩,⟨Z2049,Z5768,Z2049,Z2049⟩,⟨(R u113 Z2933 113),(R Z7232 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z6254,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3199,(R Z7509 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨(R u93 Z1484 93),(R Z5420 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R Z6618 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R Z7610 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z7745 u104 104),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),Z4679,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1820,(R Z5602 u96 96),Z1820,Z1820⟩,⟨Z2791,(R (R Z6985 u92 92) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1181,(R Z4855 u96 96),Z1181,Z1181⟩,⟨Z2150,Z5853,Z2150,Z2150⟩,⟨Z2979,Z7314,Z2979,Z2979⟩⟩,⟨⟨Z524,Z4313,Z524,Z524⟩,⟨(R Z1357 u92 92),(R Z5264 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3292 127),Z7525,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z908,Z4486,Z908,Z908⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2591 49),(R Z6771 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,(R Z7643 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7797 u104 104) u108 108),(R u65 Z127 65)⟩,⟨Z1101,Z4772,Z1101,Z1101⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7092,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u103 Z344 103),Z4032,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1234,Z4899,Z1234,Z1234⟩,⟨Z2187,(R Z6002 u108 108),Z2187,Z2187⟩,⟨(R u127 Z3038 127),(R (R Z7342 u24 24) u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u76 Z548 76),Z4361,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1400,Z5308,Z1400,Z1400⟩,⟨(R u80 Z2477 80),(R Z6482 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3333,Z7552,Z3333,Z3333⟩⟩,⟨⟨Z936,(R Z4525 u96 96),Z936,Z936⟩,⟨(R u29 Z1567 29),Z5494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2647,(R (R Z6821 u24 24) u104 104),Z2647,Z2647⟩,⟨Z3564,(R (R Z7663 u24 24) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7691 u92 92),(R u65 Z26 65)⟩,⟨Z988,Z4564,Z988,Z988⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R Z6857 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3830,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1137,Z4811,Z1137,Z1137⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z5713 u96 96),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2879,(R Z7203 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z396 80),Z4227,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z6178,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7494 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4414,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u60 Z1428 60),(R Z5369 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,(R Z7583 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7721 u92 92),(R u1 Z45 1)⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R Z6952 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z255 14),Z3876,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1167,Z4834,Z1167,Z1167⟩,⟨(R (R Z2053 u38 38) u39 39),Z5774,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2946,(R (R Z7241 u92 92) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z477 14),(R Z4269 u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1329,Z5243,Z1329,Z1329⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6350,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3207 u125 125),(R Z7513 u92 92),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4449,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),(R Z6639 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7619,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R (R Z7769 u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5610,Z1824,Z1824⟩,⟨(R (R Z2812 u39 39) u63 63),Z7039,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R Z322 u39 39),Z4009,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1191,Z4863,Z1191,Z1191⟩,⟨Z2158,(R Z5927 u108 108),Z2158,Z2158⟩,⟨Z2991,(R Z7321 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z532,Z4322,Z532,Z532⟩,⟨Z1362,Z5272,Z1362,Z1362⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7536,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z923,Z4492,Z923,Z923⟩,⟨(R u29 Z1509 29),(R Z5459 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2605 113),(R Z6798 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R Z7649 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7805 u104 104),Z141⟩,⟨(R Z1116 u24 24),Z4778,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,(R Z5658 u96 96),Z1840,Z1840⟩,⟨Z2841,(R Z7106 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,⟨Z1243,(R Z5197 u96 96),Z1243,Z1243⟩,⟨Z2198,(R Z6026 u64 64),Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z7347 u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1404,Z5322,Z1404,Z1404⟩,⟨(R u49 Z2505 49),(R Z6494 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R Z7556 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z953,(R Z4530 u96 96),Z953,Z953⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2661,(R Z6826 u24 24),Z2661,Z2661⟩,⟨Z3574,(R (R Z7667 u24 24) u108 108),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41010 ok41010)
