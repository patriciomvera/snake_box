import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 1153035864956862502) (lf 57349)) (node (lf 1044931881915941000) (lf 1135024766928781398) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747592) (lf 9150539919346505515054) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773485231) (lf 1071946881670430756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1188989884648439812) (lf 3383707) (lf 1153051260938453072) (lf 1188989884648439812)) (node (lf 3691421747) (lf 819754091852234782) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 900819988549009462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511255) (lf 1071964473856475204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3422740499) (lf 1116985077504344104) (lf 3422740499) (lf 3422740499)) (node (lf 499755) (lf 810740296198815784) (lf 499755) (lf 499755)) (node (lf 6510338129) (lf 9150548947436481200212) (lf 6510338129) (lf 6510338129)) (node (lf 2072701) (lf 7231871349203642138632) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1144021519950659638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 819749696624312364) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 85221546852364) (lf 16040911015) (lf 16040911015)) (node (lf 3326231) (lf 140747420925972) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3318163) (lf 140750643134532) (lf 1335443)) (node (lf 11068532857727317475340) (lf 136347495825475) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1495254455284170764) (lf 819754092523339828) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7986913395) (lf 1130537658029604902) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885804043) (lf 100066497314846) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337380) (lf 1116992771199516702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 1135007169977909302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672215) (lf 140750776918086) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087049461892) (lf 1144008874291871788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 92366493450280) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1135024762163953750) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 936823494652919816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724216359) (lf 136350381572160) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 9298059827641410191404) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108807751488355205487591464) (lf 1130531059349127182) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 140750776483896) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 819747494782369822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 900818887963639860) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 130853696135278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1215988393071165446) (lf 7516741662) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 65424633159703) (lf 1135017065582231582) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 117655261069376) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957162926262) (lf 1071986464089030764) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145171) (lf 819754092724666420) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 963862685677174824) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 1130484879457419272) (lf 7315693637) (lf 7315693637)) (node (lf 17249042680) (lf 1153030365385375752) (lf 17249042680) (lf 17249042680))) (node (node (lf 8486285992611741450374) (lf 1117002666804314179) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1144008871808598060) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261412394) (lf 1130531059751780372) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424565) (lf 1098968476816965668) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3211639) (lf 9076689904751377694788) (lf 2617434119)) (node (lf 131403519221903) (lf 94564442800158) (lf 131403519221903) (lf 131403519221903)) (node (lf 7852433491) (lf 1116991671688364084) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028021) (lf 138004279394360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1712271) (lf 810740296400142376) (lf 1712271) (lf 1712271)) (node (lf 9076653868811560468630) (lf 139646433230878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9150539933640156676168) (lf 2056403) (lf 2056403)) (node (lf 141303956300009) (lf 7305541231908302716936) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288081174635470862) (lf 900827140072210486) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292335) (lf 7379481350381815316524) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 1098955282677432332) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786378424328) (lf 1135023662652096547) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5436416009) (lf 9150404811357684154414) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 1130533258909286422) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473729) (lf 1153055656032239652) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 107763951239224) (lf 155655)) (node (lf 7181033515) (lf 10939662432) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 963865985285799982) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 96768164585510) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188989886728839172) (lf 3506559) (lf 9076897092324469669996) (lf 1188989886728839172)) (node (lf 12148170899) (lf 963869282075574302) (lf 12148170899) (lf 12148170899)) (node (lf 7986667543) (lf 954863183003811894) (lf 7986667543) (lf 7986667543)) (node (lf 69826975260759) (lf 1130538759554515012) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3556941843) (lf 783720904101576748) (lf 3556941843) (lf 3556941843)) (node (lf 417835) (lf 810740299420041256) (lf 417835) (lf 417835)) (node (lf 827459) (lf 1117009263874277460) (lf 827459) (lf 827459)) (node (lf 141304224719069) (lf 8707610875103090622472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125905692598437) (lf 116553870237760) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778691653) (lf 900814488306450476) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 1130517865075179532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 7305658333195195957270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 140750777352262) (lf 1409359877)) (node (lf 130303739125925) (lf 139646433361987) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 9297978767246163886132) (lf 16040681671) (lf 16040681671)) (node (lf 16443662515) (lf 11812167736) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 4496818206) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 116553870213150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167561) (lf 109957605818432) (lf 5839167561) (lf 5839167561)) (node (lf 136905775308983) (lf 1130533262801600592) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327047) (lf 95668450885678) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056363) (lf 7822320299542938452008) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 139646433362016) (lf 1990891) (lf 1990891)) (node (lf 141304358756543) (lf 140746615619592) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88859811084653856798556166) (lf 138551552344128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 954857686519414828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608430249) (lf 1130534357884059662) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260711) (lf 882802294994272292) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 140751447654456) (lf 11074183301)) (node (lf 61026049810447) (lf 92365419511838) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 9371846808334429126708) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389300) (lf 138005085290612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 136352529055774) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 116555749425182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007711) (lf 7516979264) (lf 1007711) (lf 1007711)) (node (lf 8121147509) (lf 1108015261108060268) (lf 8121147509) (lf 8121147509))) (node (node (lf 1237129) (lf 963877534721294388) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 9371909852132142661672) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 747682759421771784) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 9076861008551869251592) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 1144024264971190339) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 9298276000423524368428) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 1130534358286712852) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 8707745998485074772004) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 3342711) (lf 1153049061109858372) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1144008871808172062) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 9372062981116543303732) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 138004682096696) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026907785) (lf 92363473551400) (lf 14026907785) (lf 14026907785)) (node (lf 35737953558569) (lf 1135043453861691422) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 9150548940839411433544) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200477940) (lf 1153003977105915912) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 352291) (lf 100062001020963) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 783720900679024684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 1130534357481406472) (lf 7986864231) (lf 7986864231)) (node (lf 3293449) (lf 1153035863212032012) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 963865983540789294) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 140754333909014) (lf 130307833233580) (lf 130307833233580)) (node (lf 3178821) (lf 1098975077242667046) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 129754184122424) (lf 1106053)) (node (lf 15772000427) (lf 136347495694403) (lf 15772000427) (lf 15772000427)) (node (lf 7315480589) (lf 95665028595758) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946257) (lf 1130511269750145062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11342520453) (lf 94568939094046) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 1135006070465789982) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 963870383332311094) (lf 118211661586583) (lf 118211661586583)) (node (lf 113039213253971786519593046) (lf 1044943975603830854) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 5704687637) (lf 94568939257900) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 819747497601056808) (lf 1548467) (lf 1548467)) (node (lf 843811) (lf 1135023662652325972) (lf 843811) (lf 843811)) (node (lf 9445872513900345131228) (lf 891809492369981448) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 117660831105088) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 94565516705836) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 1130533258238197772) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 140747555143702) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 140753327489132) (lf 2483134469)) (node (lf 130304812916909) (lf 1135043458626453624) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040648847) (lf 963869282075672628) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 108863463579718) (lf 2007157) (lf 2007157))) (node (node (lf 106501) (lf 116553870237726) (lf 106501) (lf 106501)) (node (lf 1098981675319459988) (lf 136347495432222) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120885321) (lf 1144024264971190336) (lf 8120885321) (lf 8120885321)) (node (lf 140204310323415) (lf 1062977065811017832) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044238822162438) (lf 95663954444323) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9150485872852442087464) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 1135043453861691504) (lf 1990819) (lf 1990819)) (node (lf 9445881521099197104318) (lf 9002893888271801679880) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005338443943) (lf 954873077803057219) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 963864884700430380) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 1130494775867523092) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326251) (lf 1062946280089419812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3457393) (lf 140753326932024) (lf 1105927)) (node (lf 11142328850567594852390) (lf 1144006672784883742) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7718232147) (lf 963869282746941492) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028083) (lf 17181311131) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 139648916504606) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 117654187327518) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 136347495825472) (lf 1810635) (lf 1810635)) (node (lf 8121147449) (lf 1108016360619688046) (lf 8121147449) (lf 8121147449))) (node (node (lf 1269899) (lf 98966986162228) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 1144006672785342504) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 85221278416904) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 738667308461096972) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999399) (lf 116554675683363) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 810743596881182766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194667) (lf 96767426347030) (lf 7584194667) (lf 7584194667)) (node (lf 3359035) (lf 8560226089090658467876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1153055658179723332) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 900815587817930782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 100062001102902) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 17180876856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1450121) (lf 954855490918711336) (lf 1450121) (lf 1450121)) (node (lf 66524816023605) (lf 7822194198753371848744) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523620447) (lf 1117002666804641864) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 7231862342004387381256) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 100063074869302) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 7379508371979579588652) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 140747891343368) (lf 7986798631) (lf 7986798631)) (node (lf 3244303) (lf 140747018272782) (lf 3244303) (lf 3244303))) (node (node (lf 128104984289445) (lf 117655261069347) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1135002771931004974) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 90170355810340) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 936839987327336486) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 891820490170613828) (lf 1335431)) (node (lf 1417261) (lf 139646433230883) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 1116988373153480750) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792662171752) (lf 1130531060959739942) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1646729) (lf 95662008287262) (lf 1646729) (lf 1646729)) (node (lf 31339638464533) (lf 954863182198259742) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1116992771199860790) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672243) (lf 1071965573368102982) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147925125) (lf 107213927219244) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 900812289283194920) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1117010363385905238) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1098975075229401096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 13087014976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 7822320301741961707564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 96767426281486) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 9076861016248450646038) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 1062957271447273528) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1144052852273938499) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 1135006070465888308) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727329415221) (lf 127555161251944) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 94567463469188) (lf 6442737694) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424767508519) (lf 963880277192015902) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967241) (lf 1117009263874179136) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968363734) (lf 1130537662458789992) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429642899) (lf 95668451278894) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 954855486422417448) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1130480481410842632) (lf 7852597349) (lf 7852597349)) (node (lf 141304291885304) (lf 8560181037701221892104) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 100617059360903) (lf 109964249792584) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 9371909854331165917228) (lf 15503777927) (lf 15503777927)) (node (lf 9150634525732254580904) (lf 137998641856532) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359023) (lf 891802890870915108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 97318524510351) (lf 94562295316510) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 98963563479092) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 138001863180344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171593) (lf 783718697226534947) (lf 1171593) (lf 1171593)) (node (lf 1107989974220161190) (lf 1144031961552699422) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1144050653250650176) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 140753863925876) (lf 8121032761) (lf 8121032761))) (node (node (lf 19059408916) (lf 1144013272338382900) (lf 19059408916) (lf 19059408916)) (node (lf 8523341879) (lf 9372062974519473537064) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 891797947497889800) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 7674593209172499939340) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 116559172206676) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028805) (lf 7822239238048180518958) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930605) (lf 1130512368188047382) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 1153051260267364422) (lf 13356032135)) (node (lf 11879702697) (lf 95665028186142) (lf 11879702697) (lf 11879702697)) (node (lf 990909030104334484) (lf 1144014369366474806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 1044942876092203076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 936845489046913160) (lf 92365419733032) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 11511308769138242404392) (lf 7822203205952626606120) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8523603999) (lf 9372062992111659581512) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 8707601867903835865096) (lf 2072827) (lf 2072827))) (node (node (lf 24741763391493) (lf 1116999922186387510) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 738675560435449868) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 7674584206371291693076) (lf 3326229) (lf 3326229))) (node (node (lf 1044931881915957412) (lf 1117010363385823267) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 9298059828740921819182) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324271) (lf 936838890701586468) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 1153049059096592422) (lf 90117)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 9298113871936450363438) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943791) (lf 1098968477287219236) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205152082650513412) (lf 3408255) (lf 1153055658985029712) (lf 9740205152082650513412)) (node (lf 7717953587) (lf 98960341893150) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 9150485880549023481910) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 1130534361507938372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 7379508369780556333096) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 9298122900026426048596) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756220) (lf 7305658325498614562824) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274414894044026257412) (lf 109955995164736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 819749697698054188) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 137998104985612) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 9076861015148939018260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 936857585956028486) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 138546787516483) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730823) (lf 7379517383576880857140) (lf 16040730823) (lf 16040730823)) (node (lf 7986896947) (lf 1130538757541249062) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 100060054863902) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1135007169977434142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 1144014369366868022) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672183) (lf 140754334302278) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 1144008871808360492) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 1116985074618204200) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1144031961552912470) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 1044909887320424456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 30239724199943) (lf 136347495456832) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027664485213765386246) (lf 9371846803936382615596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205353373736) (lf 1062934733740933134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 8707610890496253411364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 1044949469739221048) (lf 10000375941)) (node (lf 1433647) (lf 92363272028190) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 900818889037381684) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 138004682637422) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1215997189164187654) (lf 13087146014) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93694038668630720082395158) (lf 1144024264971190302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272712) (lf 1117010363385823296) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372058511608756486326) (lf 1130534364192292972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 98966985769012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1024061) (lf 963862686750916648) (lf 1024061) (lf 1024061)) (node (lf 7315693605) (lf 698140414741495816) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8707800026287440527368) (lf 3162371) (lf 3162371))) (node (node (lf 8486322021408760414342) (lf 1117002671837872200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1116987273641852972) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1062934734143586324) (lf 16040960235) (lf 16040960235)) (node (lf 3522869) (lf 140748494667812) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1153030369411907652) (lf 4764917767)) (node (lf 105015105872015) (lf 94565516541982) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433477) (lf 1135006070466281524) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 129752774836280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14027202703) (lf 819747502097350696) (lf 14027202703) (lf 14027202703)) (node (lf 35737953558581) (lf 136347495825438) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 9298113886230101524552) (lf 1728667) (lf 1728667)) (node (lf 141303956283625) (lf 7674476113383164837896) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 7822203208151649861676) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 1062934733338279944) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 140746884055052) (lf 3178761) (lf 3178761))) (node (node (lf 97318121824421) (lf 1135023662652096579) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 9371765740242601426990) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 1130534358420930582) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 96768163774502) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3539285) (lf 108863462883384) (lf 548871)) (node (lf 90068884478223274941366282) (lf 7516979267) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 9150548926545760272430) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 138000521805862) (lf 17114718383) (lf 17114718383))) (node (node (lf 1122439) (lf 3539327) (lf 1153055660864077932) (lf 1122439)) (node (lf 16308936883) (lf 98962489376798) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 954863184077553718) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 140750642700356) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5704425491) (lf 810742501865848876) (lf 5704425491) (lf 5704425491)) (node (lf 1007667) (lf 9297969753449839362088) (lf 1007667) (lf 1007667)) (node (lf 827427) (lf 1135023662652194900) (lf 827427) (lf 827427)) (node (lf 141304224653533) (lf 1153012773199069192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517145063557) (lf 116561319460928) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704818693) (lf 954857684640202796) (lf 5704818693) (lf 5704818693)) (node (lf 1908841) (lf 1044920335097200652) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 96767090032662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 140751448440912) (lf 2483101701)) (node (lf 130303739125901) (lf 139651063988336) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 9371765743541136310324) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 16845766712) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005387) (lf 13086752798) (lf 3020005387) (lf 3020005387)) (node (lf 1098981675319574676) (lf 117653516058654) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120885333) (lf 109958679560256) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421719) (lf 1130534362313244752) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836371463) (lf 900815587817930787) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 7896107275837910876200) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1135043453861691488) (lf 1925315) (lf 1925315)) (node (lf 9445881521099734106334) (lf 7305793433487435923464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120682653817520134) (lf 139648916504640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 9150539918246993887276) (lf 14430052551) (lf 14430052551)) (node (lf 136904835899593) (lf 1130537656418992142) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 891809494249029668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 140753058463800) (lf 13221666949)) (node (lf 34637770711055) (lf 92366493253662) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712329) (lf 954862083492184116) (lf 1712329) (lf 1712329)) (node (lf 112434676557187077582258228) (lf 135251742646390) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1171591) (lf 138546786885662) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407757334) (lf 1117009263874179102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558312547588390986) (lf 136347495694400) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 66528440393785) (lf 1108015258960576620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1220745) (lf 98962489376803) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 92366493712424) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1130494775062216712) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 1153051256106614792) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 9372062976718496792620) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1130537656821645332) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 1153029267752779812) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 810743593928343582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308434414017740820) (lf 900819985864589366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461493) (lf 134150821412920) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1450125) (lf 900812295390167080) (lf 1450125) (lf 1450125)) (node (lf 66524816023607) (lf 1144050653250650142) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353237) (lf 9298122893429356281928) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437736) (lf 6125057697579801018376) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 417827) (lf 100062001127478) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9297942734051098345516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 1130537656016338952) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 9076861010750892507148) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289447) (lf 117654187327523) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 95663954591790) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817644) (lf 747687708499165220) (lf 138554371817644) (lf 138554371817644)) (node (lf 3195205) (lf 1107982276497424422) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 130853695766584) (lf 1335429)) (node (lf 11745452171) (lf 138546787385379) (lf 11745452171) (lf 11745452171)) (node (lf 7315529797) (lf 1116988373153349678) (lf 7315529797) (lf 7315529797)) (node (lf 62129856913489) (lf 1130512369261789222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11342520453) (lf 94562496643102) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 1144013269854748702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 9150548930943806783542) (lf 135804653068487) (lf 135804653068487)) (node (lf 113039213253971786519593014) (lf 1130531063107223622) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10182981059645083369476) (lf 94564442800163) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 819747498674798632) (lf 1548459) (lf 1548459)) (node (lf 942147) (lf 1144030862041284692) (lf 942147) (lf 942147)) (node (lf 9445872513900345131196) (lf 936845488643768328) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692565637) (lf 6442975267) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 1116987273641459756) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642281) (lf 1130537656284774412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 7674728322658879438870) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 140753864360052) (lf 4630618117)) (node (lf 130304007577741) (lf 1144050653250650179) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845455) (lf 98962489475124) (lf 16040845455) (lf 16040845455)) (node (lf 66528306159701) (lf 138001998282822) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 368653) (lf 116561319460894) (lf 368653) (lf 368653)) (node (lf 1499191) (lf 138546787123230) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 963886874261880896) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323383) (lf 1130533264412213352) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044239291965446) (lf 95668451147822) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 9298059825442386935848) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 1144050653250650224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 9076680864566774104072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100616656707719) (lf 954873085252239432) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 963864885774172204) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 96767426330644) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375405) (lf 1098975077108449316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 140753461166136) (lf 1006706695)) (node (lf 11142328842320922066958) (lf 783720896249823262) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 963869283820683316) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 17181311099) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9597722761) (lf 139646432993310) (lf 9597722761) (lf 9597722761)) (node (lf 135802505322663) (lf 117655261069342) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 138546787516480) (lf 2056413) (lf 2056413)) (node (lf 8121131113) (lf 1130538762373087342) (lf 8121131113) (lf 8121131113))) (node (node (lf 4093812749) (lf 107214464221236) (lf 4093812749) (lf 4093812749)) (node (lf 8523358271) (lf 1134999473396514856) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 137997836550152) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7674584201973245181964) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 116554675683395) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416069) (lf 810743597954924590) (lf 5436416069) (lf 5436416069)) (node (lf 8389501035) (lf 138000521674774) (lf 8389501035) (lf 8389501035)) (node (lf 3391803) (lf 8707800041680603316260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 954858784151683102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 100063074844726) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 891820486613844036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1712265) (lf 954870334661230632) (lf 1712265) (lf 1712265)) (node (lf 66524279119913) (lf 774711501327269928) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338079) (lf 1135017065582559304) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 7305649318299359805448) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 107214598438966) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 7822230229749414133804) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 140746616168456) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1153035863346249742) (lf 3178773) (lf 3178773))) (node (node (lf 128104447385737) (lf 117658683834454) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 1144009971319963694) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856929839) (lf 137999715598372) (lf 62129856929839) (lf 62129856929839)) (node (lf 3162439) (lf 1044926379994841126) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 936856486444400708) (lf 1597575)) (node (lf 59926403915789) (lf 139648916504672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254455284219972) (lf 1135002771931398190) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1657386792662171728) (lf 1062940781927301158) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13490266249) (lf 98966985670686) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864357) (lf 963870381587218462) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1135007169977778230) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775538391) (lf 1130534361642156102) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295408773) (lf 94568939651116) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 954855485616947240) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1135024762163822678) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 140749300629512) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 7516717091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 900814489917128748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 85221681070094) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 792724804888477732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 1071964470836232248) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1144052856904466556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 1144013269854847028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867093) (lf 138004279984232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 10939531294) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 109957605818398) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900407449786155080) (lf 1135023662652096576) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957968363702) (lf 1130538761970434152) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159239) (lf 1116988373152940067) (lf 12282159239) (lf 12282159239)) (node (lf 499765) (lf 954855487496159272) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 698136016694919176) (lf 7047258181) (lf 7047258181)) (node (lf 141304291885304) (lf 8707754990291166740488) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127005875364007) (lf 109962102440008) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 94565516967980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 1130511268542185492) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457327) (lf 936838887815708708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 97318524477583) (lf 900814488306286622) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1116991671688233012) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 138001997414456) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11879440521) (lf 783718705078321192) (lf 11879440521) (lf 11879440521)) (node (lf 1107989974220161174) (lf 7516979230) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 1144052852273938496) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 140754334679156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 19059408908) (lf 1144013269854871604) (lf 19059408908) (lf 19059408908)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 8560036924712169029644) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999369) (lf 116561319690324) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899512329) (lf 7896026214343152943150) (lf 4899512329) (lf 4899512329)) (node (lf 7584194605) (lf 1130517865746268182) (lf 7584194605) (lf 7584194605)) (node (lf 3375425) (lf 1153035864822644772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 1153055658313941062) (lf 7305658333200028598407)) (node (lf 11879686313) (lf 1116988373152940062) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364884) (lf 7822320307239519846454) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 1130531062973005892) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1204243) (lf 92366493253667) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242388008) (lf 783718700582027304) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827031) (lf 9372081006510169096264) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 1153011673687425032) (lf 2089211) (lf 2089211))) (node (node (lf 29139809902597) (lf 1135007172595253302) (lf 29139809902597) (lf 29139809902597)) (node (lf 680003) (lf 819749694476828716) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1130494775330652172) (lf 15638257831) (lf 15638257831)) (node (lf 3162391) (lf 8707601874500905631764) (lf 3162391) (lf 3162391))) (node (node (lf 8560081976655523119240) (lf 1117010363385823299) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747652) (lf 7896161322331974303790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438291503) (lf 1130517866685792292) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293511) (lf 1153029267886997542) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 9076861025044543668262) (lf 155653)) (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 9371900848231422787630) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1130537657895387172) (lf 17114718439) (lf 17114718439))) (node (node (lf 9740205152082650513412) (lf 3441023) (lf 9076861061328427384936) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 900818886352863262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667591) (lf 9298059833138968330294) (lf 7986667591) (lf 7986667591)) (node (lf 66528440279095) (lf 1130537660042870852) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 7822230227550390878248) (lf 516139) (lf 516139)) (node (lf 843877) (lf 9371909876321398472788) (lf 843877) (lf 843877)) (node (lf 1711436586065690684) (lf 7674593206973476683784) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413531813) (lf 109964249595968) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1130511268005314572) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 7674584207470803320854) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1044943977013116998) (lf 1089541)) (node (lf 11068532865973856010252) (lf 138551552344176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027382927) (lf 819754094670823476) (lf 14027382927) (lf 14027382927)) (node (lf 111830139851395719213236274) (lf 140748629434406) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476787339) (lf 107214597963806) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1144014369366392862) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 954873077803057216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440087) (lf 1130531063778312272) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30238650327059) (lf 810743601377476654) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 1134999473396121640) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 136347495825504) (lf 1892547) (lf 1892547)) (node (lf 141304358953199) (lf 1062924286098341896) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 56628540203047) (lf 138549404860480) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 7896161321232462676012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 1130533258372415502) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 1062963868517138488) (lf 11074117765)) (node (lf 25841409253391) (lf 954855485616750622) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 9150485879449511854132) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 134152231018612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222795) (lf 136350381572126) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 963886874261880862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956256328) (lf 1135024762163740736) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2039929) (lf 1099008061853302892) (lf 2039929) (lf 2039929))) (node (node (lf 1237141) (lf 98960543318068) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 9150548923247225389096) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1130485978969063432) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 1153035862943596552) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 1135017065582231619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1135001672419770412) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1130533258775068692) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 131404458746023) (lf 1116987273641295902) (lf 131404458746023) (lf 131404458746023)) (node (lf 5704818709) (lf 1144013269855240244) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 138004547862584) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1155209) (lf 92363272028195) (lf 1155209) (lf 1155209)) (node (lf 31339772813353) (lf 138546787516446) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 963880277863219272) (lf 2056395) (lf 2056395)) (node (lf 1153058410315284712) (lf 6124994647185017716744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 303139) (lf 963870381587324982) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 7895990184446622285868) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 1130533257969762312) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 8707745985290935238668) (lf 3211529) (lf 3211529))) (node (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028745) (lf 900815587818078254) (lf 7047028745) (lf 7047028745)) (node (lf 138554371817700) (lf 1130537656955863062) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522881) (lf 1044931881714122790) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 114361021104184) (lf 548883)) (node (lf 11745468587) (lf 13087146080) (lf 11745468587) (lf 11745468587)) (node (lf 7315529803) (lf 9298122879135705120814) (lf 7315529803) (lf 7315529803)) (node (lf 1144045712696983726) (lf 91269867438118) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11342520455) (lf 92369915805726) (lf 1153056760375722092) (lf 11342520455)) (node (lf 12282388627) (lf 98963563118622) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 9298113876334496874550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162423) (lf 140754334285892) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3556941829) (lf 819749701120606252) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751533025017898) (lf 9371756729744811786280) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 942183) (lf 1144030862041153620) (lf 942183) (lf 942183)) (node (lf 141304224522429) (lf 96766150508552) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229469349) (lf 117653516058659) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 963864884029161516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1130531059214909452) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 1107982275423682582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 140753059053672) (lf 4630585349)) (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681615) (lf 900818886352961588) (lf 16040681615) (lf 16040681615)) (node (lf 16309182643) (lf 107763951951940) (lf 16309182643) (lf 16309182643))) (node (node (lf 106507) (lf 109955995164702) (lf 106507) (lf 106507)) (node (lf 1098977826827436180) (lf 6442975262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510272585) (lf 1117002666804314176) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421687) (lf 1130537660848177232) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 954858784151683107) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 900812290893873192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 1144050653250650208) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106302) (lf 7674728314962298044424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059377319) (lf 139646432993344) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 9298113870836938735660) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 1130485979774369812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 936845490522816548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 1099008059235991608) (lf 13221798021)) (node (lf 61026049777679) (lf 1116985074618007582) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 954862084565925940) (lf 5839167571) (lf 5839167571)) (node (lf 112434528969722038816768052) (lf 135251742384246) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1433743) (lf 138546787147806) (lf 1433743) (lf 1433743)) (node (lf 100617327796375) (lf 1135023662652096542) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 138546787385408) (lf 1827037) (lf 1827037)) (node (lf 8121147497) (lf 1130538762238869612) (lf 8121147497) (lf 8121147497))) (node (node (lf 10067542152) (lf 98962489499700) (lf 10067542152) (lf 10067542152)) (node (lf 4362592311) (lf 1116985074618466344) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 96767426232328) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 1153055654153191432) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 963886874261880899) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 9372080991117006307372) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 1130538756333289492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 7674737337554715590692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 9076861041537218084932) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 819750793317302302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 954863182198341686) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 138005084799032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1712269) (lf 900827139132686376) (lf 1712269) (lf 1712269)) (node (lf 66524279136297) (lf 1144052852273938462) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 109958679756872) (lf 1826911) (lf 1826911)) (node (lf 140754200477928) (lf 792723703497785352) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1351843) (lf 107214598307894) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 9371729710346070769708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1107970729612066824) (lf 7449927719) (lf 7449927719)) (node (lf 3162383) (lf 1153051256375050252) (lf 3162383) (lf 3162383))) (node (node (lf 128104447402121) (lf 117654187327555) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 95665028333614) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 96768030367780) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3260741) (lf 140749300875302) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 135251742343224) (lf 1597573)) (node (lf 15772016811) (lf 138546787385411) (lf 15772016811) (lf 15772016811)) (node (lf 5436383245) (lf 1135002771931267118) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 1130517866820010022) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13490004101) (lf 95660598911006) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 100059853537310) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9371909859828724056118) (lf 122609976533143) (lf 122609976533143)) (node (lf 113039213253971786519461942) (lf 1062958374113345606) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 12147925139) (lf 94568939520044) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 9297978760649094119464) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 9372081013107238862932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 1044931879700856840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6641602578041397330052) (lf 10939531328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 1135001672419377196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 1130485979371716622) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 1153029266813255702) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 891820483057057848) (lf 2483200005)) (node (lf 130303739076749) (lf 1144050657881211000) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 98963563216948) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 66528306159669) (lf 114361021718608) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11610988683) (lf 117653516083230) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 139646432968734) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 116554675683392) (lf 8120967253) (lf 8120967253)) (node (lf 140204310192311) (lf 1071984265065775208) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279781031942) (lf 95663954616366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532541) (lf 9371846801737359360040) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1144052852273938544) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 1153029265873731592) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 127005875314855) (lf 963880284506996808) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909063) (lf 9150548925446248644652) (lf 15503909063) (lf 15503909063)) (node (lf 1117020816129425576) (lf 138000521658388) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391789) (lf 140749300858916) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1108019656671526968) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 810742494416699422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 9150548929844295155764) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 17181925552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171597) (lf 139651063988254) (lf 1171597) (lf 1171597)) (node (lf 135801968320663) (lf 1117010363385823262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 139646433361984) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 140754334629998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 156134677839884) (lf 1116991674574110772) (lf 156134677839884) (lf 156134677839884)) (node (lf 4228309039) (lf 1144006672785473576) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 882790748243132424) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 8707601870102859120652) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 116561319559252) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 819750793988456494) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194661) (lf 137998776074262) (lf 7584194661) (lf 7584194661)) (node (lf 3473723) (lf 8781587017975575740452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 1153035867104346182) (lf 11208417415)) (node (lf 97318524526761) (lf 963865983540641822) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704470204565) (lf 1116992771199598646) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 1130512371275055172) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14027202697) (lf 963877533915988008) (lf 14027202697) (lf 14027202697)) (node (lf 66524816023593) (lf 774711502401011752) (lf 66524816023593) (lf 66524816023593)) (node (lf 8523604055) (lf 1144024264971518024) (lf 8523604055) (lf 8523604055)) (node (lf 1007731) (lf 7674584199774221926408) (lf 1007731) (lf 1007731))) (node (node (lf 1351717) (lf 1116992771199516707) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 810742497369554988) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130481581190922252) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 9076861011850404134926) (lf 3195157) (lf 3195157))) (node (node (lf 128104984289417) (lf 117655261069379) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 900815590502498350) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897071) (lf 882795697320525860) (lf 62129856897071) (lf 62129856897071)) (node (lf 3211591) (lf 1062940778772758566) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1044942877501489220) (lf 1204363)) (node (lf 11068316684945203691532) (lf 139646433230915) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1495254455284219916) (lf 1144009971320356910) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1657386792662138960) (lf 1130533259983028262) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13490266249) (lf 98960543219742) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864341) (lf 100062001020958) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1144014369366736950) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538359) (lf 1130537660177088582) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295670933) (lf 1116987273641295907) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 963862685005905960) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1144031961552781398) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529086) (lf 882780298319167496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 10939662400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 900814490990870572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 1130511268139532302) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 747687701855387684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 1098986069003108408) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 783718697226534942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 7822320306140008218676) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727597867061) (lf 129754184507500) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603750411) (lf 6442999838) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 109958679560222) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634376) (lf 1144030862041055296) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968232630) (lf 140753058619496) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429642887) (lf 1135002771930857507) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 9298113868637915480104) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 1130481580922486792) (lf 7047258149) (lf 7047258149)) (node (lf 17249059068) (lf 9002902895471056437256) (lf 17249059068) (lf 17249059068))) (node (node (lf 6715398561535624495238) (lf 109964249923656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 1116987273641721900) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 1130512368053829652) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3277107) (lf 1044925280483213348) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 131403519221927) (lf 954857684640038942) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309182611) (lf 1135006070466150452) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028069) (lf 138002668585016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026924169) (lf 810740295393411107) (lf 14026924169) (lf 14026924169)) (node (lf 1107986125593821334) (lf 136347495694366) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 7896161336625625464904) (lf 1826971) (lf 1826971)) (node (lf 141303956300021) (lf 140753998143606) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1288063580368977934) (lf 100066497396790) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341871) (lf 6715398563727063498796) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 1130517864806744072) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1044931879969292300) (lf 3514795) (lf 3514795))) (node (node (lf 10920724715757726105608) (lf 1117009263874179139) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259970569) (lf 819750796135940142) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501029) (lf 1130531059885998102) (lf 8389501029) (lf 8389501029)) (node (lf 3408193) (lf 9076861023945032040484) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1153049061915164752) (lf 1122313)) (node (lf 97318457409704) (lf 1135002771930857502) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098995421161226388) (lf 7896107283534492270646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 1062957274601717828) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 92369916395560) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 9371729708147047514152) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 963886874932985940) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 792724803009429512) (lf 2056435) (lf 2056435))) (node (node (lf 55528894308389) (lf 1135007169977540662) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 96767426265100) (lf 16577847527) (lf 16577847527)) (node (lf 3211543) (lf 747678905762365460) (lf 3211543) (lf 3211543))) (node (node (lf 1044928033423917192) (lf 1117010368419266646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 936859236700815496) (lf 954858784957300782) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143666995246) (lf 1044925283906158628) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342663) (lf 1153030367398641702) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 1153051258119880742) (lf 548869)) (node (lf 3020251147) (lf 7516979235) (lf 3020251147) (lf 3020251147)) (node (lf 876619) (lf 963865984212058158) (lf 876619) (lf 876619)) (node (lf 140203773452463) (lf 140748495216676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1188989886728839174) (lf 3473791) (lf 9076870070726705397868) (lf 1188989886728839174)) (node (lf 12282405043) (lf 954862082686615582) (lf 12282405043) (lf 12282405043)) (node (lf 5839052823) (lf 9371846809433940754486) (lf 5839052823) (lf 5839052823)) (node (lf 66528440148023) (lf 1107993268728021060) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 1220629) (lf 1220629)) (node (lf 1007679) (lf 810740298346299432) (lf 1007679) (lf 1007679)) (node (lf 942181) (lf 116555749523540) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 8560036922513145774088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119098552453) (lf 116553870213155) (lf 95119098552453) (lf 95119098552453)) (node (lf 5704851525) (lf 9297978762848117375020) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 1130512367516958732) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 792724803948953622) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3440993) (lf 1062958375522631750) (lf 872488965)) (node (lf 130304007577771) (lf 139646433361955) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730767) (lf 819754095744565300) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 11812429880) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 10939269150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 109955995140126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272597) (lf 963880277192015936) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 1062963871671484496) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47830836371475) (lf 819750793317302307) (lf 47830836371475) (lf 47830836371475)) (node (lf 1400987) (lf 1144006672785080360) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 138546787516512) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 1098953083654176776) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88858040197222780681601030) (lf 138546787147840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 954857685445673004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 1071941932995690510) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 96768029556772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 1098992666072973368) (lf 13221601413)) (node (lf 61026049810471) (lf 963862685005709342) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096337) (lf 9298059832039456702516) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389332) (lf 134152230756468) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171595) (lf 136347495456798) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 116554675683358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1144031961552699456) (lf 778315) (lf 778315)) (node (lf 66528440393833) (lf 1130537662727225452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659209) (lf 963869282075697204) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 9298122875837170237480) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 738675560167014408) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 1153049057083326472) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1144008871808729132) (lf 5436416071) (lf 5436416071)) (node (lf 15906726059) (lf 1071941933398343700) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 7674728330355460833316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 1153035866970128452) (lf 9597689991)) (node (lf 131403384938639) (lf 1135001672419213342) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 9298276004821570879540) (lf 7852433429) (lf 7852433429)) (node (lf 136905641074869) (lf 130852286480440) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11879424137) (lf 92369916002344) (lf 11879424137) (lf 11879424137)) (node (lf 66524279136309) (lf 139646433361950) (lf 66524279136309) (lf 66524279136309)) (node (lf 1663131) (lf 963880278936961096) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284712) (lf 7305586267904576503816) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 319523) (lf 963877534855512118) (lf 319523) (lf 319523)) (node (lf 139650796011694) (lf 783720899605282860) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 8781587004781436207116) (lf 3260681) (lf 3260681))) (node (node (lf 128104447402149) (lf 1144030862041055299) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 954858784151830574) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 1130538756467507222) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3547567) (lf 1062946280223637542) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 127555160834104) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 136347495694371) (lf 11611234443) (lf 11611234443)) (node (lf 5436432397) (lf 9371909855430677545006) (lf 5436432397) (lf 5436432397)) (node (lf 62129856946281) (lf 137999849816102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1122437) (lf 92363473354782) (lf 1122437) (lf 1122437)) (node (lf 16308953267) (lf 1116991671687872542) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 963870382258569270) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704425477) (lf 94562295316515) (lf 5704425477) (lf 5704425477)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 843843) (lf 1117009263874408532) (lf 843843) (lf 843843)) (node (lf 139104664527069) (lf 882802293115224072) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499013) (lf 117653516083264) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 94564442964012) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 1062934733606715404) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359007) (lf 140749300744214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1108015262517346412) (lf 1409392645)) (node (lf 130304007577765) (lf 1135043453861691459) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845511) (lf 954862082686713908) (lf 16040845511) (lf 16040845511)) (node (lf 9224480056519836713138) (lf 138001864065092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020005381) (lf 109964249595934) (lf 3020005381) (lf 3020005381)) (node (lf 9002857884217955877012) (lf 7516717086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967255) (lf 1135017065582231616) (lf 8120967255) (lf 8120967255)) (node (lf 135805995245751) (lf 1130538760359821392) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832446984199) (lf 963865983540641827) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548349) (lf 900812291967615016) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1144052852273938528) (lf 1990851) (lf 1990851)) (node (lf 9445881521099733975230) (lf 8560172030501967134728) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96218610196615) (lf 139651063988288) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 9371900847131911159852) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 1130493676355878932) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457321) (lf 1044931881579905060) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 1108015258624950328) (lf 7231862348606289805445)) (node (lf 11142112669538808283150) (lf 1134999473395925022) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7718215763) (lf 9150539922645040398388) (lf 7718215763) (lf 7718215763)) (node (lf 112434676557187076642734132) (lf 138005219508342) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 138551552344094) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1144030862041055262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 139646433230912) (lf 1810643) (lf 1810643)) (node (lf 66528440295481) (lf 1130537662861443182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 107214464090164) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 1134999473396383784) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 138000521560072) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174537) (lf 963886881576763476) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528713) (lf 810743594733699118) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613)) (node (lf 3309881) (lf 1153030367264423972) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1153051260133146692) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 95661806960670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 963870381587300406) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 138005219033144) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14027202701) (lf 954855485616750627) (lf 14027202701) (lf 14027202701)) (node (lf 35737953542185) (lf 7379472340983537303592) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 1117002666804510792) (lf 6510338135) (lf 6510338135)) (node (lf 140754200461544) (lf 738665109437841416) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1368227) (lf 100066497790006) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 810742495222071340) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 1130538755527983112) (lf 7986798663) (lf 7986798663)) (node (lf 3211535) (lf 7674584203072756809742) (lf 3211535) (lf 3211535))) (node (node (lf 97318121808009) (lf 117660831187030) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 1116988373153087534) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371768492) (lf 138000521789476) (lf 138554371768492) (lf 138554371768492)) (node (lf 3293509) (lf 882796790993584166) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 17181311032) (lf 1204359)) (node (lf 8633859947400709554314) (lf 138551552344160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315529741) (lf 1144009971320225838) (lf 7315529741) (lf 7315529741)) (node (lf 13577312605488510992464) (lf 1044926383417786406) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1384585) (lf 95668450738206) (lf 1384585) (lf 1384585)) (node (lf 31339638579221) (lf 900819985864507422) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068439) (lf 100063075106870) (lf 135804653068439) (lf 135804653068439)) (node (lf 113038991888536552793096246) (lf 1130533262130511942) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295408787) (lf 94564442988588) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 9371765736944066543656) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 117655261151318) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 1062946278210371592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113757855906) (lf 6442999872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 1144008871808335916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 747682759824424974) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 1153035863883120662) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 936856480001851448) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1144052852273938467) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 1116991671687970868) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727329415253) (lf 138002669371472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11610988677) (lf 117660831105054) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 954873077803057182) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868937) (lf 116555749425216) (lf 8120868937) (lf 8120868937)) (node (lf 135805189939383) (lf 1130534363923857512) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159251) (lf 95665028186147) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 7896161319033439420456) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 129752774959212) (lf 7315726437) (lf 7315726437)) (node (lf 141304291885304) (lf 7674737322161552801800) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127004935774343) (lf 109957605818435) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430036103) (lf 9298122878036193493036) (lf 14430036103) (lf 14430036103)) (node (lf 1049465172316979368) (lf 85222083723284) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457325) (lf 882795691481956388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3424627) (lf 140753863868472) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 819749693805658142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 9298122882434240004148) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 107762541953080) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879440525) (lf 774711505823563816) (lf 11879440525) (lf 11879440525)) (node (lf 855784546461073558) (lf 1135024762163740702) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 1135043453861691456) (lf 1827027) (lf 1827027)) (node (lf 8121131065) (lf 1130538762775740532) (lf 8121131065) (lf 8121131065))) (node (node (lf 19059081228) (lf 1135014320561684532) (lf 19059081228) (lf 19059081228)) (node (lf 4228309023) (lf 9298275998224501112872) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1130511267736879112) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 792724803277864972) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 116555749425187) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 7379517380278345973806) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389533805) (lf 1130511268676403222) (lf 8389533805) (lf 8389533805)) (node (lf 3522875) (lf 9002947946860493013028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 9076861042636729712710) (lf 13355901063)) (node (lf 11879702701) (lf 95663954444318) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 1135007169977516086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 1130517868833275972) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1712305) (lf 92369916264488) (lf 1712305) (lf 1712305)) (node (lf 11511308765289750364200) (lf 9297933724652820332584) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054815) (lf 9298276015816687157320) (lf 6376054815) (lf 6376054815)) (node (lf 1007723) (lf 8560027915313891016712) (lf 1007723) (lf 1007723))) (node (node (lf 29140078370853) (lf 1116992771199623222) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 810742498443296812) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130484879725854732) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 738671706507608084) (lf 3277077) (lf 3277077))) (node (node (lf 792726454291169416) (lf 117660831318102) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595131529) (lf 9150485876150976970798) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574767) (lf 936838892849070116) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 140748628885542) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1062957276011003972) (lf 1335435)) (node (lf 11068532865973856059428) (lf 136347495825443) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1495254454881517580) (lf 9298276001523035996206) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1657386792527921232) (lf 1130534359494672422) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1006739467) (lf 107214463729694) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 100063074762782) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 1116992771199991862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 1130538759688732742) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117110136283269) (lf 1135001672419213347) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 92365419708456) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1117010363386036310) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 891787497708126216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 7516741696) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150485875051465343020) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 1044920335231418382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3260777) (lf 140750642249784) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 810740295393411102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 7896107282434980642868) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 66528306044981) (lf 138004548419692) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 25840603750407) (lf 13087014942) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 1117002666804314142) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956272724) (lf 117654187327552) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9150697582724241866934) (lf 140754334580840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 819754099167117364) (lf 14429905047) (lf 14429905047)) (node (lf 499757) (lf 9371900844932887904296) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 698139315229851656) (lf 7852630117) (lf 7852630117)) (node (lf 17249059064) (lf 9076689871766028861448) (lf 17249059064) (lf 17249059064))) (node (node (lf 8486322024707362447522) (lf 1117002666804314147) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 1135001672419639340) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1130517865612050452) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 1062939679261130788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 9002902928456405270596) (lf 4764852231)) (node (lf 131404458762415) (lf 963864884028997662) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 1144013269855109172) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 127553751547960) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1450127) (lf 810740302842593320) (lf 1450127) (lf 1450127)) (node (lf 1107989974220062870) (lf 138546787385374) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 954873079682203720) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 140754334695542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1288081174635470870) (lf 100060054945846) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341855) (lf 783720897457799212) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 1044920334828765192) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140749300662284) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786378440740) (lf 1117009268907638868) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047094345) (lf 819750797209681966) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 1062934734277804054) (lf 8389500973) (lf 8389500973)) (node (lf 3440961) (lf 1153051257985663012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188972292462395396) (lf 3359103) (lf 9076861048134287851600) (lf 1188972292462395396)) (node (lf 1466419) (lf 1144009971319816222) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 900819987475267638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440377399) (lf 1130533261996294212) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5570207763) (lf 92366493474856) (lf 5570207763) (lf 5570207763)) (node (lf 499763) (lf 6715425583125804515368) (lf 499763) (lf 499763)) (node (lf 2089183) (lf 963886876006727764) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 747672308692598792) (lf 2056427) (lf 2056427))) (node (node (lf 88255274378863047984037892) (lf 1135014320695902262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 7896026213243641315372) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 138000521592844) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 882786895388934164) (lf 3277079) (lf 3277079))) (node (node (lf 1044931881915957384) (lf 1135024762163740739) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1044945627757707400) (lf 954858786031042606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 1062939682415673380) (lf 17114718443) (lf 17114718443)) (node (lf 3391821) (lf 8560226090190170095654) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p36052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481c7d6520987d23f1a8fcd1f91fa1481e2bd920583d616d2901c1670ae606aa900c57b02de47da8b0c167056e458404343a385aa0e8c7c251ff86ee059c2b981ab074e0acc24186bea3f701648fd91d5a3aa020a8b9c0591fb245cc8fa51fd8ff6478c0d451f99f9a47e47cf8059010e47ee3b587d90ffa45b28fccfcd00b2021c3b587d90ffa47d47ec857b02de47c47c282d523ef47240e151f586ee15bc24283a6a3e71b847ed51f186ee0e8e24383a2a3df097488c51ed809605328f5c29505ed47a60ed8fbaa3cf159c15b86d92346456c8ee51e58ec602128f1c8210f5547862be87252306477e294860ca3bb14dc2cf51db8b3e476639391d7a29620ea8eac029028a3de28e9c5e723a314a433851cf86ea15148e6c4630719472e20091c983d63eb28e3c76b0fb21ff439351c58e4a3f6a8a8c3770745128e1bf83eb22a1128625084d709450e5e03c858707d60dfc1dd8149072d470e229849e872f13ec020849f08a60e5a8e0c6270ab214ca8dfc14b1ef146f6232838ca15f0df485751bb80aa04c40028084a37300b404251b78582468a8dac02b004e3d4a8d9c56f09160e9a8d8d19300b246be420808505bf20843b442dd85ba0c6416f514582ca45128d1c167234546b60b382b903a206ac8ad85a0a3571e9c8d4c8630ee1469e0b381cf035246968af8084a347159c03081aaa343059c07e82b7035604c43d482b190961dfa08fc18b023e0ab615883110559467e37984f106be1c7c8ced09d02bd466e27d83ab093543b603c90eca1e70d94879519987e6153c2d9472d89a613341b1872e8cf71a8c396467582da01140ca45ef8cf6146c33a45eb8bde14642f5519790f21ede42987b6a32b18f43208cbaa32715942cf51918aba0672237c46f09d1463e1b082d6a31b145c28c860ca3171f64421417f82ca00c410d817e8d83189c33b46bd8d7a148c360518982de461e2c281c4a30b222c3ebc30d0fce1f5a3e3c86d0f8d460e2be87250d75460635d86b905aa12728bfc4550c5d45f63fa917b90e221628bcc171041e008a8bbc7250c1945d63939173a2aa021a8b8c05922b145be15c81aaa2db15cc393c3770749097e12f87270c1945ae025847aa0ab1b4c36c9054a2d30ddc03283a6a2cf1e7c42dc84b10b54596143832ca2c705bc2c08532a2c306ac8afd0ad0ec51e76041879d22bb21c43b2515ba15a20ea8acc377074a455e04191558fe621bc3b151539cda0a646e5480990da20228a8c041073518ae29986fd0c5613a28a7c04b073545362ba85b490d70d3c1b547598eb221aa1d0c3770741452e43787f2a2930ae4587514782ca05fa8a2c2990a7a00d40c051438a760f642cf514185ee1e9443787c8a27f19b438a513d8df613f435a872ea21b0d3c886513b8cd2195c29951398682177c382513789de44d6281913386de44c6415882d0fc544be37c84eb0cbe1c62853c5d7214d20364068792a25b119c0ac512b88121bfc27f85ff0e620c6c2e647178df21c5438b86270aa614ca3a4c7650e8f003c3a48746a2531bec34c872f09ae18ba893c5030e42449684d8822a2470d9439951218aa2079c2db511f8a7a05fa396c3630e5944761f685baa23711b423884e8a23305bc2bd81eb0381445e34b85070b3d441e0058001220d4456147832ca227199c375511186fe0fb42bc83baa21f0a1c16c510d866e0dba409d1090f951d3e3a7881309811cce37d87328f9b212c3e64da986fa0e7242ec37d02da013401143958a9e0e523e1c00900021f0a3bac8710ee9211e43788468ea71d4c42e4da79b52369c274510b8aba01341cc47c382261f0c260510990e21e723d1c48309811d5e3ab87a2814f054405351078a76167c86e838ca1cf212c4094c4f853a313a3c7d0e70f1d44162bf858704d543fe21290fea1ef43dc3c751038be209ba3b0c78f0ec244064118502a1ff108c13750fd8df607142c085850e6543ee2c281c2a1f305bc0e250f79102208a87ac1170236008a874d0e90a0543ce37d84ff0c161cc286fc16f0b0e07123bbc84b0eed1f0e86f87748ebf1d7c3e150f18df21c5a877c8710fd543b62c381c2a1d71e1441247b590ee1ed2874c8751049439e4408872901b1d6440650e58b62100a871c4c121c31fac86fc87110211f063e0886d0f0d1cb637d872ca1bb1fac438883ca1b70d4c1ae8be4a1b3214430d45bd841a09aa2ddc5bb0a2e16f286bc37310f5435605485cf219521fe2be86ba90a321fc440884c8eb71d6c42850b9867e42e2869d09b10e5434643a90c78676431a867c2e1064209ca866c17102e60cb2865c20d047943262c9861c8e071bc438150c78de218f438150c5869a42c2861c7dd0f0b21dc3c250c1a1660daa85fc185068a08da85ec7dd0f7f21dc3df50bb87020e0c27450a5a14a187a85cc5d90e0942de14390b5841a0d1419650b390ea1f725ebc34f069a2f5a858c281058d42be2ac839aa15b21bc3d250ab911620c61b587e58ebe1f923a2c745106214523ddc8530f751ee644087b8a153114c23d50a78c361c14852c84f10eb21dc43a50a386a20dbc0b090a18fb6427e440878ea13b22243cbc82d0f2d426e440887ea1330d1411c509786de1e2e43f88810fb51d763f1815b06e71d743c5437186e60bf41b85095866a0562849c4f306a2057a848c5cd064e13a2847c4090869) (ReplayFast.packedGroup 6 0x73c2b99160a4770adc901481586ea2052627cfc71ef211947dd8fd7055a11f462750ed82de43b2912d16f0c421a5c90c87ac90cf1aa416e448183ea3eb223ec47d099e120240ac465006e1304408881510e220843f58867071a141c34b51bf80ca48923bfc487074e1fe4425877f026203f48df52398d521282043c087246f48c477a523586fa0e6a919c4df09b2126a918c0f11f5948be24383a6a40f15ec0f683f7240d1dee437877aa45b010c090450b8a161414915c2b7035548a61be80470731489e12185fca44b47d48f1916f82ce45ba90ac2b9056e48547ec52239ef2488607e8130a43f3eb4902c25b223147ee2928527004547e61bb82c12366480c8f1d1e30ff545ce1bf854b008e45ca8fbc02d1f8e153c8b9c3e907311e8e7e382d38a9e47da12cc4fb09d1089e02b8217a2ae45b2099c56b0e4d03ee43887eb239d021e7e880fb05a6021c7dd81cf1f3e15ec8fc81331f99029612c8227014a085a169c0870f4647ec043c50b0a0a48147ec808705a645cc7e6857b0a6a47242db83e91fb63f1c37185451fad45ce8b99205a3e60b4a8aec6990a650e9602c91f485a7142c282915d1fb20b4c043cf9f00ae021c3b488210f560e928bac2b30389457628291750a160b4c7cf8057010e1d943b4887110421fac3d581ab056645747dd849922c23e12169d1750af214d49028fac859f0b3c169832ca43b14148b851759f9a01642829174874b06ac15c8fba81f73f441d280faa4370fa42db52198fb221a290bc87110661452906c54b038e16d23f7c16f03850e961d287a28ea71d4c3f743a5874a48348fcc57902de071c0e08fad04b63dbc02991f91f8e484e1f4854f242147e601680810eca21c43f591cf23f148462bc85b6a41b0e942bc81c724123f1c01691fb1f3e015c2da854d229e3f5a8fdc3a50af247ea904c57907d2481e2a785b8a3f705bc0e381c11f5a096c7b78053240e153c2a68fc71fae4736016914fa39e218e7a980808f473e7c0e78fba826701641bb81c7039e3e7c7d6816f02651dc600180c2874b0e947dd46c1800a04c234ac01d01710e967e6805906ee071c0e78f9f1f5a05bc2bd8133838247bc12d82431faa3dbc2b583a50fe61fdc43788630ec61dc40618003010103ee7e880fb02663eec34a86c50a9600043b2876b0ed221c43ec88210fd6205c3d586c11f3e059c02b87a31fae1b7c8b78fd88f4715e43d183e91f8e0dd401691cc8f470dfc1dd914f0f4547e67eb91d18dc63f6a8a7c45f229d1b0634a80010eca21c43f585790a9647242db83e91f8e00b47ed8375071a118c3718fd68d2b3eec34a8fd900021da441087ab0d823e7c8e5c16700ae45be2b8916e8d83000434a8fd90da215e40b791d10d8102262e185e88003021c00080888d8315e42a587650ed221c441087eb0f9e0bdc14a85b30d820fa41ba8fc68d8315e42a585b307d23f1c01691cf071a3f5c22f8fdb0e0e17ba34ac6951f3e015c04387650ed221c441087eb0f561f3c7dd92172396015c0b385790a960bdc0d582950a1e1b047e391f787d216ca34acfbb0d2a000402a80891f0a1d9424c82d510e21fac8ae46958af2152c04387650ed621c43ec87eb102e472c8fb915d0906130422f85b307d23f1c01691cf1fae1a547ed51f7810e1d8c437877b0ed220843e7876b0fb2205c3b288710fd601f415982d51f0a0bdc14a920d1f8e0dd436051cb8af2152c36b8fdb1fae1a542d9845f07d23f1c1d1c375005a0e32099c1331f3e3eec7e6857300b245848fd8f8482673f441d18fcd00b2021c3b587d90ffa47d409943a39fa215ec0b78fcd00b203ec2a5807d010e1dac3ec87fd0746070c8e585b2874747d47ec83770745474615991f69bf347442f246958c4e1c1c33840fb9fa23f4c8fc86951f3e3eec02b857906fe021c3b2876910e220843f587ab01f637e415b82b91f0a3f6424c92109bf3059c0d589778ae204ce8f98fd881f704cc02b80870eca21c43f5876910421eac90c87cf01f63e144bb82b91fb212648ae497780ae059c0d5897705ee320c2b8829507d23f643608fc681f7015c043876510e21fac3b488210f5648643b1886f0ef61f3c3b587d9102e0adc17b829501f504ce02b80870eca21c43f5876910421eac90c87cf02ce15e4159813303560bdc7c2850f0ae20a547ec92131bf21b04904521980ae1b1436886d71fb63f647eb86270a9a482c90bc2b3056e457490ac4991f09482e0b38579035615b47ea87250b660eac35c46959f761a547e9514f88c6119c7e3914f1ef148063c287908d2b1a54900515d8af20dfc1dd86bf07d2189c7e3920f1fad1a562bc82b3241604cc7c286951f8e0fa46fc4695805a1a540448f53a2ba1faa6fcc37f027e0eea34ac375005a0e34232808908be10647bc87691ea6040c41080430f9e0bdc14a812082670acc02a80870eca1dac3b4876310e21f64410886f0fd6205c43487cf0ef60be417b829501f6484c7ec8489098604cc27983511fb637e43718fd70c421a5c34a8569224d484e2bc837f0d52484636f83bb1fae0fa47e3920f805a473a07dc05500fa48347e38375005a0e34360845f08ca10647ec8f791ea6122402180fb02614836091857906fe0fa41dd8483029a1304098804b08be03ee07d81208d8300b41c691cf08be3f5c2a686c0a4171b1436b8fd70a9a)) (q (ReplayFast.packedGroup 6 0xb5487d40a5a3ae1672034c0691dea47a405244738486030a052cef500d20f9405242cf90ee201a0e2c3750a7646f2052c0a509063eb477a80691f761b643f982cf00a2015c02a80531f3e3e147b7816f0b0e126412d8fd9038a0acc62787d90ed60002167c693028a3eec3f980690db2029477a858b1f0a1f3c7ec82cf076601e47cf81fd242a2cc43548b0e859f02940348fbb0db21fcc77a8f850f9e3f643b48583091e124c349837f1f5a37ec6fb877f08e615842b38fd51f3e09740e286a90d6a18342e585c9059e13a47ed870d0e7111ce034847323a23f1a3bfd1751de91da67dd80690b1605bc7cf81fd242a240435488e28d273eec3f98ef500d21b6405284831f5a3de4430876b0ed21f644108817108621a43d5877f1fae053424c849500ee3f642b1916f189e167c8ee8f9f0566141c7e9816f0b0e071434991231fb61c1c39e47f39dea01a436c80a50906162c7e6840106ee159402c83a708e61fec3f98fc7104221bc42087630b3e021429a9229236925de8618368873b0ddc91740a5873a05140524473805a46bc8a140a59dea02947cf805700d2159c88b8fbb0db23de4430876910421eac8b78fd90b0611ca052c39d222e161c03b816f1f5a3bd48b580531ede096c0e282cd05a201a44bb8fd90ac63eec36c80a522eb2104118c8210ed20002052c0691bf637dc2cf91dd0a723f4c7ed8fd7014a1c1c19682310bd545ae1ce8ef523aa01a44bb8fd90ac6445c1ce80770b0e3eec36c8fad0ed61f6442188690b3e47742838fd322d61a4e0b7825d0b86071430682b30e361a4a8b5c0691fb2158c421859f0a723f5c8ee8fd30a0e21a47ed87070e7a05bc38d84ff0d26448c8ba497780d2445c1ce85871dea3eec36c8fad230e472412d8fd51ede1584029847323a90e7677a8fbb00d23e1402a87cf1fb20e747cf856722c11f3e2448976873b3bd41ce800088e71da441087cf0ed61f6442180690b3e477429a85391fa63f5c3138fdb0dba1c1c35f916b0ce50e763b587d9108601a42c5911700f20dfc2c383bb08063eec36c8fad1bf637dc0a6804b23a215847ea825d085e10a423791c50c1a14641ce446f88e611ba8e8c04b00d2167c29a85391fae11d41ce51179dea3f3402c91d11f0a445c8ea51d19f9a121c8e849778d9e0aec4bb8c4f8ac6313a1c6c375071947ae0b381aa8b8f059c2b3922a814b171c05251d180d215941bb8ef500b20e9c3f9886f0ec600028e4c25d230d46860b38133049a47f28c5c7250d71461e03a816f05aa461a8b5c2b323d5445e3b587d90ffa01a47e8c5650e4d313e4218869222d25de3ec876b0f0246ea438c5390da6464a430c029010921660678022906715948ec47eb8ed6462c2ce4771a3161daa365c60b224512067a9808487370dfc03b84990775070e3b8807e80d33f444bb857906fe01a41de8fbb03863e7c0b3839b00da0eec241921509021b143f585350a9e15342a58fc71fae3f4c1ba84630d963f6431085710d2e2184438883310b214542e986468fd725dc7e8857900d20ef41cd920b1f591de603091a08d971fac240cfbb0d963f5c36b8fd1073612042a78c4e890325dc7e8857900d20ef4240839a8d9725dc7e8857900d20ef41cd854d090312042dc439b83863e7c7dd897706fe01a41de8fd11dea015c0e78779002201dc7c282b70d963f642b8848907b60e5c8d08fc71fae3de42a7847507351b2e7e891f30d951de677a81c31f3e3eec7e889770af20dfc03483bd0776120c90a87791fae0e5c7ec849907b63f1c2a7814d0fa3012c1cc47799fa24744365cef51fa225dc03483db05a63f1a1cbc1cf00ae15c4365922483873eec7e889770af20dfc03483bd02de01e41dd92070d8a45ac0f681c30d523f648e48fd70c42052c7bc829d072e3de47eb8fc70fa2217c09f87d91f0a1de492451c9a3a23f428b5c9771fa201e48b591ef1f59449e2789126a2d73f444bb92070d8a3bd4904923722d60acc8e490eca2d73f647ea85691fae18847e8806907b63f1c2a7897700f215e41de837f0776120c34b88690fb21e048b5845309220e6c7c2804b00aa488a8b5c9771fa215e403483bd06fe01e41dd83db1f8e153c27d916b1fa225dc03c921ea46f3f448f99206a4133f448e8920792ee01a41de8fd10af23eec904920703da16e42a68fd70dae313e0a58c4ea413482477a516b887613441cc916b072948264bb8fd100d20f6c7e391c92411482e0fa85b6a3ef0a7436587a492ef3f3403483cf246d1fae8f98fd0887b0df42a78041073110e621c84d908791f462a284690c991e960e782b9228245ba3d1c0c30edb21bc3b6408791021f4418640699fa2021c03480791f3e01b477a80771f0a0144008801b1f761e8c4bb82b7039e059c0d587a510de1d8c8fb80848f473e7c7dd81cf1f0a0adc3d185711fb20b4c7e3802d010a1d943b4887110421fac3d591cf1fae3f6c2a6862724150b4e2bc82d28f47073c15b81670af206ac3d2886f0ec6021401687a280d301a4043524981fa491e2328037022548fe075823e8eff119c26040699f9a48fc0358f9f0ae63eec0348f85056e0ddc028877ea48b152c04452438ed61f643fe9150a47f3bd47e68051247e01d47cf81451f76073c7bc92418052085a91fcfcd1f0a3bd402884871f5a45443f9886f0ec6020407591b4a47b) (q (ReplayFast.packedGroup 6 0x153c90d47a78a9a16d4371908c83871e8c843924f1e92015c2b680d71eea09340d487a70f5646a416f81c2a51b090c440527ba49e0f847a452718a9e41b2937c56d00ae49b6126808322be06a23d1d24f1e9249b493d908524de1e8c7b5804524e11e8e817927b210a009400887a324f3401492792791e914a2e2128f74a4ff027c12680c28f47493c7a48f8522323dd41218053013e02043d18762a4f7493c93f8f48a4db421c9278f4924da3dac93d928124df49bc7ee8551038e4a261de924f1e920f3c943d21120ed49be927926f1e9149f692783cf1e9149ee9278f49004e49f483b927b1eea014c04087630eda4a049278f49013e014c9438fdd03964014817807908e64462943c579038e1544942906d082a41fc1f685b6a50b0fa41cc527ba49e3d24942927b21094a1603981c7249e3d240e99005205e096c941c587038149f69278f4924ee3dd493e9281a10a49fe0ed904ea4fb493c7a4927ba05e3e148029279839e413a93bc02724cd49d62b58059004e49ce9328726a4db493c7a4926d24e33f74937c1d5209d49369278f49077a0f14926526780a6499a936d04f24d7071c9278f4903b640bc8429269845a494a933c13324cb45540405263a37a4012930c061056e47aa92fc55b03354976143836105b5496e266849ea4b30d148655257823a42a292ac1390209494e2a8819884b3114c12c47578072152492882990fe21d5c0c0525188ca0e32927c0f1205d49368b6906ca497121c1e383a6a49315d42d9523d8af615443f781c103361f3c0cc523b8aba066a91bc55d033148c620a906ca45f08b40cc522b873a121c3a7c74f0ff1489690f859ea44713ec24d521f8db2413a90cc56703a606a2870c05703a62182133c26721c10e76031839c902b1b4440a52158f1a056a2a1c28f0a85482610a8532a40f135c26f843aa40b122434b520389ba139c21b51ff88ea36a28edc5650a76476a8fed0dd0b3147e636c8598a3ef1b847da51f38aea47a62a585b4a3cf15dc36f85b4a3ab0d8c19651d38f0a42528e8c5370c2a16622e3c0610b8d201e29d8806a39347042d151c5824e1d1a052c7270c2602928e0c83b237b452c7e351b58a6e18542ce51b38a721b542cf51b18a8a0e328d7c7cd001d46b6017874b8e96030a8d3c037239d468615b913ea3231dd43be518b82de16043f78023051a04127d7cfaf1f4d1d2e8d4874a83d307a403590faa30f07b42db45a38b4614142d05181813e1d1a857c475215d3f5e3678fd6a2ff01b485b516d8a9e0e62867c361219d45ae3a887aaa2c3456c29d8037107a43bc1c6515b8a7616728a2c57f077544fe7e3913da3c63f4a89cc6ef0c4e1bb2890c5550731447e26b84df086d445e15986c2a217093487ec0c3235606a27d7cfaf03a23e6a87dc25d21c316040e050df87a60f1c7e25091899a4242862c777001d42e62c383baa16f15e41dd50a78db21a4a848c4d1086d3f6e03291fe8fa30df43e84fd98b0a46027ebc5672359220602b91a690ef0f448d84871839e4582437c6f1214d124e2b3849290db15ac8d047a580ae1e92432c0652479215e0e891e690ab05bc87e48538dfe4242425c3cd10e10e5e15c8396908b015c8fb450b80c2142a421c37d238120e603291f8906f0ddc8d9483580ca48ea0b2c165223d20b6378913890571be489f418382ca060a0c0c1650301208617190c4834f059c0d343a786ee0e9a0d4c16703511c76379871c8e471bcc391471f8de61c7a40fc6f121710ea61bb83a88e0b1bc438247218de61c823f3c3d910851e663f387988f1b1f9c3c647bd905a1ef2401c82d10551f66416880284171f6410547558fb21d523b5c7d90ed51d4641087508ff720843fd480190a620023d7c8530f5d18964368624903721dc40d47b190ee1ec23a6c8770e991ffe43b87fe8b8322042e047d391021f4a3e2c8810f890a164258284903b212c432474390de1d0a312c8570c49206e42a86248b8321142e045159072145240cc8370a291f5641a85148997207c26547d39032132a3dec81d09951ec640d84ca861b1f54186474d8fa60c32142c7bd0509082e3d8820a801f1d34007474b8e96003a3a1c743001d1d463a8800e8eab1d540074fd58e0e154c8e9413380be04ca7e9c06524050e961e783a49f9b05b48c845438dfa45fa0bfc54302fd3f1e032916c9f77075c8a2439586fa0e527d6c57b224104160a781048c5f1bf4317472b8df61caa397c6fb0e5d1cc637d8730838305bc0e041bf82de06fa0cec16d0339066e0b6819a832f05b40cb419982da06620dec16f0379173637f85cc8e2b1be438a47138df21c4a388c6f90e210eee1bf83ba852705cc149419582da065238cc6f90e313e7e1a1870287330df41cc42d580ea0b52365c4ff0d950e6e2c1839a9f0b01c49024f7986c644f27b7c07921bd3bd61be910a9bf70c8418d82d89bef114c24d469387b21a4a247c73f0cbe1cf2034d23100d106ae2b38167091e06aa120c06b02de07a412d81c0847708ec1898240989f134421d44c5a39e438426249018c1e16620e2c3d90389210e01b81c4900f158c24791b68fe7155491447cf86c242da3d6c7d90f59171e0e885c68f0315f48c5477fa2b616723b4c4fd22451c362e185328d2700dc8a190dd0389172e90c878089270744367916f091f456c2cf42d582de) (ReplayFast.packedGroup 6 0x13cc25e51458fb60dba88cc55d251542360f3819aa10f1e9c215908c8f4f493c7a4805307d20ef491247a385be01fa314c0490ab60a940cd442f885e40ba288c55d009a36a2217cf75085e070c12e8581038e070403a80790022493c7a4928120ee0ddc7cc81c7249e3d2402985a1209e07547ee926b1ed6009c04f84c381021d943b1914b0eda1c9c8a880c10a224712217c1c30b023dd4217908523de07ac03c807520ee3e642d084c30ec6452c83b924f1e923dd402991f08b43493c7a483bd078a49c42db442f83863dd49278f49085e130c1f183d120fe108c83b44c3a49e3d24029921f1ed6130c7ee802b0109130e9278f4903c608b402281990aba46e4836442f838609742c0924f1e923dd40298763229610bc7ee81e30f4510be0e1924f1e923dd402985a120ee10bc1f1842320fd10be0e1825d249e3d247ba80530b0200ac3b29109209e12448448fbb1f06168483b8f6f00f20dfc16f88410b16108c217860d06c61b642d184c3228a100c2ac91630c52051416d442f8a32070c214842f08460b7c420858b249e3b3476486d90b46130c8a28403009648f2261c1c3084641fc3b390e70906111c26145a18ec6452c92785a11e911e8e0e0807920ee16861e88fd08387070c7ba87a7209d070e88c81c3210a421c3d191ff0b423f7429e856124da1674309907f25124a5a88cd0870f46070c84291ff0b423f74936853d0ac21674309907f249e3d240298059223149b68ff87a3249e45d47a447a7838642142d08fdd0a7a47fc3d38f6b210e15843d1924f1e92487c16f88410db2167a90fc02700a6020a2d0d29b0ec6452c8ff81c3210a421c94e85a10c2641fc936928f1eea04cc83b45a1a5360b7c42091ff210e070c84285610f46487c2d0526da5361d8c8a581c3210a421c309926d20fd4a7694d82df108247fc0e190850f46421c9278f4900b241dc82786d90b46184c947907ea53747fc3d19299a49e00047a45297a3fe493c7a487a71ed6009c3d18084a51f4a3c836929587ce3bd2947c2df1082421c0e190850ac21e8c90f9142a517013491a52898ec6452c936d1ff210e070c8428561084a489639390768fd7009c2b086130fd6020a8ffd24f1e92070c1f290848f4f070c842924f1e920f94817924f1e9247fc02987a6a3ff070c842926d1fba14f48ff90870ac21e8c9278f49010a0b7c4209224a4db47fc3d1924f1e9203547ba8053010a03547ba902f249e3d24029804503864214843876305be42b4420926d200a4a1e1269218a47b11bc6d451ffa47a41dc9278f49005a41b40158fdd0aba49f48ff907ea4fb0f9c91451ff83864214012924f1e9200ac7ee802d20da00a47c191ff211214e484385610f46184c8ba859ca3ff15748ff523da10e070c84285610f46493c7a480590e4e45c43fd8025108248f2936d087038642142b087a3045a078c0cc85350ab6413c2cf86d5211148f60e190850f46493c7a4802b005a00a47ee906d1f0615746d4847510964222052c5610149070e0e1902ea463153c1f99228a217012c85750b783ce48f224ac54f2509124614d928a8857153437185b283871e8c843928f03863dac91881eb200a15b421584911eea027c8854491a49e3d2493e9077084a0f8483f442ba10e48c40f590050ada493c7a481c31ed6009c94787a3085641fc2388f75084a4a62238c56d004e49b2215d087246207ac802856d209e07c47ee924f1e92070c7b58027251e1e8c7668ec9252a49bc934808310e23dd483b87651f3201cc88490b7082a1254248842b20da13a42a787d11f060a640c08547211211c41ca523183863dac9278f49251241fc94b83e12462153c8439275250d4a2e2a38180a46341fc9188f6aa513493c7a49289249e3d240e18f6b004e4a3c3d1928b20da153c948855f0af24a668ac9076a517493c7a481c31ed6009c94787a309024a5c9278f4903863dac01391cf2112153494585b6a52f4a5494b907ea52b0ef49278f4903863dac3d19087082a4a548365297877a493c7a481c31ed6009c94787a3210e0fb483b856b22b14a561f49077252715ac934529187e616da945c1c31ed61e8c9278f490abe15e483b9269804e45c2926c11d055545b614382daa23b009c03f5119a51641da0e1d24f1e9249340e18025005649a47ee41c38386493494787a3210e493c7a4911d200a15b49488763010a0ef488c90770af210942db8f750aa209347ee916d03514a46843856d03864a3c3d190ad229606a41268f75084a41dc88c8726a23b413c0e1924d251e1e8c843924f1e9215ec7c28f75252202143b1876722961f34099907707da44748768fad0b6e1b141598fdd0a9a0bdc14d9088a52315ec1de91190b763eb42db90770d8a3f7429a854d21da4224159829b0302204e40982f6a51f493c7a4805700a640147c28f74a5134a241ed9270a49b421c0f590050ada493c7a4805703e23f7401581c30f4645b40d4824d1eea109483b9119042d46f68de8762a2db493c7a4802b0f560b7c04283bd07b641b4023916ca233493c7a4924d078a011c83641c3a49e3d2483f83e1210e070c0f59005249e3d240f88fdd00561e8c93787a781ae3dd20e1d07f0f46421c9278f49038640142bd8f851eea014c93d80010eca1d8c877914b0eda04cc83b80792232090c06180030f4e42248e7906d2437)))) (q (q (ReplayFast.packedGroup 6 0x6f2952d0ed08714a8e2fb929ea54304fc16d529f86be13e4390529d8b2640b294dc40b014d477e2ab8198a0db041c83645238a46477a94cc6f30d060a048c2871ea20702ec88152978cc20aa2947c07503794a2e351872e902713c44095289840a088a942c6610e294a062f88720a4f7102c06380a6a4f306e48c750af89ea42ba938c6311f3d49b61a9871e9ea721f47a9526b867a19143815263830a0a24153524f8b9e08fa90cc0b7243148f61068277019a182c1b2826ea44b17dc3905219816a008a8ffc0c9028547c613d91e5830a07da8e2d0c10e051d7e151875f101546c633e812305b9465e27c8eca86d70dac8bfd0b30e091f663ec841aa2b31f1c3c951558b0206fa773c6830e3e3b9c36d50e388ae041286cc0c904d142be340871ea113061484290878e0e08e2842c185055141fe229849ca0ef0ed4299506d8c620aaa835c1a10589413e18c82aaa05f01c401150058bee43643904fdda32e087a7ccc35f0e3e42740b04f89a1a2220a7c1c32104713dd62e7841a8c7718ec3814f6b898e10727a9c63b1f3d3d2686987029dcf1d644424ee58f7a2222766c68f0e3d3b2e1ac88138d061c7a3ecc7d910f51f5e1c2841a8fa308dc3ddc2110bc91e9e23b804b22411dc6091867d05b516860d6826888df15440cb4433886611bc03280631dc911be2198f0300c23b9a219c05500ae01647c4442f80ae0f3c2b9808522aa0e9a216c465006e438c1c644278aa200fc0cc433987e245fa186c4910536204a0e1c54d0a9e41aa07fc30d067203fc0e1924f1e923b347648433085a109c012802b005a00a47ee906d1f0615442379234884f070c07f843120ee493c7a4842720fe0f2c217430d877a10bc19c830d249e3d240158fdd03e240ba25ec573035110be817833901fe3e1480284bd085e070c9278f490862085c83b44bd838603fc92784bd1e910ce607f81c3249e3d2419c84bd80b21dc219cc0ff03861dc48428565249e3d241e88339004a00b483680291f06009c7b58727249e3d2484283d10aca1fec42084bd1fba1574842830d085e03fc927904f23664224152819d045a07fc03880a306fa05b401181170a210ce69278f49210a0f442b291c7085e493c0428f4884ab14f401587650ec6442485681650302486419c820504a912f69278f49210a12f483b83d10aca016401587d0897b03fc21881c284ab159c02b921904aa47aa186c0ff038610c425e425585020d5412a87bb061912f62d0924f1e9212f47ee802b038603fc133900500ae10bc8f287a720ed1f4621791588f671b8c2da47a78f4e168607f81c3249e3d24218907707a242140e185750b4112f607f81c3249e3d2425e83bd086241dc1e890850aea15442db44bd838603fc25e8771886241da240c02d0902473a0e2c02910c23d4c0e244bda49e3d2425e8f830052070c07f8267200a015c21782168ecf11a48d844bd838612f49278f4901fe099c8028057085e1d9c08187a70ec61dc404247a7838603fc13392628ee300b4013906d1ed6028c42e44bd81fe01bc0399077249e3d2425e908507a21d9e0e180ff04ce40147cc842f2342413a25ec1c301fe099c802807320ee01bc7cc8011085e15440cd8295209e20d415b87a90f9a0bdc362914c885f03fc0e181c724f2099e038826685f7159c36c914281ff03fc25e906c81ff0bec07f424b8a7a00ac2b380530eca1d8c88490ad02ca060490c91eb05020ce4122824b010e1ecc11142fb885e49e207fc2fb1ed61d9c842923120fe49ec07f4767a49e3d241f280ffa53210bc802924f1e923dd40298763215a03fc84285670ecd03fe3b1914b05f63dac07f804b085e40142a7923120fe49ec7e3928520ed0bee07f804b085e40147ba924f1e920bec84281d30ace1e9c85790890a720f94369921f0ee2167a3d3c42f200a493c7a482fb210a159c7ba81d3077a487c3b190ad00a61d9e8f5904f085e401407f82b7028a3e6217dcf75249e3d24013842f200a014c17d90770ae60f3c3b392650f4d1d9e07f854f0fa10bee2a780ff056b012c94240ff885e40149278f491eea014c0e18f830052413c0e7807f0eca1d8c3b390ef0eda1f3407f85050abe15cc2b39077210a054c836854f07d2108c9148f6b01f2027c06182d30b6e069436281f105ee0a647ee415380520f6c92840ff9eea493c7a48053085e40147c18029209e073c03f8763215a1d9487781a923d640bc122824b056a054c84282fb20da0dd407b907f07ae1d5c9288fdd0a6a10540f880ff1ed601140cc42fb9f0610bc802924f1e9200a47ba904f039e014c03f8763205e054c84282fb1fba1d9488481c3092242242ba914b210d0bee2a781c30aea493c7a4802900a601fc3b1914b03e21e9c2db4153885e4014827924f1e923dd40298f830052073c03f8763215a47ac15a81a90496091481782df10821d9c3e6876522123eec7ee84bd20da01342ae80f720fe0f8c0a986d905f6167c14a850901fe06720a9d02f01d63dd47c1904f085e40149278f49039e014c014807f0ec642b48f582b50352092c1228ecb1ed6054c0439144897b40bc25e80f720fd12f6817841501d63daa07fd24f1e923e0c014842f200a413c0e78f7500a601fc3b390e70ec61db43b281671d9608b47b5809f0e8e1054207815301fe042c83687d71dea132c1de80c109ee) (ReplayFast.packedGroup 6 0x3ac43b2853d2212060420a84911f760a5473e8ec51b86012c23a8120856b097402990fb250601d474a8ddf06ee130a0e1ce1b25fa0f8490f915f013e014c70d90fd1d824bfc6ef8167004e487c3b287632212452c7e38e951c7a15fc98091eb2346143c758874701fa370c73181c31bfe07c490d9302838710542488e7d03860ad2980c2b71cc54bfe70d805325fe0f8490f876322963f1c74a9305215a47ac1599300a60b159c2b88eb11d920e6c1f49303882a39f2980c7632296014c0a78fc71d2a01dc0a1849901fe45bc73150fd849a15b487e52ff9c364bf60e78e62a5f713e40b0406780ce036c0fd52f98a6e074c2ce52f789ce13749418434a5eb0d0c38252f3a1420db2978ce3907a238c2941c07925054bbe3db87e087970f2c94948719c36377c74a8e631d4e15cc1e58870a18b431408952ed8b860c74191854b23e6458c34e82daa5d7152c2db52e78d42126a432c3cf10c94b8e243842ea5bf155402083f5073149de09f86a905b549d60a7815106fa010401151fb8e6a1c528c3c6510c5d3e6627c8f98a2af0c54191846f25c601241554d798056009c6bc42a580920a926b8c05922ae0e923d1c6e11ae11c363b2807e807b01641d340338b86458a00ac1fb1afa005471c8e270db200f46a6802703b60f94000876505be43bc884884100660df41bf8e2d1c6203762b2914280671b640198e2d0a76473c17d914301ba3914704855f0ac2392c2a9862702de1c347204033829e054442e80331bda008c29e816f0b3e159c704403d802a38e47138d7d064e0c5401e816d02de08dc6f681f903ae02cc46b403d802a38e471381fb0f4600f436c814f02a2008c1be837f1c5a38c429d814b029236cc6e88487085900f6020803f007a38b46f68db303ae1d5a3d1c3d90f460ef41ec8df5a24238b23d1c0411c5903762b186cd0b3d022629d853d1c5a01346f6404f831e08da019c04d009637b47dd8db2802b35f40a78151002a0224011837d1c5a1e8c6be8151029e005404480230a56013c0fd854b064e0c5406e837f1c620df471683c1006614bc8c383f91a9a37d402c85b5038e079c7138e09233246fc3b18e4b215a452c7ed4df586fe38c41fc8d4d00b20df471683c1006637d28ccc1cf0109461e1e085b70b663eb40e381f31c1235340328cdd010902260fd816d062a0c9c11b852d0a9617a2027c14f02a247ea00ac1fb004a02247168015038e013c6a683db2332461c2bd85790aee38247188e4b00ae499693283a4a30f353471683db0a9616dc2da83ed1c6201646fac08119bb0f6c3b2876321de452c90783a51c8a1b7c725404f83f6022400a81c7009d2be629085ec809f38b401e8db31afa1354271846508f21e8c2a584dd09c60fe42db85790aee38c4725849b0782121466e401583f6152c1938315009e170c00a8d4d007e037611b85e8802b013c2ba81fb0a96004c00a85c30a66022471683db1bea108c7188001012301641ed87650ec643bc8a5920f23ea39143138e4a809f02247168d7d0f46022471680911a9a0f6c0fd8327062a013c024823700021d94877920f1c8a17ac3838e50809f022471680911a9a0f6c72080251afa13542718db3009e11e423280010eca43bc0a9850501ba079c7138e0911024b7c1268e31084a366206ecb2907da38c407092771b3102460448e2d03f6152c26a84e3007a36cc23c846523320fe4048857b230d02467208327063a382413580dd1b3209340488af8a33302246face2d1afa1e8e20a8e34811307ec6be8327062a013402082371bda353497480411a9a009404487a30af615e42bb8e091c62392c242842e811301046a6854b077a0fa47189275011239023d1c0411a9a012c0268ded09aa138c3d19199072a17ac32f847a8f47009471a83e100021d948848e51085639142488e2683f707ec71e8d7d25ce38b40208d4d009a37b40128327063a37d41e783e107ca38c471a8e39084a15e487f8d9900a61e8c0e381cb038238226fac0411a9a01346f692e91bea05fa974c1d51c4d4b9e6be84191c794b9602a807e8f4705fc3d187a09beb08c43d0421b843601340208d468437355401f8df483f70c54193823d1c7a35f49728ded0436053c0a88417083238d4716837d004605bc28f8e0907320fd41f98d4d03f6072c46b52e59afa38f40a7815110ba106471652e3829e05440cc816d0a3a008a970c35106d94b7e1e29170857b0af4128482b89d60d1c415474f890a1d3c8fa52dd8166056a96dc1ad03fd4b6608e814ca5af0e0c1bf849ca5ab15542a98476a5a70d3416192d186da4b3e3e387dea59b1bfc965c5c909d14b260b8816f04d14b1e27886f30f610a9615292b8a1d7084c13748138cb219ac29944d986b2204a180d0eb0a05089626f84d9093d0886112830104414b1684d909f06be4a7c0b085f1017610fa961c45309f60eac8cd849d0cfa048c8cf52c189e213cc55a5009a0120f6c7864f4787ae0f547a35069a0ce3cd41f19068a57f032c1db8438a57b162c0fd52bb86664a2286cc313061e06bc86c52b98ab6067295bc1af03ed4ad6305826c84e31a8427e872e84db09c418d826ca56713ec09c849ea5631a8436552a18d6a4a82622d2b1188a0bac61152b185e20b8c6414163824602ec0b152af86ca1cc2956c78b0e3d4aae2c281bea553116c08252a780e2)) (q (ReplayFast.packedGroup 6 0x6c7168db301aa366402981c4811302241bf879d08e6014400d8151017208640df81650f420b7c041805700a603546cb41bf807605440df447380a2070c01d408980a200ec23985c301110b4e8ec91b28113006c01d81511c6201640e180830eca0b7c87791091082217405c8047008602247168db323260e343b386c508be39147ea82d290bb006c01d8219046a05946f641c382a2070a3f5c219017111ce028801b0076054423981c3804a00ac0dfcded046a02e2028c1bf1c620054028801b1c720f442b292690aca0f448e381c31b011e8e2e1917688e74bc47188e391c8215848b8421b8d6a12920dfc1bf002a01e410d80730022006c01d84230a7a11cc704453d87ce4482239ce411af2005402883230f560b7c041846f9c720f7471643238ada06a41268d9884370054039807900a2006c0df8423252a39047168e091b3238e46be83dd08e106fe18e801500e60c9c03c826900ee006c01d8e091b3238e46be8dd11c6a009c1f1926f243e39043b185c30afe42b48db8e4b0c1a1c947284067a1d21c1200dc03b00ce006c071c53d1a99006e00d8e3903b6389a00dc1c7062a13542a5801b037e170c8f986e10dbe038a0dfce410a7a071c10d83ed1a9a005423780791c6206fc1de8fac837f15ac29e81c704360fb46a68d7d004e005402892728037006c29e81c704360fb46a6801500ea11ba00dc01b0a7a35342bd846e8037071c2a5821b07da0054008819b003614f46a6816d064e0c7419184e305b648342378071037e09bc2e185330caa18ba237ce09039e389a1f6c0450fd5086e29e8d4d25d237b20cbce091bda072c6a640678076086c03381970a7a351a0cbc067038e0954024846f0a9608bc0cb82338a4217a20cbc54b045e065c2da86610bd5038e38a85e480cf071c27384dd01c6217469d806707da08ca033c1c71a761e8c2a5857b0b6a019c36f847304aa08bc008915684671e8c0e38d3b1d3214f442e823309ce038c26a84dd09c6369c1de806710e235e469b4d3b8af643ec12e801b00ea4bb40df4d3780a64994768487190ba0ef407184e709ba135427182550092205400891ef1b4e3a647688dc71d02399c029846504951e8e26e85f1038e217407184e70f460fb61f6843a8f47071c07187a28467054411980ef07fa011c05c47a389ce13742f8843e88e738040ea8e6680cf071c239885d0a7a038c27187a31a8601d416a919b23de019c27384dd222210ea3d1c1c708e615ec07184e709ba1e8c87681bf04ba10fa3d1c53d038e048c2a584730af616d418e83230f460b6a239c53d08e6053429e81c710e111ce29e81c708e621c66a3886380920952239c53d038e11cc6a38815809a0952239c53d1a7e152c0e38d5508e611bc6a382550022479c6a88d49029e0c7419182d91ada050c15c857109062052237c53d038e0c541918d47055608bc23744738a7a071c1de83c107ae356210dc21b0075038e0718ec0843714f410d847310e2368a239cd511a6e357a10dc53d1ac6071c0ba8255009201140088025009a43ec6c780e308e6086c69d8d511a7e359c6af853b0fce1b641ec842d0fd2120c8a581331ab2112c85c44738a7a358c0e38d9b1b3e014c4318d8b1cf20f6c04f808124ce1d8c748876d08e64a0a431c05307ca076c6db8e5710c61f9a6c7cd63038e004487d8d8e9ac7358c6af8d4903a235426cfce6703b63ad26cdcd9f03b6366a6a3cdc31a8e35240e48d509b1f13742738ec10875358e6b18d8e9b87370c0ea81cf1bd5370e70681cb1be1368e72f81d91be121c60ed88709b1f397c0e98e0c9ac7076c0e78e169a6f075c0ed8d4690e3357c0ea8dfc90bb15ec97547eb8aae08d40cc453d81e20394045801487af152c90842d3862a13542f585e90aa61c5212ac22f23bd092e368874e807700ec71e41fb8aa207c42db403b807603dc753406789ce13747c291ef087d00ee0338d8f01ca019c6c7803b008e0df412a8da303f637fc69b8d630056014c1eb853d0f3a386c7318e9501061d943b1824b221242b4758849122de0b4c76286df1d911e760a7815102de01e4011403b80760f5e12a84dd09ce110421b403b83f637fc73e8549007209546d180671b1e054401d8d6307ae014c29e808309861d9410c90ef0172010c0a98dc280770c9c18a81510076039c11c80b88a7b071c12a81fb1bfe110427384dd039638f470d807921f610ea261c54900721e748a3425580ce363c06b8e3c83f7019c6c781fb045a38f20fdc04502a202e20e1c1db0001019e22080a90386368c12a80671c3601c40fd81e31d81019e12a80671ac6070c6d18441029e0544261885d2605130e02b819f00e601bc438425580ce358c01381c31a6e37fc2618eb107c6076429e8ddf1c36015c3f582550105377e0e18da3015201c46ef4ec184b601c487d92f68987070c6d180a90986386c7c280710029130e6ff84151cfa3b040338d630396130a760c0671d2b0f846b144c380ce358c02b854f004e070c6d180a901061d8c8a584c3073200446efc0df03f5130e1f48fc71d290ad60e5808280cf070c6d180a900cd070e0e18d630176110427384dd086e4c0c036804124ea0fac28f8398838702ec22084e7015213740e182b5002a01e421b42b58176110427384dd0876398c0e18027013e053c1f082b5038e078c0f5921f1bfe) (q (ReplayFast.packedGroup 6 0x4a9e8aa92a6a5ef105c38252f1a23e12720ded2ab1ede06f403a84a0a54f3dbc95384389bf30a1c8ec87cf0dfa37e2976d1670c9948469088c9aa5d70cdc38152e98d6a1cca95dc19f04d94ace3ed8370a54319f438f5293a11a1f72948d0c310d54a1e19a815a9bf30a1c3e783610dfe37e293ac4fb1abd49ce05d815ca4d3199c7ea52678cce499608e82ac9be30d146f882a6a4b3491437752518e6a43ca753c6070c023a9a396c7350d461cb438a524b8cca06341565237842a3ac274ace95093948be20485ff0b9948b61d583fca17742ec38b52258e3218c436d521f83160ab290ec2eb1a9b0cd46a6521b82320a9a908cb4f03423052907c5b10ddd48361d58438a41343b425051fd827a0ecc25051f3870e10828f7d19d0e3d1dc638f877102bd479e3ee836ea38f0d4c8e35103a53e440c97d51df90ea1e146be87050152173c92c51db8dfe084419651d9868a064433282a8a38f21cc43e91a3920220c28ccc337205d3b363518ecca327041c8c7d05502b145ce0a582aca2e3064433282aca2bf13fc398515d825a13dc8abc3692142057a85cc7c50f72068417490b8a28f06140fc42478612091c1624e399c7221b242cc0d110b1449e0a7828921694446318810721c30d0c8708158a1fb063c08c82aca1d340047cb82b72091438686b8f9ea1b34aec862c7b70f1141b6862906d1699431617a82e9193142e68358309049d42363c28158a10b01d40e0506d85d62c4282ad0c306dd40be850836e9fb71f741b84fd5855a358c23e4fcd824605327ddc5c304713e0e2d892529dcf16ac33286ea9da30a1c69f4ecd89fe1cba764c2eb15393a461908313064e3a42762c32106260aa2506c14505552466145862e922b245448c85329413282450685329d831c1475ace2710f91da635087689d6310242e64ea7868a42d4866828b0a653a661a085df0e0a21ec1b992dc9c971acc7254e9589be10d2748d0cd24120cb2740c351069a2a7273ec203047d39e66f882ae9ccf0ebc1fe485580ea2152731c1a11fd9397e03581bc9caf0c241284e518c0e14ca725c6ad0a65391688687dd10ea390619b8e009c7b115423b4e398d461b2a71acf9f1c63041c318847c9c5b13dc0b04e278fca0dba70dc045245d385e0968e0d89ee057a704c8751c03175c3824dff823a11f26fec8750e0937e629986a703760b626fac2871b2d37c6190823e8c6f18dc90b4ded820e0562353c69d0d4e14ca6f5c1850401377e27d843a9ba30eac2504dc786ba40126e1c3591dcd0efe1df8832887b1bcc89342cb87860b2a1e4c3e5087902961e480a49b6f159c97c436b866e0daa6d9c057233111c602e84709b4f0f0c8ed4da386ba4892191c5610645059629c816481c7151c0714d9f86c64a826cdc45b2565366601492e485f7074417d4d97868a42126c7c3e521c1362e2a792908def018c92546f580ae4a1a01bc03724a1170637b85c08c4b1bd4312481b8dea206a142c16b0509082e0b4820a9b030cfc96e471f89f21c7a66ec35919b91d9e1a387669afb0d0c0ad469f89fe1a7a25ec065097935e613c90d89ae30f6c9074d6d8aa2423241bc063106d359e36690548f3b0dfc3ce4d63809a48da213c1f3084d357e03c90b89ab301347e64d5586be427c84d84f90e3e057c33e8123093d354622385029a9b0db486192dc9a933bd43f982369a8721f43f2910c8e3f0d7c38f4d3f86861e1443a815920da3e7a69dc347023a19b41554d37835a463a66ec4f51d99240627c909f2136057c15d871e90e34ac4436c74121e5217604f802f21891fae05d81608f47449438f45a186c216823bfd1310a051d9e3308712814709ac13780a3205d1d861a28f8305511d5e1a281851f064212363c3370c751a7e302869f0e551a561a1815b0f1a21f438245498d421ba2273c5ff0a65130e3b0816088e71a7c8ae43038aa600ca165c02d0a76159404288770eca1d8c877914b071a12ac01e42c985960c0c164446f80861a54916443d8a76483c36991fc864714dc48041c587e210f20e1c5531bf106fe87c82790fdd05962b186c70b3d038e14f8180814b019405240918efe06a2044c2b7035501ce32f8714802b0054071405180ca21b201dc1e707d90056048803b011201cc71881bf00a2006c0b280151afa009c9498d711c82392c2ba8e5109ce13743d180d1086d059601d808900e638c40df8059003605440e180b9043208d46f680830eca442490e9146812300ec04480731c6206fc02c80510a96006c0a881c51c5a05940168e3100b213742718015010635c43b18cdd0122392c856914b0aee3f6c2da8e09036601d424e86be838b0fcc89041bf877a0f146fa4073811200ec03983e107b638d429e8e2c80e706fc0398d9906fe02243ce8e0900ae01f400d81c51afa11c4720842301f107160df831d06fe02243ce832700e609a400c8e0900ae01442bc803b0a96006c26e81c322e6021471687650ec643bc85691cf0646391472085c30c1a14cc1d7862708561cba0dfc37f01121e74704805700a2006c01d814f02a2005401181c322e605b47168ded0a920f6c042876522121fac8a34089802200540238e2d07b6004400a80431b6601146f680471c5a006c3ab8e2680a300ec0288089077a1fcc2374089811238e20b2c0b9043208d42618dec8113014404480470086) (ReplayFast.packedGroup 6 0x2a8251eca3d05d229b2979d2f302c150965218ab105da2a52a11c4b9096a3292835c35520d54ace1a88161213e4acaa10c4af094e32e2a0fc4df087d50365af834117e1440e84d909f041a09dc1b09102a6af025c2d3940ca69b133c3174121a726005e9008e168023005c008812085870d6c16146538ca64d5a857c445269942ae1a990ab215d507627584ff22561c44878913b061e181439853af89d64eba9a2c0b30bb64d146c0541b86a60d4457052898166176c9445281a5024a92a0cc4eb22761c52a0bc1bb0c1209b29ecc3430f0a21d46be870501524f62151c64105450b0e84f87c5010e057412282c29c13368c7048882a82b06b40668268a827434c38254118cfa17c4395540f82ee30ca373c54b0aa61b9aa06c1b503fd502e2ad8672a81301d487c5327856e4c9a3e0c7c116222c1c1718b1ea80f0b8c62e52d1869a4b42a02c2ef05e6332aa01c5e30cba1c4a0c5c18b012607da8acc35722b1395e0d082ed1cae41aaa00c4eb08ed4e9609b93a4a7ff199c92653fd83a63fb29fdcfcd02bd095e1b08256a7f32d2c0bb8bbaa7d70a0415152bd86624fac95e53f78fb64d729fac4fb1aa94fce1db807aa7e30cdc38253ef8d36116424d462b8b0618aa8f7c64520ad34de1b081ad06be13e469b91ef05b14fb69f68bbf0bb6349a9f6c5d70bbe2eea9f5c19f259f0a041a69375259e0b129f4c3490ca21c529f3d0a126e94f961a4832ca72b4e540ac52d185c64b4295ec2f106de1f7c3ac90bd257a1b6a9f1c5570bc90a8e19d82a29cfb05d473e42a385464e4a9f0c36309fe4f5c2ff87328b1b17d42c6861ca7bf17842f18e4aa7bb1a848e153db8d461cca9ecc5cf04754f5e27f85331c961814399462d8d6a470a149c62d08b60a4a9eac2e326e94ede9db8c33277230929dbd3d527724eda9eacccb05ce31c29e9c28f05b116f613a81ad06c216f2627c4cd189d4db61a9936c88bb117431752d385020b8c9694fdb85c63f6a9a5d09f2136440a0aad34b02a94efe19893bea7a30cd41b753cf8756100285ec28105c642f286bd39321ae49aa9e6c36f2797430c9c953a78f0a4e9a9e4d3931a0d4f161a193c4a78f061c0498200a78b220c4458831a71620c29e1c6a90dd901ce27580728547044415153c1851a0b6a9dfc353277b0bc41b653bb824619f441053b985c60bac62d516b86ee45aa9dbc2f119314ed604e814ca5bb0cfc82a92dca5d3189c35d463f86c64ba231ac6350c7e14529d9c5790a654ec61a7875d8eba0dba9d7c65f0e214a2694490c525b94eb61b790a11c2d433e0d690cea2d701948b584bca75716c40ff53a9a7521682766c3631d994ea61908d36a74f1f749a9538b86864e2a9d2c28d1a6d4e8e084810d0ea94e860dc8268a73f0a34196539d8ee24e3a12bd09f21361dc4190910284a7095c1828252a7371aa409f8867250612829ccc6110e094e5e09f84fb23854b469688820a72b0a7c7cf5393867604440ac50d586861e1443a90d4a2070d7c8815391a1ae380270bc3571c2d4e3e43990c6a1ab35f486a87049f133e248cb538d8aee1b0a91dc04d24754e2e3c2887502b24e2614e8f9ea2b304b427b82c722b2057a85ec369217a0a829c3c34d23894e1619b91c48f831f0461282ef18e11f0617282e918650a8e3e082a2a6af198c2994043808a010c153464fa6ae1f6a325c64f0a0e192a9c1c333043d39463008e5084470ccc111538185560124154521b8316486a480c35912021e0a9bfc4f906be057a9bec3470cda13ac38c537b86be240297dc35f25f54de63b887daa6ef426c8cb5375869a0da29b9c5510a9a0ab29b8c3ab25e313ec978536f8be202ec13652a5a54a09b2290c5290a421afa9b6d0ab0e414a6e109929aa6d705c40b7826aa6d3102412c5367854e4d6c0cc53658aae179a9b1c6030c1214ca15fc35909f21c7c15f815ea3f70d1c33091faa57b05d495e536188b613a29afc78b26bb0ccc1b75077887610e420490768ee313e41af909f21361dc2945c36325154d6e153855b05554d6633e84a4a6af426c38f5355a18a088a90fc119243d4d4e1a9836e843b081410e53518d460b6a9a7c3431c014d362c8861ea6970dcc4444f07850e367a3a4c7490109075e0eb8fe49dd73bfc77581d71e0d4d262668478a68f13842698478a68b1e243db8220a6873f1c82053198aea4c629a0c20d04ea08e2999c5ff26654cfe2558cbe9eb3072c7ac533d88ce1b6a99dc3ab093949e609d9278a67336a42888047046d4cde2c0860ca66b13fc398872f0bfe392a999c60510254cc61a2866b0bc61c4a8f7c67d024647ba997c107265b0d0c0ac532b875a10e2994c4590d36195448c532782923e3a992c60b04e546761af84f9233a4a7a2dec35f0b7910c621884a0a3bf0d0c8ef5323850e0b5a990c79102bd4c7e6a78e2b03b638ea98ec4e5087d4c6e7158e0b039e353a98cc5770e654c5e0919304a62b06841768fe2a6270eac988c4fb08693a5627d8e94a61f06847fb4f53868605643c68f52a61b119c42e44e789fe1a7c2738730a61713dc1af8cdd025a4672984c35d215d4c1e1088eb0a60b041c0a64fa59fee3c2c0ea8fa4a6070a1c35182d8a13b19f439145bd841a09a42de80bb0be2427497d530180d61fba97fc5750c19427684e929e9d4f0d9475352fd88c640fa97cc4f51b45))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac2a8854b0a9e16b477f8ca11df230d45848f251f4611f4083867d05d2309c35486a318a631947dfc4f524da220c7dcc78526593e8e2a785ab1df2310c3708f618a963ee2792c5ad1df22c2461a86e10b56153c6268f6125fa31347928c429ec316ac77c8c430b5a2c2461a8fef1e4b0ba461386a90952314a77cc6e10dbe16ac2a8854b0a9e16b477f8ca11df22cbc65582ef1e4a47bc66f4f2585de415c22f82ef26e63c942098fc302f6473c3f690e71ec219f436294a9097613c4a19926c9ec311f40838f6109de0c0484a4f618d8a1312792c2ef20a13be637086df0b5615442a5854f1f463fd4869912526e63d84792829b07b6528477c4f259f7e0f4c1ed8177208a3c945c880e920993d8637085510a9e4dcc7b086e105ca0a6c63986a9208d4dce81f829b1f95449623e8f2705ca31cc354912502965272892c47d07b6052ca5250d38dc2152c2a78ff505de3ee2826c0f504753fd62a786e10a9616b45908ff5209a2c4c1718fb8a09b1b842a5854f0d52411c14d8fb99f7240fa7b0c3d307b63d82823c54f0aa23f2ca4783db06723bea7fac5ad1642153c36f86e10b5615442a58eff194219f47f782e316261aa43518b4316aa13d47cf90d324d93fbe37086df20ad3e8e37086df0b5615442a5854f0b5a3bfc6508fa3196e2cec177903f0a961b847dcc3d307b641447b0c4191e5241240748f629e4f413481e83d307b610648238f2701d23d827d1c64529553bfe3b393af08ba1c4c77f8cc91eef32ac7a8c4b3196d3bfe77f8b2f1886337c5ce82ef022205dc0598f7708de3d4277fceff29262cea77fceff05de3fd462c4eff9f460d347f78eff1fea3ee27f7cfc11f6e118c6a68ba89f734fe462c4fa39f46322c2598c969f471aa47778fb91dfe314c2568c589dff05dc7d193f89ddf0c3c188839b1abe0b5a650c5ad0a9e15442d58cd319e64dcc9e58d1124ce318c7778ca10d5234842568d269ddf2d4c1778cf305663fbc8928eef21da05dc77f8bc50342306c13b90089fdf529c1ed90ed1f6e072c7f753cb99e612cc69353738dbe16ac2a785ad19a633cc5a994a11a2212a469086a919420d34174814b26e60cd463193cb06d13ee67db83c11f7152b67968f050782357c79b51259e3a0f0478f4f3189e6140c892871e9de73cc414d8f1c9de33bc41e08ef2a9570e1c8384fe1a93a118c7a68fe103aa415aa4ed49d1e6952a667a86a119cd529e1ed83cf206a07547e254a5a94a3bec0e48f28a94b3e9479a8d5f07823d02a51c5df17513d0e034904503aa3d0aa4ad495211552860a5847c9feb12cc6264fa389662ea2784cfa31df23c940e48f089f473fd40ea81cf1f453fd67df81cb1fe93ec60ea8fb0a93f052c7a6532fa65e11f23d1c4f10f4552767e581d5207d526e034908305364122a4cd0511fbe072480354978d5243b2262c46309895256231906ea92712cc5a55491a2ce192aa47cfcf07823f2aa46d32d2402057aa45c287249945fe19b85d922fe4d72a31c66128c552263ad8828a807181427f8434a6d716941fd50ab86620bc4855535386624ef28c2c6f3040a46146d1529b8676056280ed01d07ba0f4480c42cb80b20b2a91bc33526a511761a4940281c700d407140cf819e4a6a148c29108b9180e3019236864f0c9c00a85cf062a08f2051d36b01454b1627c92c4a5330d6494c5089868a4222a3ec33528f9521e19f815aa47304fc91c5269823a49a29a9c33f26a5340e8868a7e99c7340c67584a719c5340e25684b31a055216a4089b5094e26caa41c18f054d520625684b3139d51fe6c08b7aa8fb25dc0ad445b822a116aa3dc4f109e613bc56c4bd597aa2fcc9858be8a8f3136c272843aa8ef02a40ab547589e234fc4128502a8e713ec24e541f89ae507a77bcef70a0551c62c38532a8df32ec2538cc4a8db0d449ae545785aa126a80ed01d078a409278ac4f128ad3c4678a8f0f07863c42a35c517077551a626f84d108f5519e19f8158a8cb0cd489a5463868e1c62a19d43311111e8e3d18502a8c30cd48c7545f89e249b2a2eccb1096632f2a2bc33528ad516e18c830f05515166278945786a644d2a2ac3530879514e26d84e5086950bea178478a6a70d0c5ca5255866e4d4a22dc45b24a951461a7935ca64704fc991544f8a9a1544154544d8d061a3c6615439809a50e2a25d44b095e12d4562544b9596129c56a5449868e204c38c542f899a50baa23c33525c143de0b690f6a88b329c25c8cc2a8870a1c1b182d6a4ab0a2492a4af98a2e2be2a20c11d054d50fe19a943d86a20dbaa1dc1072129509e6c08b92a84b31dc70b8cc4a3ab0cd43ae50f782de07da7dec7851b013e86a129427149a0bac5204f9d86c61ab49e94f23869e4b7277bd0f702bd3bae37d828723a9076677b8f9d1e4607340ec8eea9f3b3bdc0ed81d11dd53c8e77781d31f393bde77b8f23039207547754f239fe6072c7914ef79f7a3e840e78ef6a8730d14023804b1cf150de1908313055d3f960c8854d0ec13bf6a1b8fe31fca076c77e5437a86e3c540e88f0ca86f074c0e7900ea843508466184b5196501c60378071264550d65f48e1717a950ce4018502a86306847f8542f89a210d2a16cae9096a2b3275ac3371d6a4baa860c6c7066e4302a15c4f306a2130aa14c4f32145508ea118cb9096632b2a13c2f505d2) (ReplayFast.packedGroup 6 0xf0483a41d5871a07540bd8ca10b5a153c2a885ab0dbe15dc37086c507360ce425f86a926021d4c1e9806900721e7c874830d21051e7e7b0817a8ea7111483344bf830203d41c6418183aa153c2a585510dbe1b843a987cb221206048288fdf20de12fc8454181871a1b8436f85350aa2153c0bd81d50ea61f2c884902107a606023a9c17b0a9e152c37087530f3e41bc1e090788f3f1d4c0ea817b1942153c2a886df0dc21b14a4790210782410483d85d70c91143681f90711f963e542868ffa83033ed401c817f03023d7c074949a8ea715dc2d6838d06721aa498085ab073607542a886df0dc21b147f68f8f202e3ed4819850d856e0a6c17b44c58c9a143493044bf807212421c6c1d502f632842d6854f0a9615442d585350dbe1b84362838d097e13147a68efb1e52192601c84630536524424844c58dc21b7c29a85ab0aa2153c2d68ca102f607542a5838d1e6a12fe1e783db1f9641c481f86c500560a6c0c0830d0f361e7c15990ad10b619242869063073643b47fd92611f2911be8b38180871b175c7a583db20dd07560bd85ad0a9e15442d585770dc20e340ea949d07b60f04a528efb0d5207247d28f4100f21fba0eac1d51942175c0bd85ad0a9e152c2a885770dc241bca4c83c100d61fbc83c86a906710e360ea86e10a963efc65041d582f632842a784bf071a075407b8c3e83ab12fc07b838d02f632842d6854f0aa216ac222806903aa072479694ad1e0a0f0435490ed1e6d0e361c6846f098a05ec2a786df2942308c65d8c3905ca31dc35484a9198913160bd854f0a96154436f8f272942308c65d8c390ea60e1c14f814b1efd12fe370901708de0e340bd854f0a96154436f84bf098a2e543b08c3905ca31dc3548cc5095232eca508eed05363c62262c5510a9e05ec1c6846f097e13146118c3902ee0b947d48c7707821aa419c8faa898b15442628eec897f07541ed8fa888df0e340bd85510dc211bc57784bf202e0bbc1748b79170e499c3548bad09522eda25fcaef02f6153c2a585510dc208ec58784bf01d2402225fc54b15de1b7c2a8876108de0e340bd854f0a6a1b8436282ef05d230a43548c571f6a40cc81081d508c60f0458c84ad1e3612fc3cf4b0fa0420f4c8154aef88de0e340bd8ca10a9e154429a86df0dc21b145778b7301e22c3c61e8c3f888a40dc1ed8f20987b0bbc1748c3c961f12cc5874c3d98ba3c9464d4b738dc21b7c2a8854f16e603d47f04c238aa21b7c8b94b738dc21b7c2a8854f02f611bc29a86c501ea2c3a5b8d03507b63c7a58cc039030512fe873885b097e192c241833920f52c3ea4e83db1df63ca47a6803905de192c8b3818295df03dc5778bad09662efa577cbbf0892526c9338b7888df32840bd854f0a961544370846f098a176c07880f7088a3d0a262c17b194216b42a7854b0aa2176c80f90111f620f040e48f17204e3f9ca4b833888df3ed47e583d307b601a407a8efa871b05ec650854f0a96154436f86e10ece4ebc22e838d08de02cc22285db1eda4204077903088df11bc5d38b7308920bbc80b80f7293511be23782ef09662dd2237c387207d0e361c68b8b09662e3a1c6c38d185e05dc9a2438d8bb60e1c7e484b3281d05ee65085ad0a9615442d586e1161e05ec6578b190ece4ebc22e8c2d194a2e2408881770166176c7bd846f1ea905ee5878ca10b5a153c2a585ab0dbe1b840bd8b33275e11745948ceb15dd05ee37086df0b5615442a5854f19422c3c2d6838d05de3f0c37086df0b5615442a5854f19422c3c2d6838d16e20bbc0bd854f0dbe1b843629057098a40fa5b8c2ef207e414480b84470832526c0778f628ea73f042318fb6871b14d43628b710ece0e3459982e9187a308a1c6d057207e3f0c7d180390c961d4c1c64c3d8cfa1aa43518c3e96e3311c9d7845d187a2dc4675c5db292930fe3b382ad19d633ec08384f5066a49b48468882984732143b38c22961f32842d6854f0a9615442d586df0dc23be477f8c3f161e2c0c7df82e918452c3e61f86e10dbe16ac2a8854b0a9e16b46508ef91dfe3fbc58782e31f7d3fbe65086e10dbe16ac2a8854b0a9e16b477c8ff51dfd30fe65086e10dbe16ac2a8854b0a9e16b477c8eff0cfa1aa43518c3f1fde3fd459a4fef8cfa1b8436f85ab0aa2152c2a785ad19423be477f86a90d4630fc7f78b2b1feb0bbc7df4fef8dc21b7c2d585510a96153c2d68ca11df23bfc33e8eee987f31247778c3e9dff19f46168eff0d4632c4553871f11061e1443a926b265e329277fcb19185a31ac1728fbe9df33be49338eff19493efe2eb90509df30ab40838ef89e4b0a1c8ec4eff8bae525277cd32d066e4e42777c35309ea4ab492a4ca18b5a153c2a585510b561b7c370867d1dfe328477c82ad020e3c947778b2f19560ba464086a90d46339c7df8cf49ddf1b8436f85510a9e16b42d58ef91e4a3bbc8b9949d1fea2d0c2548fee9feb1aa45898f35079e418c1cd90ed1f2a0adc7fd4eef9dde1b7c2a88ef9055a1b841ed8463293d3bbe77c85ad0aa20f4c1e083db1dde3fbe9338b3a9ddf154477c8f251fde0ba4777926719153bbe37086df0b56154477c86a9050e0aa477790751e8203d48144f259ec23c927f7d267196d3c9637086df0a9e16ac7928cdf1f474bf482b4f618dc2153c7b04f258aa2499c77cc6e10dbe)) (q (ReplayFast.packedGroup 6 0x171c6e9914b0dfe139419584db09a605b47e38e3306fe160c1cd862b0c920fbc2ab8e2f1c6e1e862098e3e8d8307bc0f281f3038e05b441d8e3b1c1638ac3608e4f0ace46cc72486ff05f61b6471785a323ba210c71f857d25be390c3098e368d83159c36785a30b3e477429d8e3f1c5e192496f8e37237e184c71986978afe390a324c6ff0dfa05b41be855d0a6515be2b285671c2515ae7498e7b078a358229ec53b0a723a12286c8050f1a3602285c4470bae019a262c4630a8a1932261c4850ade1a5a260c5670b3d0ea6031848b075112fe2ba85b68123159c048449586a20cc4140836905861f6a1fcc5f708790ce61a884f32269071637d8ea6830713cc261417b8fba038e3c28875225a3e7a030c2eb26e900d601a8547030500c600186df0dc21b142b5803100c2038c0bd81ed01e640020bdc6e100620c34071856b038a05ec0f583db1e150c3625f853d1e8105ee2b590f70dc21b7c00183bd0062038c26081c5038e05ec2bb86c506fe0f6c78587cb1e9a357c03c8efb0d361aa48c486490a66180c10a90ff0e020c3c2f580ed046d07167fd81eb2041038e36286e10dbe000c2b58031038e0ef42bb80e320e240840fa81fb097e3cd47e5906300560e6c18682b71f29038e370856b00620ef41ed83c101c60e6c7a081f507f1038e370856b07b6071407181f30a15071637086df0ad60f6c7a681f52065038e36286e1000615ac23183db038e038c14d84c51dd207d47c740e38dc215ac77d81f51f6901860e383bd088213041eb81f303da0ce41cd848301c60f4c8388fcb0a1a3e543e482b700c21dec360830c81c70f4c7fd40318ad61b8401880e3038a0ef41e387a1073612523e5c1f303ce3c2a3d0c7f703da3ff20e2d00103d640aa071c0310ad6071c1de800302f61b7c37081c50fee01040f9923501c6526c841845f0d8a13140a48f9681c700c437081c50fee15ac0fa83c701c5071637086df00621f2c3d0856b038a0f8403481f1205507160e286e10dbe00c43e587a10ad63bec285c1f11e35131615b82f70f921314856850a8f97420c1f081c51e991e8600186e100620ef41cd87ef056e15ac0e3817b0d8a0a6c2a387a1246a117c17b84c58f961f248bd90ad09891fbe7cb83e1038a3ba23d0c0250619125624a804b00820532018c3bd0f4200c40e283bd073647b23d0c17b073100c6918856b0dc21e840fa8f5f0f4215ac0fa86e10ffa3fb43d0856b03e607d437087ef00623ed23f7c7a10ad607d437086df0006071c3f790330d8a4c9c18647ef8ad607cc0fa91f68f43205c37086df02f6000c2b581c70ffa238c40783bd07323bd401287ef09221e8416f886291c70f3c7fe4863804a015c03f48178dc203dc78d4811a2823f4a3fec1ed03d61ff2407cf4d079e41ea3fecf1b079e40a23fbc7f7079e0f8483a47f79e8a0f1c7a047ef9df60f3c7e7479f9f4a073c0e48efa87af0f5c83a83d320c51bde2338b0487f30fe4814456b82f615dc1de85b68a7b0f6c83144c189823cd41e98f4489830f841ed9066897f0f041e78f3487f30f0481043d7873e0f1c25f418191c6239c17188de81c70714814403b83923fb2001c17b0aee1b8401d800301c6060479481c520820f1c82483d7202d06062bb83e10ad5038e00183bd00761b7c370905702f6071c0c0804b009a01047c08fc31e52038c1e787a120820b7c1cd8d991f2106060e383bd0aee060479483e1079e4124820927d0a7a10947b190511ee2009c029807f0eca44240bf83f8830307d480b40038dc2000c794818102923e421f8c2b3215a3f4a0c0c6e10076000c79481c5208205ec36f905707ee0fc42bb86c50b6e07b47fb85732455000e37081811f2201540018f63004e1304040456b9b164122260c6e103023e442609041090e015492140038dc206047c884c12082121c02a803b0ad63dc48a887f70ff21ff48d482b10ed602040008003000a071c06181310f3e090c15992ab1fed15ae370803b246241240c08f910982410424386df20ae05ec36287ef07e20754407881722961dac3a986f700023fdc2b581c704ce414a3f7c6e1007606047c884c12082121c02a85b10f3e3fdc7c290168f3f1d4c3fe876b056a3f0c1c690168983060403e803b23da12521fccfc303f6405a1f8c45f08ce48d40258f80830300ec370818120820fa41cd41818dc20fc40c08ff687e31b8416a81eb202d060601d86e10aee46f40c042b580560ad21c6c22d1ac506060c081c70396405c7e18d8b1ac62054824822d20a2105c7b1418180b2060201dc6e10076405a0eac487098106060a288611f0100ee370903f0dbe415c01d8f291ae21fc43b5802d030207547c8805501010756370903f0dbe415c01d8f291ae21fa48a5818103aa16c416a8ff700ae40fc8e6905683ab0e6c820838d03d6075201dc1810dc21b7c7d1903f20ae05ec2bb86c5202e00ec82483d787f2482a01dc1f50a8a00ec24183392082121c7c882d51fee0f5c3fa90ef239e00dc20980391f0241444318fc287af0ce49a1403b87ae41042608811101e43bc8a591cf0ea6104c20a80391fee41447b1803b1f850f5e0fa83f107ae104c82847538ae645a21c6c2d503ab3f1c7fb41818dc240fc0bd8577077a0f6c794920b202d05ee0ea8181071a05ec2a786e10ea603d425f475387a60f1c83144bfa0ce) (q (ReplayFast.packedGroup 6 0x1394195855d0c56396c1528db900524b8a1d3c3dd07a2396472d85830c91059608280251aa6383c02b8dd503ca07c473081c7236e1eac85682df10760e9c1f281651cda0a944308db8874f07940f880251cc2383c0e38dd5236e42b441d8567020a354c11783a71cca0f8c8da43a98dfa1be429d83dd0b3e0594362940b1cd90e9e0f281f1004a39840e381051aa608bc1168e651b0610641f285371c1e37548db90ad107619f42b384250b3a10cc03fc60f1cd100960f281f1038e00941d483a71c32015c8e587ab05be141c73d802d00fd141e0e381f11c32472c3d582df0a0e356414a859b8da21e92283c1f11c32015c0e3822d223a36321d3c1e5004a0ea40e383a707aa141c70e85370c1e0f942e3450787aa1b3c2b183a9038e015c8e587ab215a0b7c41d880f0f4a0a5428382311cfd141e1ea81c71ab208b488e8d908917385470892951c250e9e01281e50752071c24583d50a0e14dc1d38e1c8a0f1b3c2b1859b107642b42e383e32396141c70f45c78ac61b3c2cd85c700ae124a2e3c84105be20ec3bd8dcf057612248dd448b8d9e158c1ea83a71c3a373c70f85370c2a0154283859f107621048a582df106e08c4245450787ba0f44245c4331c250f5637f86f907a90e9e02b83a722dd10ce2bf864910c50ea60f88105038e35846a58d450d9e0ea421983ef1ad215fc6ad83cd107110ce0e391b7215a20ec3d4881d05721b3c2b3859b0a0e48121f7c6ff0df2183c6b283d5845e4d921d4c1c7236e42b441d8567020a1bfc37e816d0c92355c29d880701ba166c1ea8d5b1aba0dfc29985571aca183c044c4231ad100960f281f1064a0c7c16b8105038e1bf437d8025011235846a58d451ade159c2e38583215a192435d883b1aae1b148a1408986fe1bfc272832b09b6134c0b680891c32373c71180550b0618ac324855b1c2238841d48230811302242c18ebb1bce171c1d3c7ab00030b7c1f2800084630f748dc408980ae0dfc37f86fd0df605b432485330a6a156c11883ef01120e9c36140899bce3b5c36a8088874f159c02b86fd09b61bec270849f0d761b14044859f1bae37941d3883c87df08c473d84811d710ea63b283a7a1de35c2118c3e507b639ea012c1e503e20c9418f82d7020a071c012864903de10cc37e86fb074e08c46b08d4b1ade355c15b86bb0a761b140d54231874e0ea411843a78dfa1bec6ee8de71bb2375c2b786c30d76120c36283a723ae03721d4c2b7075220d42e38e9287531bf437d87a90f560ac416f91bb010a120c01686c31d1108c637e86fb1c32384c7118e110d7614ec01686c510ed009608281e503e2071c2af80251c32352c6e78e1307a20ea4118876287530f4400042f9907608c68a5839c804b04140f281f1038e00942be8ebb1ade379c74f83d10b8e08c43d540258abe041421981e503e20c9418f82d7038e1bec2c48025056e35146ee8dd907a20be435e883307510be626d84e10939009626d84e1093a071c2af91eb215a20ec3d487cd0a2e07c408286ff0df21bec35e86c509160be412182750bce00941f78d611ad23594407c5370c1e166a012c55f020a071c0128d6123ba3592012c5170abe220401282f68917157c08281c71d26122c8d98ea30dba3a72245c3e51ab50be637d86bd038e157c8f590ad10761eac16f87a90f9a0ac40f8810505f20ea21f7c105038e0f4417b856b052a3562012c295004a06721d4cd451bba0f448d98de90dba379217cc2f9077a468217cc6fb0d7a1b1437c83a907de35a475b83d123760be46428eef190d0fbe37d83ef090e32521f7c5f7090e32421d4c48717b50796192831f05ae04140e384db09c205b40ff855103ca0fbc2af85a70aea15e425283a91ade39bc7118de710ca3a7a1d4c433063e0c9416b8e2b1c660ca418f826b0df60ea46e78e1f0576122c4078c950bee32421d4d16f0f561fec1d48dd2901f2f845ed868117c50fbe0b68325063e0b5c08281ff0aa2079437f86fd0c920fbc29947799302259c3408978884b383c6ea8e5b107239ba1f7c37f064a0c7c16b81c703de0fbc2d887791aa6383c6ea8e5b084a39623bcc4db09c20dfc25287791b9e384c71184850576259a3bcc37f03de136c27084a50ef2379c8df8dd88ef30dfc37d82b71302259c4bc86811ade3a7c7448425805a4b8a1f7c4db09c20dfc2528325063e0b5c37d8961136a272c3478e6f1c460adc6f341ef83de355c1e78e7483df0f041ed8d5a83cb1bfc37e84db0df615dc36192d70a6504160f783ef101e04140f285830c920f6471741e5879a38ca082c149101e0fbc0f281f3038e041426d84e1094a15bc192831f05ae0ef440b83cd2232396c7098dd91d3e210c15b84890ef2324c6de84750dd504160f28149101e0fbc0f7803f038e05b408283df1c6d0eee1ec83df1ced04161de806d09b6138424f83bb0a2e157c1bf832909ca0c94212814b020a008c053922907b23a246eb8e111cb236ec244877890c7108c73b48438d9a1b647374817879a0f6473a480f83de07cc71d43ef83e607bc1f78e3a8d8305246ee43ef8d8207bc0f281c707dd1ff62c184990d851fde0a38dbc8fdf396c0328e0e8f9338540328e8e87df42b47058e2b0ace171c6e983ef1c9e0ae47e98e331c56393c367803f0f9238bc2ae87cb87d60e623e4c693028e36d21f7d0ad1c56) (ReplayFast.packedGroup 6 0x109637f86f9084906760d386ff0df206747598425845e17b21cdc3bd073615aa0cec1a7062e0c942178a0d033a0114212442f845a109620c8d8c834f015c08281c70dfa1bec28b855d1cf600b40d38e930ad615cc21291eb05661b0c241842e834f39ec02b81c70dfe1bf437d839b09320ef436182b3084a47ac0d3856d0486183475b4425805a4692113c6fd0df61ae435d84830566089a1f7c05724fd0f0e00082170df21bec39c8ebe842f079403f84db063e0c94270816d03e215440b282170b4e15dc2d482d90786126c37d83e307de10946438c7d0d023b7a212c6fb05d632c4a268ede87df1bec6418cf919d21a3c76f43e38df21bec39b43c5988a31ac61682e719590f0e0b6855102ca0f3c719421782da15440b281f103ca01fc01281050dfe1bf43248533042e39d401681ef038e1bf437d83c507861b8475143c59c263a7c8e587ab05be36ca10bc4db063e1bec19284e1042e0f141f182d91c9e0fbc2d889cb12c21a3c24d89b487df1bec1f784250da228d2212c4db09c21a3c341849b13f90fbe192831f05b2136c37d84e109361de21f1c217078a134c27083e30dc21b7c2d884771366118c76d43e38dfa1bec1e1c6b9027e1aea113d13d0ea5085e0e386fd0df638442b982171d12089c35c86bb09060acc0f78fd323c600f2113c6e11d19085e70881c723961eac3fd83a483cb00040828d6103e2353a0b2c6ff0dfa0dfc9d9400180fe0094082858b03fe00040b28d4b1aae079402e8d3d020a085c0708d5c842f041420a80d71a71079608281e51ab6159c0e386fd0df60bec41d90ad22de47ac6b782b30ff9079617d83c300ca20ca0b2c001020a162c0ff81c7044e059402c8da707a2159410b81ab87a201644194165844e0004082858b03fe01fc01281c702da05947088e7500ae159c0d591cb215a20ec1f783e31cee108c741880f03c90fbe2b38217a3ba07961ea8e7e835739d437e86fb1d12029424c8583073614d436183bd056606aa0b2c227020a162c0ff81c70a760f740b290ef107a168c2cf84c10ac215bc1ea8e1f1c3a108c30a8e1482cb071c03f822702ca0f7429d81e505be2104260821683cb071c03f822702ca079410bcd711c4105961ee853b038e05942b191750b3d05962ad83dd0a761bfc27286fd0656136c269816d02ca0dfc299862b0abe167c42082df042d05961ee853b005a384c260884105be0592113c6d900fd085e71181e580ae08c2052c6ff09ca0cac26d84d31d1239d4014c37f0c55000603f86d900fe04142c581ff0002079401481c7014a085c29b853907aa3b1a10bc02710ed00a601484750a210296082858b03fe029432486f90a6e14e46c98ec7045a2be2052c1c700fe04142c581ff0002079401480a507a2470426040a587a202940138d7b045a0a947109175109502962128877045e14e41528e208053071c0528db10db200a41ea8424814b0f4402c839f0c92162c08281c7044e100410b83d100520fbc6df87f3237e37146e685370afa02946e44227844e03bc1f744259c3a14dc43b422787a2089a1f7c027005235da0f2c001020a162c0ff807f1a96041432481c7079a1b648df8d6f0afa35a41f791c8800319242af855d06fa04142c581ff00fe071c37f84e50656136c18f84d30df60c940b680011a96356c0b3862b0afe0b646b78d690d9e0ae41f783d5194625c46b285370b7e203c41e92170d120ed46484001820a162c0ff800103ca0f5474b41e58002071c03f81050b1607fc0f2855d06fa1bfc272832b09b6134c0b6862b07aa387407f805707ca3f5a000c1c70002136c2ae816d06fa134c37f84e5065618ac324855f07ca210c8ba91dc8003071c03f81050b1607fc0f28e1300020f946db41e58c920f540f28e131d2e015c29b860f1d3615f42128e9e83cb19242ae837d0dfe139419584db09a605b4315857f03ca3b4c30780fe83cb19242bf81e51d86387c29b8057084b0f9424941e58aba0e14307861309163aa48e5927d0f56364416f802702cb0f946d9407f820a071c6a98e0f00fe396432481651cb615e42bf81ff1cc239a40f286490af23984212800180022102212c6490af239841f2842482cb141c0b28e608a0f01fc72c8649020a354c7078057038e162c1e881ff075220cc212cdb703510ea62af83d51cca183c734857d1cde1b3441991dc80ff01fc72d81651cc204146a983a7838e0b2a0b2c1f11c5501fe37f86fd02da0dfc03f8e610aa24eca03fce0f02da00940828d5300ae01fc737857106fe071c2c583dd03fe05942bf8e690b8e456c0f2c60f03530f5473241658a7615c40828d5306ea015c0b381c70dfe1bf437d816d0a66155c2ad818d1cca39b41d48621107a20ec90b90ad0b7e06a473482430c1901fe1bf81c70dfe139437e832b09b6134c37d839b0932160c31583bd0d861ae429a85ad05661b140d58e60804b04140e3831f064a0b5c0f281f1004a354c7078e611baa015c2b381651cde0e9c2128e590a0e14ec37e86fb22b6167c36283d510fe01fc73245c780ae141e42082df046110960828d5303e239841d380570dfe139419584db09a605b41be855d0c56396c41984db02da0df426986ff09ca0cac2ae862b1cb604146a981f11cc20e9c2b381c70dfa1be44258e6d084a0614117940b1cca1b148ee442589b605b41be84d30dfe)))) (q (q (ReplayFast.packedGroup 6 0x3ec0008629032a4d1c6e08465165204cc1ff400583de03ec0008005026a39ec6b08059035207543148dc108ca05343a78e611d76073c16a8e1883ab06a40f781351cf600146b0802d01f6000475c84631ae21fa43f687f12296439c3b583a503aa3aec6ee82d51c3236cc73041a983de04d436281951d721b5c7304135800a0e7c37e84db0df6138409a86c50da61b340ca8d6b1dae074c7ec8e20832b156c16941358aca001407d8001026a355c0e98e111c5e09741ea8e831cfe0c8c41d914b074a0e7474482d51bad04d609a856503de001498f8d5307aa074c1e18e0f032a39b41e4860f04ba39a20cac0010ab6386c20c8d82826b15940f7800501f600040ed81d10db24c7c6ab8d4b054a04d42ad8e1b083234e209acd57073e0ffc26984e108ee35ac231922b19c2351416a86ea800b000401f80050ab618a40cc8195026a36d41ea822d1b8a10646bb4195800203ec0f780050c52156c16981330aca1b1472c815303a2384471781e91d060c8c41d914b073a375c16a80851d1104d607d800103de00fc00286290ab60b4c92f829502661f9c3f4914b0fda1ddc92380091fa104ce3628e7b1b8211940a48ddd090e48ac282842c820712143e1824a800b07bc07d80051cf63ae43608e610dae1514243842d02963702002c00501f61594081839d1bca000473681d11c42392416a83d503d23b1c0998ece820703ec3fd88411cda074436c8e211c920f540f48ec706463b3a002c005020604d407d8565073a1fec42084e1073e136c091849d0da61bf418f86fb064a0b5c361857d032a07447348e2b064606a20cace1108c648aa09ac0050292373c0e88dd48207001429e80fb0206118c2128e88820700140f784db073e138424d86d309a611dc37581351a0207442428e22800b1b4c29e856509c2134c23b80fb000a040c1ce87f9103a06542318e890c42130c15d8e58832b03ec915410389b60e7c27084d308ee14f4002849b0da607bc07d86eb02060f540f4824107461fec4208323032904d626d839f09c2126c73781351cb1040e0818e4e848307bc37584db073e138424d86d309a611dc1ea81e9074604cc0caced31d0604d624283a6826700fc07d8001062e0c940998135028e0aac0cd81950a2e08b41208d750832367209ac31f064a0b6c6ca825b1cbd00162b280fb0002161416a8005073a374c0f482411bc604cc6ca40058002161498082b309c20e7c26d82d5093a19f43698565088203ec37d87f50ff21fec87782b121ce21042cc84bb00c6141c0a98463239e001409a45078da61594307922b08c63a0c260c1e91c5d12ee00082d50982374c30781e91bc504d62438d0509763cc409a44c19ba60f546f0448b91f618dc59d4475a2961bfc37e88ed0a6616147e38e10885f2ccc59486451605109e16c81cf229110967088e5900ca124a1e8ce190cfa0c7c1928e6105b2073c15c8b1284bb1bfc37d825d266d0a961528d64878739940ed8d6487773acc1ea8e3a83df112c0f7410389c2134c23b84db073e19f424d8e2f020639221d3c4631a010e8e27084d308ee136c1cf849b1d8e39fc08180fe8743073c8e542d380021bf437c8629268e19c20f7c0e103dd0a961ea8d4e842f03a421341ef89b60e7c0008551097e4c72074c329062e03a2081c4630d92121468040fb877a03ec0818ef503dd079637f86f90bc903a607480f50479040e079810282cf059c8b54103877a03ec77a810307a60f0474741039cea0f1c73b40fb877a03ec10b810303ca0a9407a8ef507750a961de80fb1dea38ba0f2c05103c9085e07d8051077a0f940f2cef51cf506ae0288e3a82cb3aa440a8e3682a739fc082c3d51c5d040e07d83bd1dea355a07dc3d900a20f6c6b080fb01ea38ea07dc3d31d4901460b6855102c90006082800103ce014415285870c9203ec1ec83db1ac103ee6ab83e51cf501460288217020607940a9800103c6079c0e3816d034e155c2ad8e3b01f638fc0d58e3681f700b47158e490daa168c07d883c8357183c2118e428207040c028800103c605b40d541e58002078c0f282a50b0e19240ce42a580a2085e00081e31c6506ae2ae81aa83cb00040f181e50aae38fa0f2c0510002078c0b681ab9c66069e37f86fd06fe51c20cec4131c5d054e00081e3020a353a028c00103c604140288d4e810b12141d040518002078c0f38e3b0002078c0e3856507a201442ae808503561b648ee86ff0df2179471f40858002078c7154051810a00040f181031c9214ec0168059038e1bf437c855b046221dc3b286c521de19c422f8050820700040f18e2e810b0f442b28059038e0e9c1698e5880ff1b4c8a1406f8da63a12028c53b07ba0e8a012c76305be452c42087530b46120c36286bc80030414012807f0002079410b81ff1c320f0c36280511d7602140268153020601bc6e04153838e3aec8e587ab05be08b46c680271dea0ef46d9408580a239ec01681c71d76472c3d582df00ae0f6c0424103854a1baa037c8450f4a3ae414a92b880a3136c0d3816d09a61bfc272832b02a639ec1be862b1d260f3c0a98e7b0c9215f475b84db034e05b426986ff09ca0cac1be862b1d261a943538057038e06740288da100de040c0a1439b80ae06769208dc082a7069c0828385005a0e6c0ce8db30eca43bc2128eb30a8210bc0a982a51b81) (ReplayFast.packedGroup 6 0x29601680490a6e001407d86ff0df638cc12e8e130ade015c72d84931d3e15f4946860c8123074c02b809080ff018c01e84230df21bec39e8ed480c700f402485370b1603ec307856101e601fc0528e2f1a9e38ac98f802d01de1674877884105be0f243f38db300c63922052c03d00fe03cc2b080490c1e04cc07790ef0336012429b800501f605b40f281db0b3a20ec42090ad05be07bc742855b034e02941d08e1083df106407d802d03b61f9c6d9823100a6018c6c980d71b55018e000816d0ab618a403141e58002396473687e70c5236e20cdc03d009201fc307856101e604cc07790ef0b7e00040cd8d711cb1066e29b86f903b62d4c31884e109a611dc47f848a81df158430785bf0a6e03ec000883d109216746db81db01de383a099c0490a6e03ec6a98133107a47e2099cd570092000426984e122f6106469c822d1c3619d42ad82951ad61b64231864b08ee528a077d227250501fe02480051cea38cc20c80ef1b0d018e0d38db080930014024805f9d2e0f54719404980a20eec211804507aa39fc761856101ea359401680491cfe03ec000805f1d8e18a40ca8dc50d8a1a4a02fd1cf21ba01fa024c3d501ea0f0a022c0dd1c7d00f601e81331d5100f601e8e770832018c6c4403d9cee00f46c4819b0dfe1be49b2403d800a3a3c0288ea5000201140cc855b07da3aa40f28ead1cee134c37c84e108ee118c57885df16790016002803d0092362471b839f09ca136c02f41e59cba076c6ae80e71c6d01260028049007a04cc0cdc4191d5104ce1ea8e3680c708b471b403d809200141cf86ff09ca136c37d8133007a15442ba81e50c1a10dc13087a0807b01240008413082a00f475983ed1b1900f601e813300921054031403d82660124209803d000a0e7c00084e509b60f540cd8eb303d338740e88e6480c700141cf84e509b610dc00082671afe382c01e81d301a6353a02fc0d7086d012637f86f900be39ec2a8804900c504ce1cf800528a501260028e770092036e20b8d848093000402f8e7b0aa2012202fc0051cee03ec000856501b6367402f87fb108238bc1ea8e7f23a2105c6c28e1b0ab601ba06dce2f007a00141cf800101b6355c0e98e1104ce514a02fc05f1fa1018e2f28e7e807b00f437f86f900c64f8c73f4063800a00f473b80fb0002018c73d8615165e018c099419b84ce10da09ac57528a5018e0008005007a154473b84171b0a012670d8e2e807b012420980630aa2012401e8107000a03ec0008135268e1bf437c86710cf21b1436f82951d5e39742328102826b041c26986f909c211fc75684690335018e024803d020e001407d800109a61be427080630ab611fc09a856508263ab42348b3d0bae4582031c04908260124002800103d2386c03141e9800a38da09ac4131d49018e20984191b11012600286ff0df201249f18ea8809300f40838005073e03ec00086ff0dfa05b49a380490ab606542328b2911e6018a024c03d020e4d1c002839f01f6000420a81a908d22ca41fd80dd026900f600084d309c200f431484770091075606d84368353000476383ed1b250126024803d000a037475480010c523ab437c846303372cf42eb8b3a81bb1bfc37c93e2809300f420984150092037209ac5510002066c6c84049809200042a8813507da066e70d8e3e826b00046c882551afd037620a8413000218a407d813316520e241c5814b026a360c6c98d8d1a721b5402c83bf01b904d6000862907da39947598ec71aca1b5443b4133800a0e7c1fd40858002104c20a80659b8a0fb46bb403d9b7200141cf80fb00020c5c37c832502da4d1c01e855b0aa24d6c6e583fb085d00f61cf86ff0dfa136c270803d0936373424286d111ea2cac5a28063a6d614ca01ec063090e00f46d6857305aa36c2031d347073e1bfc37e84db09c2018c24e82d51b6201943a98dc10ff6210417d40658dfe1bf42bb8533044e23cc36f84631b95018e47a8b2b0a6615dc1fd403d8dfa1bec24184871b5a0b546d880650e4e44fc3fd82b310821b0c17d85771b81001607d8001000a04cc2b2803d0c520654362806322861a4c41d914b073a36b40428dcd05aa3f1c6d840858aca0212031c03d0ab61bf4000862902661594002839f01f61bfc26d84e102da36ec72c8135093a375c0318487073a468447a87f91c2214cc158858524420aec7444135807a156c000862902da03ec0f780051b7605241cf83ff1aae01644308763229611d41d28e88807b04cc2b2800503de0e7c07d80010dfa134c37c86fb09c205b423b853d033601bc742859f107620fc8a587cd073a375c09a84671b76051c1ff8d57085e0e9401e82951d12120c72c847505ee145c88b41359d0a1384269847701f6000418b832516520ffc0a38dbb026a39620cdc133000a0b2c2b280fb0336118c2328e6d1ad6372c36c814722860be46f2419b826614f427084d308ee159400281ef073e03ec00083170df20c9459488ef167a0ffc01f81a9028e0aac0cd8b050aae075473690a71b9507562b2837710961b4c31c883b0d261d142e98dc4835315941cf84db09c2127459b84871baa1b648838da6826700140f7839f01f6000426d84d309c239ec09984771d72118c59483ff0352051c24e8ddd090e2cda0d4ce611d720c5c1928dc1026b0aac14e8b04826707bc73d8005073e)) (q (ReplayFast.packedGroup 6 0xb7c089800901fa02046ed81491ab900f6012802d006e0014324800124760a5407d8ead0a7200f4755804506460592022c02d004a03ec0028649000248ec14a80371d5a14e418b83250556162c2af883d22f619343108eaf0b063a3c9158ddb028e100477a403d8afe16042be8e8f0f9201247574037805a009400286491cba1b4436c8eaf0aee3a92012c0051dea001401b8025000218a432480fb07ea0fcc1f3803d01ba017a01ec00507e6009436283e300890096002803d07ce019402c80250002001491d80370c5200b4324855d009a03ec0378da880fb1a9424d406f852a0c5c37c86fb064a117c333806f169a2d64a3a8b5680df076c0e88d411ab6352c08185851add016600080051ac601640128001000a48ec14a86490aba0df407d86ff09ca0cac26d84d302da01bc03e8051034e18ac6b08e190f4a3aea03ecd5b1d260fcc03f406f800a14440128001000a48ec01b86290c920a5407d845f007a0fcc6e08d6102063aec2c28e19039e0e6a012c001000a192407d80651aa6009473080510aee15ec1f9807f1cde1fbc88c845f0e9d019600080051ac6016696f80e8804b0004002923b006e157407d816d1aa6009472d81a707ce383c88c81d30cce2cc2012c0051aa603ec02c80251cde1d3c031c45f0a21009602c8001006e18a40028db90c9203ec37d85851c1e363c0e98025075238aa02fc6fb1b7239947308d531cb6210c2be85851cd2383c3078d8f03a60092022c6d91d7d00de00285110002001491d8317064a4932016c0050c9200b42c184410afa514a016c063008a162c0028649000248ec07d84db09c2444c032802d10862d1459883b1093500b60028037088200b477a83eb28a500b6022802d000a192407d80010afe16040f4881500bd019601680050c92000403e857f00ca205403740658afe019203ec03708820364a3c406f9d2e121407f40659c66121472740638a22001202fce331c56382c0318e4e809318848fa917d0c99011601b802d000a000401e83f71d66205471d4037805a001400080370092017c02881ab102a3aca01bc02d088200143248001073e00dc77a838d102a35946c88e65008a3b0c1e583c3039e3acc2bd8e1c808b15d42004037805a0112012c76307e20092016c02d006e353c00080051ac6173c1948317006e08f4220806509ca136c069843680cb00141f58ef4806f11040028649006e014409a4037800a110477a84e509b600dc0ea840080c707448df4037800a00041c68ef5005a0fac20b8d38805b01f42208001000a48ec14a86491dea00b43088063080215fc01b40638aea15dc2bd8ed31cd2166c70f402d800a11040008ef500c619242ae837d02da019402885750059019603e86ff09ca0cac26d84d30802069c31583d11d75018e03e804988820014324858b007a0eb4200403d9dea001201bc6150c223ada016c44128a50016000803708820014016928300f2029401e402d805a00f60318e2e805b00b40028051006e00f40168049006e03ec00086ff0df6185429b80631c2236dc048883b048642b420b8d851c36035c28b8d9d0dea1834741406380c600b6002805106fe012407d86ff0dfa05b40328e7f1d6600b40378ec30afe14cc2ad8ec7010a38742b381d300ae020c16f884123663992042c065000a01bc761800100f243ec71f406f80ca38fc0328037000a01bc70e8001250617c4220808880df019401b8e7f082a364400280511d66012401680fb03a649bc6d280d71c7d019601b800107da0f5408284151afd0016002805f000a018c73a4049800a012402880648093001402480659ab603c40028e328093012403782a500ca036c71f806501b602140738d90810b01940428415006d036e1bf86ff0dfa05b42ab83d50d2e14ca042c37f0dfe1bf40b68e7f1d06155c2bf853280cb054c2b080370c2603ec000853b01b6166441e90ef082a1f9c04281a90c520192042c0fb0ac200dc309853b01b6166441e90ef234e052c04240db8d8a065436980dd1d8d01be1dd8049806e0124037803d00c63a0c0b686fd0dfe0dfc2bf85330ab63a1407d800109a6138423b84c11c2239640e888571bae051c72c8317064a36ec9ad829d0ded029687d808984b651e2037c0370826355a024c0370092355c6a7806f082a34e2037c0370be2110406b9478809301242b080370c2216fc07d80010112156c0ce806300de0c8c41d8847014a367406b80da814b17f4121824d25063842044c03f006e00040cc8089045a0672044c03701b6018e2098036809300dc01ec4131cf500de002803d0092173c0318037011203cc6b0408980a2085c6ad403780c600f400280371d2601240008551000a39d47198e1b0832361a03fce5b063e0c942bb857b1d3e109c709403780c6014473d807f006e39840e78e1900a20004941825b1b42014c0b681a70ab63ae401680fb229d00de03f806300a239ec01e8049005a150402880fb000239840448e1900ae36cc24087651d7243bc2ad8629083200dc70d8f4e8113014407d800102da4a0c0d3825b0ab6368475c8053090101fe0288e3b00c70014031807f1cea10cc741407f80c600f403f80890092001407d8d5b1d3638cc12e8e130ade396c05286d910ae1a4c3fb8dd8814b0744077408981e6022203fc063007a001403f80a51d3503be719825d1c25) (q (ReplayFast.packedGroup 6 0x22243cb880302be048ca39806f008a059404880fe84ab059405280d31186235445583530e4208c4444407f80fe0ff2125c123011101fe292851d06fe0df403f40d785c60cc49f38e1681a7035c01e80d313ee289404884a713b5034e069809101ae092c4e7898b066a13bc07f882f0fca0dbc1a888b28497034c048825501ae129c4c8824b0f0a209405280fe84970df49c990951292119c232866120e1034e01e80d71402129c01e802b138e034c48280d7140213bc1be89e501ba255c12589a884ab00f401580d70e6a28044d489c709de034c482802d12ae092e177824186e208ce3f1823190063542116c7351d99089e4de88af130a086e2238217866a0ce20fdc4ef0a1507d6400882883e702ec220942a83df3ef441241eb89fa0dfc1c181ea83db0bac1b841eb827e086a0f4c02b1309079601e88ce83b70d448c741d5850e06aa0e9d0b325c107467898f0f08263c5a0d5c66103530d1c155419d850e0d8c9a8419b85020b9c3439158832b11f40a9867282cb00ac04289b882a70df41c1813589d611e2099c18505590416091867d0941040e177837081ff52141bf837d0a0611041fe8099290903ee1b1930281df426c27880ee81eb048c849402d935200b44f284b51462129c50080d7147613c41bf923912fe00ac4e380d3120a0ba419a93750fb6426c077d26d0cfa03ba016c37d005a28c406ec6671bfd00b61bf837d095e280408e802d027e048c467897f066a424c850806080bf0cd48514045807a271a01bc31b046d00ae01b83c701ea037407d837d077a00ac082901a806f037407a810300560ef4292851d06fe0df407d9059206a16dc2d9842b03e607b4370905f006e3fe4830829b0572017c224894f008a25b207ac0f502060f641e0802b077a14941bf837d070605240a59025085611f4a3980fe81eb0f4c1ec83c100560ef41bf810501ea41ca082c5250a3a482a081c02b01e60dfc1be83d681f70dfc1be80fb20b60f7c82c40fb879a0f1c83240dd81e600aa01bc37f06fa437c034402b86fa0dfc01b80dd077a14ac292851d079e0f6c2d985b70d8a2dc418680310856418482f802b01de03fc04885e502064172015c621038e0f6c1e7837f06fa12b425983971ff2079c7e2802b0a8e124414d92ec81bb0f3c1f283db20b5024632f80dc806f0dfc1be80370a4a0ef404883c107b203ec79c41038a56149428e852f1412175c50b4037812214ac292851d06fe14bc01b8483078212b407f8a0901ba179450b85d71e7503761be8383280100de048852b0a3a0dfc1be8383078200dc07f847709d6179406e8f3a806f147429283bd06fe02441e083d91e7216cc79e837d070600dc23b84cd0062126a01bc51d0a4a0ef41bf809107820f6479c85b30b6e118c91c8f1f12c6262c0e386c506fe0f041ec8f3906fa0b8c0188f3f0c420ae401b8f0303ce3bc207fd48113de12a44ea40fb88560c32077c37f0706488a06ec9f70bae2802048c37d1e1e0ef428e852506fa0dfc79583cd1e5e16dc0f581fb1e02024477840d789fe035a048c37d1e3a0ef428e852506fe3cac1e68f2f0b6e071c2d986c5061a00c42158f331de60372044c4f306ae3bda02fc95312e60116a2d910e807b0df41bf805f0112024402280ef07a600f41ef905b03ea4062077c03d06fe0df482c83d920e607d48114091808a00f41be83c707820f3483281f5203500f601e837f06fa024206ec2b91021022602f837f008a02241de81490296149428e80dd07a60f641e085b720e503761bf837d07ae0ef4292851d01ba41647c983cd090e41942dc86e3006211f4250948113dd03761de85250a3a0dfc1be83c707be16dc82d408980be01141bf837d011202460488f2b078e3cb2048c3d307823cda044c05f008a00f61ed803c80bf0d0c1be80dd0112275445f899906a2017c8f3408981ba11041be80ef0122209402f808913b5024622080450a0612e425684ed09e613c404888c881df03cc07680450e0214ac28e85e506fe0f6c1e08ee108323cea073c16902d61d3206ec0450966037486b80450a56149428e852f129e03b407b80f301ce2822074c7d925e9039e380852b0a4a1474297837d0bae17940738f6501b602cc48a40e78a3a14941de837f06fa16dc01240dd870e011206dc27b030a08ea06bc37f07064b9a03fc07f07f502461bf83830121034e1bf837d0b6202741ff40a586fe0e0c27684f309de13c4048c8b725ce2352044c3430a1638042eb84c70fb10116022808586fe0df4225804c81070d4c1b6407f813a16d2037c37d06fe0132032c4a7096a27f2031c9cf095e277a02fc78510ea38d4996404d81320ff2022c9b9009a011428184f3115d0116022882480b30d0c3c2887500a34bdc6be404d9372111c4de404988c61194870404590ea1e141be8f9f265a18c4083846708fa26ca01ec37f06fa0f841e790588073145c11940378a8e00e423784c4805b114c9a4907e804b407478840098cda522a002c005169a34942ca8cee800b00145a58591165900162c9859719d900060028063004a00b472e80050c9203ec0008ea500a215dc2bd8008800300940168e5d000a192407d80011d5615fc2c0857d00133a3c3e4824b1d5d000601680251c6e00b40128001007a18a46df8037000a48ec14a80fb071a20546c48ea9005e0c8c41e88410eea) (ReplayFast.packedGroup 6 0x162c0ec443b869614b4293851f02de0d9c394843b0bca1c1c39a85b5092624a4473899d12ba26542ae89a08927149c28f85b502de05b419a8551231e051429e81d928d2124c478455d888e06842c98ffe8aa30cd42a3d305231d151649c821b112d150632186390a2914f60b9816d068a0a9a29dc2e906d914e619a83510a6f05ec1b7453382da149619a836f0a4a3ad2297c335205d14ae2eb836a8a4b18c43ee83f1055914763ed909f21361392283c337270d141619b81d385e2074c86344eda05e057a262c4c51219139e19a84e089cb4bec9b7929e89c313cc1b6947d0fb61f8c054909f1006058428180bb088203e226dc351069a2282216c3310666242a160c4f10e410ae64ca899d085a229a15bc3370859051e0a384db056e0ae47c542b785820adc7f144dba02a0adc7c6403b82de05b47da803b202d134e39086110a0513164bd85d912dd073e0e78eec898714b428f816f02da179c78444c19f663fa40e58f1889771b8416c41cf839e3e6a24ecfa71e1a072c7f144938222237a23cc39908f11246293851f02de05b40e68fa71fc616dc0e580991e19122e04b90f6890f0b8c1b8448586a20d4c468448182464dfa172c2e505de257223ac13f10cd11ce32f90a888df13f49ee44698d6a1b2a232c6b107c9118e17193ea8127024c0c381f6886719b492b442f868610b6279850a806709bc019826888570a1c02186fd0002098417f82a8884f04b4173868706ae42c2212c0dd1dea499a211d2f10872048c2f8919c88270e141ffc44b24590fee35886ab02a50fe619b8ec087ef0eaca3943f58d4219441f183e4808b08341c3827704d2432c022823687e70cd4949832487e3041c7dc43ed8b62444a1f5d09f21250f9e0fa841a87cb13f439543e38c0a17fc0a942b785760adc7f542b99f1a0ae47c343dfa23e466a1edc34927d2117487885e102a50f5e2be90f10b8605921eac5c30afe054a1e9c05322390f4619b943c879f220c44487850f2e05841e6d32d10ba35f21e5c6270dba1afa1e4c4ff081217fc21d43c78d7e3bac35c402b805651221e1c02b28310f06015941c877f00ac32943bb80564f7a1d8c02b27ad0ea601593e0874f00ac9b143a5805639421d1c02b26650e860159076873f00ac273439d80564cd21c1c02b10b1071601581c486ff00ac748437d805637e21acc02b1c95028e01580a2860700ac2394033805600ca17fc02b06050be601586a6856b00ac87a42218056204a0f9c02b243107ae015918a83d300ac8bc41e58056458a0cac02b22750596015871682a700ac29940238056008a082c4fd0d421caa020c0410f9503fe0a2849e81e713c4439887b2136200c39086130a05034e3f293d4814b00047158def05363922048c001012237cc702829d1b5d02468a9829b053e36e2042c54b0bcd01fe5608a8521ae2ada038c0f3086d01be02b82b4808700ac1b0820d050e1f3c8938151064e010c01180712741018e1908313054d01360bb8220808b00ac2ab8032807b112c201402d85fe0db2015c165008a034c1bf83830056232425784b5116e22cc27e849d03ca05140a9402b82ca0114069802b00c613cc042835100de0dfc01e802d020e42543c18785213e20940b08503017607ca016c165008a034c0ca8153005900ae0b284f3008a034c042837f070607ac27e849d0246424c84f87db104600ac17c807e805700ac0b2804501a602144e181ed12c101160b2808506fe02940f4804d012203fc01589c3115e12d408289b30f060114a1d8194808b024408e802b02a6011207fc0ff012201340b284ad095e270a0f9c441087103fe0b28091009a26d425c89fc81df0bd41b84091889601fc026c165014a0dfc1be80ef10460244281844100990246077882300560594052803d0a06271c0488359290903be015808503d205941bf909f2136517c33e80ef2126048c25080ff091226d207fc165010a00f41bf81e92136517c33e909f01de424c09184a1014a07cc04880ff104a1e1484a8381820e0bee04c814c83e7122450040efa13607cc042816501de07a20f9c165007a233c04888b3010a07a405280ff116e209466e8785114a42549c9810703aa227a0f4c2fb11aa0e740f48165010a01bc1bf838109f64c4c0f9843e873b021446a835102ca0294042833500de0dfc1be8383231e44d40838441285d0e6e41787e527a10e5e1a993d083d3059450284a713d1021604281e8871b1f6c97043898e7e20aa1c3c20d04ee09ba082d09f2136424c082926c86b301bc1bf838108824c42192c33501050c8e2788da283af0d741fc41cd9f5e07340e481d6832b1474297837d03290c7e19f835d23090c36279934b220109861948260839b3f8c0e6900e85f700ac4e542f98882140a16bc35908790b56a09929e85a702ec05480f88597162c30e42a5866a099e1a7836e84c3000411c425d9e8e41a2113c10728ed01961a3928480c70194031406f80de0594015844b044d096e19f9288814b13c427988d480df17c4037802b00fe22bc4c289bd06a202944118165115e09562798d5080ff0dfc1be807e814b426c84f816500560dfc1c0837d09e6058494f80bb086e13fc03f89ca80df059401585f106fe0df4069825500de28ac4e589af07f60d442c593d10fc21d6c223861c80df09540b280a500560dfc1c1929f06be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c00f40b989260cd412f401f8a6214b4293860d04fa007c00980b905720764216862883b314c429685270c1a09f400f801301720ae40ec8628857305bc0b680f71ece111c22181fd0b6226ea12fc49303b312141b7862d0fb61f7484d87851b02246c44892a31241072e0e5817102da0d2491f41cb8a5a147c2f4818184f610ea00cc0f10031008607e802f0565006607b80df0396071c29685270a3e0ae413e861500320c3c12f8c4f0e7a1cfc01085e90e3100860b7816d0dc6076200cc16f038e072c07582b904fa18540b6873f00320764293851f0b6e1b841ef40198e7a18e437c90cd068e1cfc0e3816f003200840b9816d03b21b8416c8143030205341a5810709b64b741f98920869726744ca8629088e151215cc16f02da07640e581c70a4e147c2da85b70dc20f7c0e5834b02e205cc31c856d04ee1cf437d90cd065e18dc15c89a48c6f18e40b881730ada18ac31b463982de05b46a3463782de0064010817302da1d0419a918f020e07640a686e105b2050a0e5c16f02da03c43cf8ff71f86072c794462da5ba2422315c34f06a2225a314c0b3122114c629685270a3e14c44ca89151e4624ca313c341105a177c7ee461582de05c41b293248c271bec1b190cc80a301442814611869e17f631e8eb4893b426c84f84f9093a057a2d1c12326b112f626c878b03d912768d8871e88573ef43ee43ef82de05b424e43cf83124d02196c3b500f903460d780d104d90c5e890847c85ff43b4a2b42d1a2aa4aac39542cd85a20b3419642f781fa016c3a142b380b6027c3a541c38e0e070a130c28d255107ae03c85a283a71a7414782da80631ba401886ee82ab09341f791ab097902960a781f3064d02461b082772592083413481b90bfa0e1c2f885ed0b42090c052809114862c8c91e8b27233a2c945939277163a0d7c27c88e911ca048c095812705b619f4391888311121e143cb8d7d265a4bec04f91ac812302941b082772592083413481b90bfa02441c385f10bda16840aa81d316ae48f45ad8b4f28aa110407c927701322d1c2568b3283a748f413b8361259208341348387085606e42fe85f10b4207ac0e98b5883d70d44159919d253e1dc444493c50f061f6c3cb88dd11c235f4996832525f6027c07e802f05ee016c8d741d386c209dc964820d04d206e42fe85a124ee2d245aa8b5109ee0d8413b92c9041a09a40dc85fd008a0244193832d065e142a0aac0a506c209dc964820d04d20e1c21585a1149a09dc10685a1147e0d8496485ed149e09a40dc85fd070e17c491e8a5106a64f14390927709ea291a052c36104ee4b241068269037217f40228091064e0cb41978387085617b42d080a502aa293c51f863d05e247141a9923d14a105561b082772592083413481b90bfa01140488327065a0cbc1c3842b0be217b42d08351247a05540e98b0d11ba238427c8721233a1dc4444878310e605643cb86c701fa4bec02d83ce82ab2c2c5ad9379277d02961b082772592083413481b90bfa0e1c21585ed0b42290c5928b01273a48f4593409186c209dc964820d04d206e42fe804503e6053c196832f016e02d40548387085617b42d080a51496024452740a5814a0554585815b0f060d441b0947d04ae0bc45ad8b57026e4d420aac1b90d2a175c58490d71676045c22b813703d502965908b250123175c34a404584ee098437f8361070e083413486fd03ca152c18b80450122039498f409186c209dc96483170dfa011410682610b9e17b42d0809101521a545274091862e0d8437e8045015209dc1308387041a09a417f85cf0df64b2421581b90bfa17c42f685a1014a18441988091020e051416d867d02aa1a545ad415586a213e40aa87228c231a5458540a584ee029458045fd86c20c44146828f03e601122f6c361041a09a40dc86f9069217b40f9814f273d17b61a486f906c208341939115008910ae1a2842a8bcf13f4350873506ca1cba2e3c4fd0b8d179635493968b2f0cc42cb45878662161a1aac3552171060617281808b8f04fc316457f86c215fa2d1c001216d158e1a3856288e713ac2394009868e002201ac29f00690ca618d832884c30c5c13041a782de069a2cfc2eb2579167637c90ba8b370d5472b459785c64b3a2c3c34d2179161619d9394874313ec1d0457f84f250522bcc33125a115d619892d287630d8c1d8424786aa091a1cec54b1fc90dfe1b1839c86530ca41bf457389fa0fec397457188a60fda2b7c73500e515b637c93e48ad752246a8456781aa08da28ec51d25c1159698984df2335158e0b9816d252d157619a93cc8a8b05bc0b68ee31eb201a229ec45326750b96172894305d224fa1efc3ab07bd124e4ce89290bee26aa120c2eb04810d2e187817102da0d2c91f443b91ce23f4446821b11ed0d2e07b852d0a4e097c06f85cf04ee09ec078843b06c6124c1a5853d0e7d0d2e1a5816d11fa236c446890709f2368c44587e506de4954198890311be1c1ca2d453d869609ec13b85cf0a5a149c12f80df087203c421d83630926481c627851f02de14c429e85b724261b8437183ab08ee0b7409185450aba22ec5048a1b0ac317dc8ce455da8f615744f984a713b115762ae84472009157610d88d08a8b1514499453d82de05b40ec449382de05b449488e7133a229c4d584f90bee368c443875b0c32) (ReplayFast.packedGroup 6 0x48ca0b6c6fb0e62007c187816d09d2171487842cf8d6a25ac33e82cf0246107c4a686a11422265c41087c70fbe07b220fc41f066a265a20fc59d142a1ad44b586a11422107c4cb84c1069a51f49ba8d4d01521f7448b87851bda18a220fc2cf0932048c35a896b0d42284427e85ff132e130445e834d26ea1f6c84f840924e610fa167c6b512d61a8450886ab0d62167450a837506f215844e982cf230617fc16c862b129a0d1c99880eb122e1c4c19f85cf0166107c90a88048c570cec140864105ce04443af85a685470a0417382a2859f15844e986b512d61a84508859d142a265c19a84c1069a0b3c26881ed28fa35343ee80a9122e1e149c98159129a041c31482110bc21732314c3490d620b6407586158bc617b60c88e78859f167450a89970d422844260856113a61ad44b586b10cfa0b3c16c834d03da1f743c29393129a00ac2f18612859f0d342ce8a15141607b43ee8785272625341a382cf0c621c642f08612859f0dd41bd87dd0fbe0b3c3ac846b0db6041c25b8593136e4ed447c45618d6a25ac2ce8a15132e0d343508a11098213ac2f685610692184e6a689168bdb1ad44b5859d142a13f44cb834d0d42284426084eb08a61ac46a689170692172c04282d90bbf178c38c45cb88121784429459d917a265c1a887010b3916e69949171007516de36487028b4f0dd41bd811108d51676505899706b228520b1c5cb026101f627d83b500fa12840b1941e8ae73b344b5448d825a385c406848c8adb110c281456b916212cc4564563844a377a2b0c7250571147e28f88b08a8b268c25a89888a7b008c299c3b728e50f9e1ba8379088e0f9c6a8453193fe12bc517452d824614f2293d10d1131147e25a88c689bb280c25389e689b7136c4fd84b51399136e25784a713b912461bd83791dca0d7c24844d3916a129c45844c5931e129c4c444c38b22466c4db44bf8d6a12fc31f44c185d60bc44b58f07129912fe21484a489770bac17889650012251a216c4470859128e39a89ac80db01b4a3584a289270684164449187ea122e244871e890b0d3c1a8889888e34644098442d86ea0de4216443b86a20fe2216c3370bae1f6470043fb8246374202fc4f700bd004e13b801287eb0dec1bc84cb0f32057a1f7d23326250f8e19b92e087bb4dfc0af835113590f6e350919a87af0cdc29b43d5a13e1e5c3ed888925c21b4493643c38dae4baa1e0c12326750efe1bd83791c4e132a1ddc3ab08450ec61a386610e590ea61908d3683530a1c0d443a786f20dec3d840678686019a1d2c61d10a24a7a0e4c1c922dd0e8e2d3818521320e743b082110caa00ea1d0c353066e0db436886d71e92517a1cfc4f109e62b3a1c1c0f701be10e21bfc7e310061f6c84d835309e2134c1fc437d9bfa213a1acc5d707f10d2e22390a48027004c2f640a580260292181c0130ae50be600983d485cb004c1f142d980260fea15cc01307ad0ad600983da8537004c1fa40438026010a015c0130055097e00983c284bb004c1e0422180260efa014c013005107ce00983ba83b3004c1d841cf80260ea20e6c013074d072e00983a4832f004c1d1419580260e820c0c013073d05fe009837e82e7004c1c1417180260df20b7c01306b105b6009859c82cb004c181415380260be20a3c013056903ae00982208183004c0f940858026065202ec01302c900ee00981528047008c009c03b0182004c0b7817302da073402e80eb061e05c417a8147068e021416c86e1145a23141a88532810b05b4060801302de073429680eb02e2051c1a38345010a05fc04c8f0900ba0ba4262417f802605bc060816d039a071c293851f0b6d05c600980c1038e12420a3c0eb061e0174009816f018205b40e6803b02e60bd417782e509762552075c03b00ba004c0b780c102da07340e385270a3e05cc2da85b709221b84371809905de0ba415481972636254449f90cd06c2184c16e889b124a2564091856080bb0174009816f018205b40e6803b038e149c28f894301d61b8c0a380990b6d051e060801302de05b41f784c10536073a02ec05d002605bc060816d039a00ec0e385270a3e05cc3d982a880bb004c0b780c102da07340e385270a3e05c41a283471222051c2dc809900ba130a0a3c30f002605c41a389a5068a24440b780c102da073401d81730dc21b8c16c82ad12ba051c26185d91339051e009816f028d05c6187801302de03040b681cd0076071c28f817102e6250c07586e105b20b944ae83ef013212fc1358fe3034224a2075c01302de03040b681cd038e149c28f85b91342026417983ee80770304009803a818310ec009848a8173111c19c406f81521d7202ec5df1349007e18e84dd0e61006605990d91b01004e009827b04f2097a009c0f701e2007c00c85270a3e004c02e83990b6e23ac834825d20fa0f747a2405d8032007c07b80eb11fa02e406f80f102de0ef447b844720023da47b98f4500de017404f84710eca1d8c884876d02fe030430d84f30ad502e60b68069088e23da00fc0190302007c05c873d03b214c205cc01f0e7a076405c401f803e076400c81cb04bf14c405cc0b9066a18ac12f844706724b74448425fa5ba246a0ecc0cd0c2902e605c899c803f00640e5801f04f2239c46b848525b9007e00c80f10396007a05cc91104b624a200fc73f0172)) (q (ReplayFast.packedGroup 6 0x58c2e3895f09fa0064296808885bf0e5c4d641c9866a0cec27584331289058e0e482df02c60cd41ee42df83920d441ee4163839201b400c84f306ea0ddc1ee83e101320e04281844102c610a40918499092e0fd473984010dc2153c16f82d90e4a423a214c1c907c20264214930502b110a600c84f300da07241ee83e10702140c2208783213e058405d937082c707241ee806d09060064279837b06f210a43c18785213e1f4c3ee815f06da048c0b1848c8853056408381c907c202647e6842887c30f841cb8019139226c439a84b5138112361ee854701e23932214c1c907ba0064849909f0fb650f21f0c397003212cc25c89e70e6a27720b1c3970a260034005850f0da20aec0b1869087bb0e5c00c84a30a890e0641287851046427c1c04395812e05321c0c0192126425409183808393006427981c906f20dec26587e5287e00641d388250a060efc4cf41c986ee3a84036801903920e544ee84b3075627021cac3771d42006425c84b5075626c216fc397003210a451941c986ee3a841cb801905be1b141bb8ea106ea3a2c24183970a26002c28782710d423de41b28edd1ede1a44712851110d2381c3d681c91ce10b7e4f384b307562722036c01907ba131400c83dd0986130424683390032136c248873506ea3a2c1bb8ea100da35cc005800707c2020416f8841088e0ddc75083751d16143c28485991d7a0fa41ca406d813201b2261c4c1003213cc1bd837909961f94a1e801907ba1312260c01907ba0cd42624491872e137400c43dd891a0064279837b06f20f742608491020e05643c187850fa61f74183836f1345130619a89a289230f74246801909e61304417849089830f74246801913f612b44e084f306f60de43cc849110461f4c183815f0977048c17d44918032354451043dd803213cc1cb837b06f2124426587990f1a0cbc4d68a0307ba42542568123020e0bec4e4432f8cbe13ac39a856f275e0c3c1978159020e11f423d855509ae1cbc39885c302c912462468019092212b400c84f3072e0104514839700320f9c2ed85cf12460d2489740418cbe117c380851306ea002c003850906ee1cd49d78e8b1d423b642aa864710be1dac04080411ae5124632f839706ea280c39a856f275e3a2c188830f0aaa44a40c0448d80321b1426d801909e612344c7833506a212ec1b687e3100635444fa448d895e0062236d29f25f64dfc38f85f108d90e5e00c837b06f24b1c3ee8397003213c41bd8379258e209428184410de61e4444188a9253e124497d937f0e3e17c44c7846d8176048c33e8562885312d44f3442785364d3417243bf888e006218ec28f230d0b3e352869b007508fe08384728053114c9fa40198032287401484f9117900a64cb8335003228741a986f3077d006601489d3003227b411f84ab142108fe2ce8a150e6a15cc11f859d142a1cd400c89ed117a00a44e98121129a1984374423f803227b445e84f706f60ddc33e86a3091a25aa014c59d142a00a450889970e6a13ac8fd894d003227b445e80d70ae500a645e859d142a265c11f801913da0d44014809d12d500a61b1859d142a13ac0148631132e0d4411f84ff1a9a245c1a4871903e6178c399854305c908fe17882eb059e2532014c59d142a265c5058029129a0c7411f82eb059d0c761a888bc847f167450a8a0b005225344cb823f059f00244b5423f803227b445e809d866a4572014c99705e20b3c2ce8a1509fe265c30589350bfe08fc275801913da22f419a886b0fbe1d641a784f722ae122436d84b10b16164c4db88f9013a112c01e84011ace39ac1c7842900510b3e2ce8a15132e0bc411f84eb003227b41ba82cf063a12c44db838f20790b3e27f899705e200644f682cf06c61ab4399431d932e0bc42ce8a15063a076421385e109d1109e38c83131d610c764cb82f1003227b4167c96b0d0e0b3a11fc59d142a13fc4cb86690cda253432b82e514160bc400c89ed047e24d436592af0cfa1c1c30181d912d60b3e1409159117908fe2ce8a1509fe265c336894d05e219a432b82e5066a13ac1ba886b0fb61f7c3e28759047e1ccc33e86db059e25ac0b78409063a1c1c8af431d90a611b481d860f20710b3e2ce8a150cda253400c89ed084e22f211fc01913da0d8c45e842712d500662ce8a150df613f416780190e6a28444cb84c1066a130c89187330c7e121449a830f06360c744b5886b0fba1e142b289d309d60964791909528fa245c08380a928d218c4383866d047e25340ba85868b4f06840ef4565896e26dc2b0c44b0ac9130e2ce8a15098618c42d386690cd615822d3c4c305ca18c42ce8a150cae19642b0c9d3129a169c405878d2725130e45e85610bfe17c42ce8a150032265c19a873514221304167835125c21f743c284c313a64e4ca3e8159129a02a408385c50c26167450a86050c2a00ea2e2c4591231130e3f0875b0b3a285400c8a0b0e6a284416784eb0e32173c22984c30c3115862ce8a150032265c39a8a1109820d24274c917117a107e1a88d4c80330b3c27e872f07ca0c641878365132e24d420f859d142a1c54267862f0e26167450a85cf0032245c21fc5e305c9107e20f89d3059e265c7bc896b07ca167450a863108c6065c4a6441f859e13f4397831d061e0f942ce8a150df6114c275871521e213a4334865705f2) (q (ReplayFast.packedGroup 6 0x192626987668b07160c2bb84008c8f0eac74a464586a60d345524643824611ba320c4fd0e6a4a2a31ec45309d60d2432f84730f4e44ba31cccbd272630ea31bcca5272630b22a0c349099e116438a854121e118d6411856c8c6732f461d90d719b518b61a484eb08a613ec35586b10e4a134c2e5862b810a1c6230ac34f26a5184e22c84d2829f053c9b045df869219742ef45a58692169437184d30e31183e2a78da88c07084411e45c386a24d4a0edc3ab262648b40ed84008ac7158c26945aba23e129225fc4fd097d16761a98823234620ba2ccc73d0dd1161e267925a84eb083413a82368ae72ffc25a8c188ad716942d5803a8acb0ed435284a08ac711643174547a83e51ca2a2c13f24b9023613a8185011a4ada09ec459233504e609e81388a83178c33b4531896633d2296caa9096a2ac2293c2ed20d504e609c80228a3f08dc11d854b0f75145603190870559144e0c290bf04761c1c762450f8c060212284c1530dd10eb61d6940280e70d24039450188120212210c45d02c907d60fa842089d312d45d2444f82160fd41f08633089e19fc40d413182620ac6158800e89bb1cd418a44db8d32072a269c5e30bc200ea262c4f106f1130e3308df4898317cc2e8861a8947193c0f640d3905e0cc4069449784ae1e0a248c33b02b512361d38358890b0f041f343dd8c9a216c1ee42f78dfa4452003c00705ed0ace00382b288e3001c2a043cd800e0f3221ac0070e9110b600386348853001c9d1441f800e4c32007c007001d0fd6003875487d3001c3a143e7800e20621f0c0070a290f7600387d48783001c3a843bf800e1d1a1d3c351069e29d21cbc5f126d90cf619e850a8703426c950418189fe0602150c4c9010e39f4150437f898e19b49be847d0b9e1f5a182c73508ba0602111d2dd0bb602cc6c08305218a088a0c0c72f0d3206021bec7dd03d90dee88882a886f30d4c84b8da286ef0dfc88640f386fa03cc30c4375869e44d2197c34f088e44d218ac69f05690c2e3ee83d0860f064415442c78fb621cc1e1836c857f21d49a741ef86be1bcc84f909b057e021a0e4c33702db3b2c3c5806082c74bec010c021250d01b61bf925480a307bc6a84021800e008484a404186be51f448092868033001c31e805b218e438443d80fd021a0dcc0988d7d23021df2006c0a928f9002e3c1882310e60142003c06d072e00641bd837911a6001c45a84d309de12bc25688c700161f6c3e986f100822332005c06d0032001c45a84ad115a12bc46384d311520cd41cb88d30016228c9ba82e305d2227444792670cce061490788930e6a3a64466400b80da006400388b5095a22b425788c709de134c454839711a60dec1bc86a300161f4c3c1832f0d96149c466400780da22a41cb88d30032001c00688c702c6147a006c00700da22a419a839711a64ac4242836e801701b41cb88d306ea0ddc37888cd0e6a3a8474583e90dd9001e03688a900321f743c290950fb61f141cb88d309fa0034005800706f60ddc1bc816d118e147c25c84b508a622b42e3919b0756228c33e907f069a0bac09182c71042112c04c830b02261f4c3ba85010eca020479b416d80da22a400c8785212a0e5c46983770d4223040b688cd065e1cd42b588b107ca1a7c1d5811108ce17fc44e80eb20f505b603688a9085a00620b1c1ed0b8e228a036c01909e60dec1bc81c900da1bc41a184cb0f7a1e3443d8f9f225a05b44c4406d8392058c036801913c612d425384b3145e27fc4e283018d4213f404c83ab089648b4919840127de10d40edc54f05c907260b1806d003213cc0e486f1060e0c044ff845309fa0c5451784b9138a076c1e0815e83b701b400c84f303b50c5603689ff02c60064279846f134e048c5119093213e208c6a8430183921bc4036801909e60c040edd09f1046076a180c1c90de201b400c84ad138a120c298830702c613cc1ba815f1c2e048c244897d06c61a8c0e98e87071e073a0e4c06d03920cd41a189a683930064279837906f60e9c41287bd10f601b40e492f503b7354451141c9803213cc1bc837b09961e340ad83a7104a105c281416d86f20dec00c84f309961f94a1e416380da0064279839706f60de451c86f10686132c3de83a70f1a21ec412805080db01b40b1845309d607240ed84fd05be4b5418087150cae0c541f2846502d90c5615c82f909350c0627e830f062a1cc4966830285bf13f422984eb0df21c448788669061e0c5418192cb0e61076e0b181c9105613ac00c84f3072e256c0ed8a3305be43c44d6834905e2107c49142df872e00642e783e71451076e1cb81631056256c19d806d08e626b408381da8393058c036801909e60e5c0e4838105be28cc2398107145205641df830085bf0e0416f835100da058c0e484eb003213cc1cb84b9139210cc4ad82f122ae13ec296438185be0d44036816303920e041ee909f0fb64ef403085c707c10f7600c84f307020f74281844100da13f41a8816308a613ac8498161024602ec8e187250d561ad421483f5277910a622984eb07c207b41fac7dd0f0a0564083847b0cd206521f0c4eb086625021eec35102c6117c036848300320034005800710462094417909f0f0a1f948498159277a0184238811287031cd400c8a21077e0ce216fc3970946268c00c84b905be260c4cf844700da) (ReplayFast.packedGroup 6 0x33f49c98c508f6f164c3c0c3d30e6617c4331477b882e18621e9c3490cfa07cc9124027813e071c13d80971e1a009c1f483d280bf1cfc3bd805f02461e043bd80b3171e29845d88b67066a0d3c27b84ec8ef71ef43bd804d171e2ef45308af306a20bd4a3e404d867e36043c287dd009a34946648adb16960bd4970404d9b021e243db833f0df2176c1118b1f0036013437f8c3304060d1c3a247bd8f762e3c5b3833527611eee3dd8beb044630423ddc25b1e4633223c0c2430ef602cc0588b8f177a29844898bb115e60cd427b82f50c2f18343d092b280bf1cfc02f80bb0c2e02cc5c78bbd14c22ec419a835106de1f743c29095020e0b8422584b117350b861e4866909d60d8c23d847d08aa481c88f82e50f020e3c2aa8d5f0e320c44170405f81662e3c530805f1761185e0598bbd17620e362558ba684c711142c88616839f1a8c0e74257a2060e320cfd09b213e4d2c12b84e504c64a92016c4f906a21a0c1758f9924da02ec442888b04da1f1c3f2819f005a0b123d4c34f0a7518ee1a18f530c76043c439909f21364bec05e87a88cab0bd43d94063830a42fc32a911100c51ece1a9947d016202b419283f30fb6427c84d87a9a6121ea2346c2eb06d5147627c84a4892f125c6c04471a7260bbc4bb420b866e090c17184870a3a1f6c0cf909f03de165c97d80a10d1a082c23847ad869e0bc485593bf28fa0fcc3ed80b1015a427c84d87a88f570cec94c42278a26089c33a4415a02e03dc20a45a184f216823d4d37f25f61c7c07e80bf0d0604c2368c68f2625198e30c84172191153622c819289471a0c25145018df2140488d41cd839a4caa0a7c3490bc6153438c407980f2053c6af43cf8692178c1e7450f869215dc28787188aef1c1c71e84d283f306140da91f103f203942bb8dfb217d105681f8f63082a4122157c6d12659036e1a2827b030a42fc06d866306420aba3d3c0fd07991e9670b878f269d1e8609382b28cd3195c33481d88f3f13c43c187850f1a426c412887d253e4e64281479d9b022e223ccd201284d1de6223877900a11e2e5ca850b17211df66c08b6a8ef7033413c81ad25691de62ed8f6a8eef0a1c1b18d9701d61acc0da910e8eeb178c38385e103e6150c0ec476b84261d123b0c32106260aaa3afc10703a91d56330832a8dab08342bf45b7877e1dba195c1850caa089c156417182e20cac02143a1866e0d4c1d082c70fba426c43a85b728bd018636a80608ea702bc1594019a18e21cc84f937f00324bea201c4eb25aa0b7a1c9c39308051d4622c91868e9f4a6c3a5c10d0e9304241594747a136427c9bf84e5024648223a2c36122c90fa61f487628e870324011409b84f206b404d93aa8e7313c46a84737861e4352396d10300151ca606686c88e4f0334009400b8686002a033c5d700cd1c8e9a5938e8e430bb4249471787560d6c0b0815f0176048c21c85af057216aa37fcd8101664d5224dc4fb0756114c24d86ab08961b242d782e5071e19bc23b46fd82464c8237bcae5105a298a37ac0bb02461942371c3ab0b451946225937080f34a0c03c80c124f608dc0c380228b03160484241e98ca200ea0c9c0c109a608f411d821103d2064c01d46e18886111c67a46df9046168e84d909f09f64b149bf871f09be168a33bc4f300a1150602586768a47114c2a0409d86ae027217cc52305f112fe26f84be88431cd4210469d868a498a182c4ff060919161a88644863b1a7418e41eb8f3a07aa2cfc34d0b3d125617184948c1b0d448ab417b868605ea021c34500850a6e39a829a8afb0cd41bc43dfa41a18342be83de8dbb0d3c1a88a7a8db30d3c1a9835114fd1b5e1a7835114f11b563c584d88c4301643ee446d91061e4423644a586be12922d5c4fb0b5512961d584fb213e426c0b0815f0176048c906911f0be24274252429b8cba0a6a2eecf9f0c4235f497a80b1015a174c2ee84848ce70eac22592030ce51b4e05886d181fa0aca367cc77105a2dea366c777001d1b26225920c862b1cd418a46c78cc21952360c27b0ca91afe13d85128d7b030485f46718756112c3384665a652199401d42f9a31a0be235dceb101d501ae6f58185228e052c153828700d51ae61a1850a8d5b13f47bc82d08d4f11240eb46938dfe4da223fcc4f08fd1a4634993368c1b0eac901860c8ca74f4c6fd869080d701ac0a486528d333bd46a482388c1b0eac27d920d0b5e447c30646978af6134a1fbc13907ed0abe2a982ae85270ed4149469384223eea340c1bb0d01096637c84eb04b11a46269823c826b114c09a463f89fa18fa347c40107fa153c8a6468982724fca340c6b705b919e60c28063217d10c627d863f0d6a10c233bd12122161c6209ec4fb0c7e1ad409e82e48ceb061428a43b3876601ea339c4fb0b5e10e421b911f094a12fc35b860c8b5f0eac848426187fa100402385af1b5105060a082608ce313ec21c8437246610242be91768cd7038c3c846638fa208ea32ac1851d8a42fa23cc66308f1194e7b7918909411836966860c8aaf08f42ab82368527116414991db0075193e0f482cc88cb3dbc370857b2812128218ac271063204143508314884f1814232431588ba109c18a464999a212d465b432d8686193a032c0650c92133c266832c8c9f038c441443389d610ca326c44703ad192e2c384d328c5)))) (q (q (ReplayFast.packedGroup 6 0x23c1cc40058e7e001402b923d02022ab46658cbf18e22fac09686871c2e066c3c8879318661e143e381a90e422c7a0d4c34904f6089a080c00500ae0d2439f923d1d020404a3e93b720da061413d80970a2a08040fb8513023a0e747b7857b01da09842d94101866a3a040808add1a324eb464c4101866a02c414180ad015204046478ad11a2e27ac0f682eb0fb61f743f080ef0f0a1ebc84a810703522d040d0859303be05d40f08c51055a1c1c6f841e1821215d42cb817d025219fc3428484835307b43ed827b0352144c62841a984f6025c0e382eb13d62b4419a8281021201520a4c129029101567148f0d058601540a4c3e91b31040605680b101523a0401a88b915b62a740f682eb0d0e1f6c3ee87df0f8a1e143ac909501de052452481a10b2641ac1aa84930b2e1b6c080812f083d052645c827b012e05242898a8a82931a1c2bc85970212167c09781a507ea10b2077c4070be6174410485c0806b02b40588335043213dc0128c9712d20dbc3ed87dd0fc21f7c84f87850f5e1d6c3ac8e2d02be425405f80070ec61e6c0778b1120da164c3e6803503c103be13d809701520cd41b787db213e385c71680bb01f2112c2588c7e80af015c5568b8f197e31c400bc0171b01015e39f80570f7a1b2c30580cd06ca3a04a3e93b720da0d1c13c92b504de43ac06881b106420f2c90d82ab022a008a02bc05f00ae02cc5de405f81662e3a02bc0b314c22ec4029cb81004b0bac04e40058e7e017c91e8005004a332c36e91d4804b1cfc91e80ef155a332465f8beb06b6009458f8593049e1244a0284ab00ae32d2012caad09ee1cfc91e8beb06b633241b1827b012e0094619849109561e0c65a909f09d638b40af80bb0246052402984eb06920d8c07683c90cd21c642e7822b0bc6005417b81d880a713fc7ae80f90896014a0a4c09704f6162c2c881ff195206cc22582fb028e02d407c40efa47a052419a92870f0a1f7407782f504ce2bea0a4d23d04f6009419a92870f0a1f7407782f1287a2a2a077d2e106da0d3c53b40258eee0a1c1089088800b1cfc02f923d06c613fc0548005155a332c6648cbf17d60d6c27b8025024605240af87950f261d6c3ac80ef163e164c2558cb5001213ac61981a9280a403c1e980f70e66410c2f8877a81df04dc09d834906c61be413d8327095632d427580ef2632053c0c985290cae05bc2a140ef826e04ec9e3864f03fd009639f805f000a32fc665802501de093e619800903e712ac65a40ef9992332c58f85930e7e48f45f58aad06b632fc19d9405095632d402b8159020e03ba0d4d319029e16d2077ccc919962c7c2c982fb195216ec222900f01ee410a02bc4eb09ee0d241b184ff0f061e1c84f8759087e057a012c73f00be48f427f800517d632fc6658aad01520d8c13d80970a2630cc19d84ab196a13ac02b8159020e0bec654805303fe08046af8ef50049015e1ad80a90f06427c71680bb01f2112c2588ca880a74c640a785b2800b0d2419a80051a4a345c56d84f700a6048c0a2860d05e20bd462c8b4b04f619d2029c00515b6345c692923d01620cd4141834f0152014c5a580ef05ea1f6c3ee87df213e1e143ac9095020e07cc3e893c918b1014e56d84f7140e0d3c19a80a904f6144c62c82f125c218343ed812b024e427c0138e2c800b48f4058833505060d3c002836f02461f6c84f805315ba383468c4053a47a02c419a8283069e0dbc3ee8785212a1f7c3ac87e10eb605140a48123015a02a41b184ff05c22b440298a4905ea164c0d483950c05014e45c834f066a0dbc3ee87850fb61ee41a486f9038e09ec193822715160bc40848f0d096210d402b8053049e3f8c10182cc85c348f4058833505060d3c1b787dd0f0a42543ef87590fc21d6c3ed909f015a0d8c27f815d02be02ec27b82e116820bd42c981a90f860e56275878083530d8c27f81a9032e1c241e9873285c348f419a8283069e0dbc3ee878501520d2427f827b044e03e43e1844b08be13ac36642838152304c4988a77180e0a0c17882f517a21afc57d428389ee185a002c335015a02c4054923d06c613fc1a7836f0fba1f843ef87850eb61d6484a8107072a07cc30184eb000a2b745458a4905e21eda002c4eb066a0d3c1b787dd0f0a425408387df0eb21f843ad87db213e02b4058834906c613fc3e98c5b141e34640848e2d017602fc17083f519de001422284c10c3e18742e785d50be217d438c873307c218c433e828308a218923e9c34f0fa60bc417a8b068fa713ac1b184ff0fa21edc5a047d189d60d241b184ff1c5a13dc05d815f05c2001421fc7cd07a618c43998543087e1c62170c44b05c1180e19a834f06de1f743c290950f861c9430187c88e4b316c0888d088c070cd41a7836f0fb6427c27b815f1c5a02fc3ee8785212a1f7c3ac87e10eb61ebc3e887d283e70d241b18287288645b49ad92830e4a07cc0b783830c051f4e2558c4a8fa30bc408889d11672001c2c987630f9a0a7c0f0c1e103be0204126844521911f3624486da872b041c1ca46cd820e0d2413d8675069e0dbc3ef87590fb60d8c3e886cd15161f3455d47d186c6339462887cd8b220bc41e9900f0e66053c92446cda13e0d3c71684f7017e057c09387cd05e2252c36681128f9b09ec71480270f9705a40b580868f932b1c9c98a8a8f87) (ReplayFast.packedGroup 6 0x1e143ad8759250e4254083807b19124e4c61281a9162206f4836859303364cf42f8867d0e660c6c0908517076a16241c185bb02ab4ce422580992459048627d81950e6501ee27d84eb08a618b409a847b1bee15643838657076a0b940d2803a803f001400b8e8100f6007c96e8bc0803f109c87983351d0207a43dd87bd016202b41b781550fb61f7484f87c50f0a4254083801f174e4e4c085812116e905565b386ad15e609f47314121868e041c5308e8109f6025c09083e50e5e065c8274121820e244c35086ab177a0bac0aa819703e5007e27d84eb08a60b7c201813508f600e42f485010bfe007a03dc12103d23a0439a807b17764874692407b9d02070c39a81e909f6088c5de8b7505d607b422d8433068e51f43ed87dd0fbe2e9c05480b1015a427c3e287850eb2425408581fd012e06fc30286b1076a1ccc18c831b243649ec0118139019606dc03d41fd85d62bcc2c9933d0cfa1b2c5b3827d037a4c520dfc1070e6a06fc30591e1032e17140f9c2ad031a0b920dfc097020e1cd45de82eb1226298474084fb032a05543994195868e0c6418d82ab0e0e1aea0aac1c70cfa1aac0ca8f0d202605247c582c902ba12640aa900a832b03dc06f8c4f257e0f240ca81bf005606342a581fc83d3325c1118b8083871cd419a84fb052a4edc6a6836d17022ef43ee82a30f0a2e9c84a84eb08a6041c09a847b0ab21c1c32b82e5034a00ec16c83b51bed0696204885282830c6c18c827b211104be091815f0992125202ec1c30ac500d613886a1020a0a6c18786e5248a1c4a00bc0351992333c7bc87350b8e11a431f8f07199632d43dd85f10c0a30cc5c793930f121d6c02e8b1f219212dc22080171951017635a813f1b3e0b7414681b3018204ba01ac13f006a3de4a0d92dd1782017491c86a9076a161c15a405d806a3de4a0d92dd17820d2419a8d2d06de1f743c29287212a02a4083805d18be10cc14382a7030a14445a882f5082901761a48f7909f60a549c985231a1a4e5c27586b70572172c02e4035827e13ec01a83490e4e050423a92390d524e6c0d983b5093e366c13d854c82831c9c39f85c70c7e3c1c30281d10282349456d8d07034a31620e8cc1314ee2ff45e881a585e24e4c8619446828318fc2f88f070b8e0cd41a7836f0fba1f843c2875b250e425405481070e4a0504097819b160e4e4c59c419b8b26198a097c6b506c60d2413d86531b3e06cc1478192806b00d432081219a52088c5e04035866a1cfc2e384691e0e1eec5ba8bbd174e2d9c1788027a5224e4a00bc3ab01321a3a002c005004e005c5568cc9197e333c63890f317d6096c5c7812b199612ac0cd8cb5105630ca00bce81002e00d4039812b15c232746868d1d066a385c0908791213e317c3c287db0cc2425408381330a762d42095c45d06921a7c18284dd063204ac89581e90e2504ae26785e109a61c3c210862e813b0efc3b292e4806b005c01a8c8f1a32347417584ff21e6301c04e810184f6405a04ecb4105a24c3a01ac09d21e600d46928adb192e12ac0cd8d071056316201ac03517ba304c0128a76806b0cd401a8add1932385c06b8791213e316c3c287db250e42543d480a9020e2d34029c27b0cf100d619a8e8106de1f6c3ee87c501de1e149439095016202b401a8a9d00a62a2c41584ab158d014e34388b9050215e42cb81090a4e04bc0d28a4907ea10b413d80970b3d005e02980171762347468b825b21e6301a00bc12b02022eec56d8017192d04ae5708c9d002e2f02080d0f302022f745b3801714ed040619a825b14c22e0406b8e1716ea1e4484f87850fb642543d4810715e606ac92583190301014e740805325ba2ec204ecd2d15c2009464e40539d024b745de805314c1009e00280271d9a34a46678ae12836347404e8bc10e4e11740398c171a1a04043c1909f1c5a02f405f812b18be19843b385e10a1104ae57084f7283601cc68681010f06427c0af8127066a1e143ee83690f0e2024226845d0692286408882ef16a209ec04b9357056a133c18e803b09a608443899339047a18c4076846b03a212a41c58434820342549c9810703aa317a04ec33509ee28646c0825b0bb61e0c9a28c170dfe427c10182071c5a057c2bf812b024e2d4406181790b6d009e00280271996332465f8ccf21e605fc5f585170a32096c5c7834904be07ca013c005013a1c9c0138c071a3a040468b4027813a009c1a48d251a5205fc28b851904be12ac68340278e4e009c6968c13020304040bf40278e4e009c60b834921e605fc28b851904be12ac5fe4027866a0d3c1b787db0fba1f7c84f87850eb24a1c84a80b1015a04040bf8ae1143213dc716815f017e001c0938773004e12ac089402794320d2417884ab004e34345a884eb0b261c5431887cc82030d3c19a836f0fba1e1494380ad016202a41a485170a324cc42f1825f0e26180c2ad827b04750276080809d04462ec204ec10104462ef45308351013904065dd8d2921e61eea04ec33504462f041b787dd0f0a4254083838d02fe146412e866900af155423e4005800a1cd46948ccf15c2506c68e822309ee2f0402b8c9d1c2e0274171879105d2317c3c281a916a1015e39a8ccf066a0dbc39a8ccf1a52088c5e087db0fba427c3c2815f212a048c08381d518be4e4c68684eb091e0bec2ef814d08fa)) (q (ReplayFast.packedGroup 6 0x34942828c59068a0a1c0c8837b26b5007e02e801f0049009e99491d905c9007e7bc8e81247a007c0138c1517ba304c2eb868c804f3de4740833506de1f6c3ee80ef0f0a21d494390951c8202a405880ad020e2b7c64d8d2b05d6009c62e805324221ab47fb4027942604240d28b4f04f6025c7298f1b02921252012c05d004e3a0419a801f06de1f7443a8e4115be346c64d80251a55009e91e83351d9a0d8c8af80270be20d3c1b787db0fba1f8484f878510ea1d6c9438e41016202b45098adf1a3634ac27b8e2d0336057c05f8b4f024e09ec04b809d1e35017691e8741003e2b6c36b8c111a4e017468b86a100aa366c64b807b18b201ac5a582e90a4a03560c7807480d70d1413d809700d611948f2407b8de20cd414082e3090e435c3ed8d070c860b0a02ec4f700ba325c2978e1680bb017468390d718b20d140ce8ed10df9017635184ff06c61ccc2ff8605066a08842a186eb039e153c8c9847c803f48f400f80551d020174038c35918290176740801f0d42366c27f833506de1f6c3ee909f0f0a21d494390951c8202a40838adf1936017462e8345265245c402982e5169e1ccc1748319290601d202ed3931a1604bc23740558d4248f427f86fb027e11d491c8363273612fc21882db0ce6161c13d8311064201e200fd23d066a009c1a7836f0fb61f7484f8875003e390456f8d1b1c2e326a00fd23d004e13fc35183630e6618142ff801f033a03ec09d8137028a42140608052804f3054603893114ee175c720869509ee0d4443980b1213e38b43d0815e803f0cd41a7836f0fb61f7484f878510ea4254720810715be346c62e84f71c5a4e4c0af80bb1a16048c17d822128d20b740a68d5f00e1005e00b8ccd1d322e3a00bd3ed002e009c438801e804f34bc694941b22fe2f0200fce391d0207a496e8bbf14c22ec49f8878f1c2d005e3dd8bbf08762982002c00509f6005c00f8cc9199e31c40138315199601542138121196a0a8c0808c3280ab33240138315199631c402a8cb5054630cc03d8b1f05da017203dc315247a0d2427d827b012e050403591e50a260e7498c885501da065c32385b280bb33240138315199631c402a8cb5054630cc91e8beb0692264c55684fb163e06f402e85170c0a1ac41da85890e660e0c2dd831b02a9017622d923d037a03540d08593062a017403d40d581ca035405b80b50d12030203dcf571eb603dc06f85bb0b6a16bc0a7405d8342164c91e81bd05460c541ab80a9016202b40e1807b03c20174426884f1efa1ee43e2819480f7068422d814b028a046498a8ff30046037c1d985ba80ab13ec229862d01fe01ea013cb8f1b02096c2ed878917d61d6c958860b0e52332c8578ca8803f001400b8e81003e009c64e80550352317c21993311a1a06dc032d32900c906de6948d2d05d607b4a3e87dd0fbe02a43c28759212a041c0298b510b264cf433e81b70b7645342b041b79a522d442c9904a83530d240d4845d00e6343423186310e26178416786e883530d2427d8d2d054607b468687db09d61f1487885e104be0ed46fb93bb20fd015639f805518be116c994866121fa01d41748b5104f6025c0c2875704021a5c8f84075866a51f41b680a90fba070c3c2813900464254045930480ab121c3ee8785212a4e4c08384731a19009e27d923d062a0154213812100ea009c6838d25192e0a8c62c8101a662065c39586ab05b2134c895407586924edc8369331030a09ec04b81f700d643e42d980cb00ea1942013c4fb1d0248f418a84270242009c0d4833528fa0db405487dd0f0a425408381010d5a06dc99881f3032f17fc0cb82e505b217120f9c42709f606fc39541b797a24c3c58341a9866a32646448c2506de1f743f087df0f0a1d6c3ac9287212a02a408381a900a641b20d4c1011622164c0cd94112679009e7408295276e009c0d481ed054651f40e887db0fba2b1c4e880b1015a03bc3c29095034a040459c41a9866a1c944bb9094804f0cd45ee8027191104861a482df0bc2097a02ac315247a3a0402a8d25140e2b6c64b8c1105d607b4a3e87db0fba02a405880ad0f721f143c29095020e01ec683939318b206a45a581bd032a04841da8383262906560d085f123c2065c2cd825104a617143428309041202fc1728535089d015618a923d066a3a040ca81b700aa06f4836947d06da1f743f087850eb6425408381e10c0a1ac41da85890b76112c1f741e181520c5491e834900ba17c48f081e1032e171426985ed05c9078662d819b160d017618a923d00ba04860df812080bb01745e841c3841e49ea0dfc6ab0c52134c983405d837a316c583859303424c547f980df0d9216ea02ac27b062a0d2419a84fb06de1f6c3ee87df0f0a1d649439095035202a405880ad020e4ee403d8c4b0216015430286b1076a1ccc18d927b046e061c09c84a080ab041c03d894b151648f45e8809704f6071c18a84fb037e017439985f10f72015480a8309057901761a483190636017411e41bf98960c5462d809704f619f4355933d09a6164411d8c410a220ffa0dbc195062a48f419a8e8105020b8c243947d0fb61f7405880ad0f0a42549c98107021201ec6848bfd158e274407781a5167209ec04b8054834b121c3f087af05c6164c0d081e103bd065618a923d06920cd474084fb19320dbc3ee87e10fbe) (q (ReplayFast.packedGroup 6 0x163c040402186a6008453b8a490bee0cd41b783790fb61f743f084f521361e143ad8ad10e3a4a1c84a819b0cfa041c56e8d9b08e64e6c563814b27262a2c33090fd00e900861a984f9066a0dbc1bc87db0fba24c484f878526fe00840b0405589f20cd41bc893115f6304c17a816a806f001402a8036805b13e40168d2480ab024c36a83490df2015400e80cf15162a7424382e30fb60fcc84d810702223374563847315a1033e00e83cf069209e4121816d00824c2c05490cb04ea033c2f08187031e314427d8139059e1594309849e831f0cd41a986f3090e0b8c14087dd02d605a43a6416d803a1b540b68c24803b19840468027003a04ca0b6c6d512d203341a482790486025c14a8191015205b40c790cb04ea17c40c3826d036235b489c84d283230cd41a9875c831f25a4066820d069209e412180a9219609d406780f90e0e1c2c0c3844b18fe1a640b685f101a209b401181b109a60a4434d850f191e12a4644416d816213e41a9929f233a220c44487850f2e42543a4816082d713e419a8353064a51f430683f30fb602c407e909f0566058208cc45b004d015636a820d04f20d4c38d86f30e7e054c02a8add153a046434181ed28fa1f6c054909b217e1c7454585f10b2e033495d4153866a05a40b58a0f12d21d341be4055819a1b54121815300aa4edc18c8185011a009c153801d803a02720a9c4f9066a0d4ca3e8f7107e61b4c306409384f20d4c0498bbb15b602cc27c94870f06427c9bf8161024602ec9d48041192d024e1a9816d02a6025c0668093044607a4020930b01522ec4067818f16ea198422d921f0272008c0d793f2831f4c2c5d8848705c61f6c1f9802902222e9a0a9c27906a6054c5dd8adb1a4a353424b82eb192d054e1a9815302db4b745304153866a09e427c8223177a024c5c0802d805a0bac1cb4093875215fa01bc0050e3605b40ae8349006e2b6c0a98367192e0cd404b827b01464e9c020930b212a02a468b8107064e014c0498c5882a70cd413d9357098631649d38349212a4e4c0838d0709d6197c897847b08aa134a01bc09704f6028c1a4871b031e29dc01b8bdd06ce010498580a9180e0c9c04986c717a1024e27d8295090e1f6c2d182931aa900de53b809704f6028c1a993570986024c0d9815309a600dc18e84cf27d1054e5e8833506920d4c89793cd17f900de2618bd104f60d242f084d30e0e054c14782910a8603045fe81c32726008c3c18187006e1dc2049c4c317a2028c1a4849d2756024c3c1839927262ff427580730aee44ba0c7c35302de0cd41bc836f09ea1f745688785250e4254054810700a611cc3e4416d812e1c6c39f815d04f605b45038adb182234943d987ad05d6316464b8189a3e207e40d9819082db09ec1a9816d15ba0cd41b787dd0f0a4a1c84a80a9020e014c80b82f1151505b627c816f18260cd40c4816d17b90626609827b0692025c0c481b3036a0644052818f17a1064613d8349030a0a1c6cb82a70cb204540c9418f98260a5485581d1180e13ac349825e83130d4c24e91f10fb64efc5e8416f89f215f20aec15d02de1eec5dd416f866a0de427c825b14c105763dd8b66814716b40c4820080570d24106823921960d9437d91270322028c3038601038a1354015412b8e6a04aa075c28706921acc0b780eb060d055627587190cd2053e108922e803f1cd400f414184f6025c0a0414b94920ba454e414586c64f6a0a0c3a31bd504be64d82e9169d04667648adc804f09dc1068026820b112c04c83ab02021a3c35881be8203112c04c83ab24661b4207fc363221e45b42c0873281f7112c73340ed888a47ca06dc3bf0e19027608a8119004501ee39a87670cc2178421086e880bb425418c81070355015613b820d276e41b48938027811a1af2012c1cb255d007e94586a30cf6135c26686070c020c7401d865d0dce1c4200bc2f125e500160028017003e333c0128aad247a2fac02a8c7100ba32fc2138ccd06863324700887b06e64cb4083807b004e041461985ff0b7101ee66683431992380443d8373265a041c43c875b0bae1a540548873004a2ab491e8beb00aa31c402e8cbf084e13fc3788ccb00f630cc06d86ad163e164c0d0900323d2401a03dc7c506b60a0417382a3010e0b0c65a81230ae2470c654867d048e098a02ecccd0f4a332202ad23d17d60d6c66683431992175c76683631ef2332c8af8cbf1c021a542f8887310f202a484f875b1c5a098c05d8ca90896026407c827b03362c7a012d23d17d613fc66683431992175c55687411c021a54439887b0152427c1b981c3265a041c0128c711c2e32fc3508d9b004e30cc1a2932922e20b943998319054e063c09c802301160532013c3431c0221cc84f8e17197e0d6c378828121ae021c65a845308de0f6c0918ca902ba1114124886e804b2ab491e8beb06b613fc351836300aa1ccc65f85ff09ee057c09182db05ba074c188832103ca155c078814c803f001400b801f1a5e34a4a0d8358803f48f402e801f15b61b5c6088d27004a325c04e8d17247a30440768d2504e2041403d8319004e3162076c2eb0a0a43041b5938528fa316468385cf0c6202a422d8453023a11f40e19439027214f204ecd27066a13dc70b812d0f22427ca4687850fb6041c94387a901522d2c06d80d718b100966938ecd02fe) (ReplayFast.packedGroup 6 0x1445af4191886615cc0c8819584362fba0c8c447096a085c5f3418f94f629f421984b514e5062601782b282ff2fc4a368b6a82fb04b40444179905604741a2816f0ce903fe35180fe82ef511425784ad195905be336937d045e49920b6c3450295059e199821c80c709ec031415d975612cc5cf4149866e05241b74153866a0dd20a5c66727fe522c37786e905164e320a4c7dd00b244d2098c3630d4604dc9e0412f834215d208ad20708fd03b618d82110605029637c827700261f3c06480a481ab112c1ef40d1827604dc060405f867e1f6c3ee909f0f0a4bec9bf928702b2016c05780ab00bd033e06290ea81430a3408b90e2810303f4038c10f0565017e085813080ab1c54878855302fd0136102945125de4e0a016c319003b0c84145803280370d4496e400f8f0a4cb4083834522e21a849948d3f0dd600ec18c9318800b007455680050e36003c00e8ccd19920d0c70088732136175c39e84f905aa38242f88beb0e3e033433e802d04ee0e1c136830f06c231c466e9197197e332c6cd801b01a21bb406081e70a3d00b600e8cc9001e33341a18e0110f60dcc6c08b8e8043032c011401d800a0d4c007801d15be0d6456d401d800a003c00e80210432083413b804d140e349c01683370b7a325c02091c701521c147cf90bf0ba6082c62c404d8042090c1a9804d066a05ac8a2910306b204ba026c02104ee083412183530b7a0cd40b591e7066a1e1443a815b1c8202a464d90bf280d00de01381150d3900869f680211a4e3a645dd402186a6088c1fc8bbe803b001427c871b001e1cf40ae801d004200dc5038080806f0d4c19a837900e1008613d83350042349c6088d43274e4bac9f88d7d265a18c42e784190152041c099920f0476316477a829d207d008627c835302de305449885d71c821a54439887b0162427c1b9937f055e058200ec01d00aa281c5a58c110caa349200ec4f9003a281c6938c111a4a14140e4863b18b2325c6838345030a0a1ca20401d84f605bc0b58c1518260bc42eb869517a202a4031401ba1da507c27d82ff0a8d003e002800f19922ab4010801d163e00dc00d82770e4e31c49858cbf01261e0c0268c330cc2116c02f88890f2e4dfc0919329069215940c984d30a66133ca31405f84ee4a7c38f85f10cfa03341c3826d0e5201763758fad28b501369c9929b047e32d200dc24309f20d7c4c986f9171e017c2ed9487067e006c3c186ff268a427c101820702ee05e49bf81611866016c1a38745018631c43b78125077d00de556801d163e13e4664871b0e7e332c2c980370692083413b872718e20bb46e186310e2a1c4c27585e3196a4ce47d1403799962ab45c7805f290e01343c1937718e1007604b805d0142007461980370daa31c498580cf197d00de44188890f0a1e5c2408036819f03341a48279253e1c7c2f8867d070e03441368d9b063206c43a8819281431b54638834904f2025c0e3824309f20d7c4c9871b0e7e332c341930b1f321c7c65f80bb1106221444481190f0a1f1c3cb8c33276e4dfc3d5828105464a6c084849101420b1465a8107005e02a40b38135029209d407c92951e81017613c8cc9171e017c2ed9487002a1e0c3c480cd213e20049bf8123275231c470b8cbf0ca232a422280ed083a32d420282588043003c664800517d6096c5c7802119922fac58f8aad0bee13e41af871b2546467444188871112048c3c2875b0f2e058405d805d019e31c49858cbf0ca232a422285950749033e5568beb2546220c3c285f7233a048c12d8b8f069213e4379939b197e033c61981d50012041c65a8157089a1ec4208840f1b8d033e9c9929b006e32d4083808f0132197c18b912e80bb1e5c664825b171e0d2439f8ccb0b2643240cd86190882111424885cf195230cc9be8717267e32d2010c27b012e33245f585f7155a4a8c8ce888302461e1401080370eaa30ca01bd3052535008655684f906be2fac66492a311121e5c0b080bb110a1f1c44187850bee4674091827b012e0d2438d873f19960084638930b197e00dc9db91f11bd64cc41958f6f0af616cc974844b0b5500de13d809719922fac2fb871b006e30cc8f881850d22414a01bc6830f560a0412282c480431c6c39f8aad17d613e41af8cc9254622243cb8161017a02fc441827b012e071c4c98021031230ca010c78525360424248802f01b63c6a007c005006e00840078adb005b0cd45a5835325ba2eec13b802d192e4c2c1749375019e345a016c02d04ee05c412b82ef18b100b613b8d25005a0bd412b8c96801f0d4c19a822300ba29845248349041a09dc1b787db0fba1c9c84d8785153a052c943909519ba02a40838ad10aae432c11b85e102a611cc1678ac71b36003c06a8a8a82a71c6c39f901680bb0cd4121835302da083413b81530e4e05ac3e0836f0fb61f749a5878500b905ae19a83530de60c943ee80e702d5054e121816d06a61bcc393906d02a605aa0b6c223066a0d4c579891306de05ac3ee82f505de0ba43c28bbd16ea2e043af9094819f1f6c049c3810e8d00860ae8021140e2b6c040cc11000e2d2a007c33508e1001e19a84f906a61bcc1b793a70fb61f743f09287212a427c84d87af015a02c49bf8161253e1c7c07e805b000e17ec2fc8249049a0f0400787630e9a07bc31183e7050a05f417781df03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x337c79183ab089602645d4840107fa153c6d480470096014c59d8105000e344a038c07119a212d42198cb680e300c402f835b0866508c1d5844b013210041fe854f01da12d4223818303ae02ec0388cd881db10cc1ad84470306075c05d8cbd00e3065c364405f8062017c5698aab066a0d3ca30810700e2037e1ac8ad680e30d3c1b787e310061f743ff944b088e0dfc6a8405f8062017c3a08071069e037c5718ae507422b9c7bc8a9f05d607b49c290c128fa1f743188ac901521e1443a8453265a041c25c847d157a0e3c1c886f701da49ec1fb40df869e1d0419a836f0fb6426c191814101be12e41ac8ae881bf0d645768ac1088e112c24d80df205505061ac942c82672b348bf8a5c80e32ac45578ab3068612e45538099088e175c28584c7082603a202fc0310866017c038807995c612d4564407180e20d3c2198079010612d45758129866a1312041cacf073e15f203cc43301062b2c259946123aa01e455f4083886612d425c8ab728c2475403cc1070152014c08240718866018c25a8f2314b9018e7918a6480bf10cc296403180062f3c0018bd30006086c5354003831e017c018807102661b64031800307ae13cc19b83450e021cf403c814b180a01b45ff4079868a020c143939b027e476413d80788107142c5ef400380be01c4099806309e60cdc041805f031e00c4038813300c61b64380873d07ae0cdc8e392eb27e218c42e786e90dde050433e8003233e3e64174937b024a04a446c87830799020e2858c1c80f31aa49e18475273648e493b82250b0e16c493a81a7063601e2031c071031e017c01881330db20cdc1a286c5112a29fc278806314e60474933866727fe51a48b8818529160c841458a6d147a0dac283808326da173c2df853f0fb617c42e6909b0076517c2af868b07b9018e19b832d02f6129c259945f010629d4538867d08b647f40608063273628f2099d2c10d722fb2038c18f00be00c4038813306a20cdc27981b50a7206cc49391992126071c0b041b3831e017c01880710266071415b81b3181107160c7805f006201c4099853906a213cc8cc909302c2048c092812908de24b40e283cc836b0d440ce81232332424a0d9c35102f3466470b413380e20d0c279817880e329bc1a28a7900e229cc08e8667291604cc5368a3d036501c65378071094e29d2038c45b1e0e1a84536834d096629c48fe80c100c628f49c2846728c100c602f818f00e207240da835103a2499c06e86671ac61c0439e920f00622d848bf8bf483a3072402f81b506a20f5c0e941c9831e017c0388a6f14a61b648bf8a7880e301c427981c906a2074493380dd1ac6025c96c81232332057a0e8c07103920d440e981d1094e30248bf8b6483a3072435081d083a72d8c8bf8bfe83a30d440e88b6902f64d720e8c35122fe4664259909307f62d820e4c4f30e0250340bcc50b17d901c65378a5300e229cc9338175268a29e2038ca5314f245fc1a68a6d094e3c1c53a405f831e017c038817917e105fe1a884f31046074c41241799836086c53e416f8132076a040c33506a244ca038c3450cc201ec0bf8071023a4ffc0b7882b09d600240bc84250516169404c82fb0dd6048c947867d1dfa467c57e407180f605fc0e48351010207440f0807117be4c2c604407189e63544379833506a213cc41188250b3a427c3c280e717b22f6c8498161212a4a1c0938070810313cc03d866121fa07ac19a81d101022ffc5ef859d0a0612cc22081df17e90206379833506a213cc6a88823104a167484f878501ce02045ec41df81320eac916860f0801074610d8c1c839313cc5f38bed088e3544411909f03922fcc1af937f1e6210f4091867d0be207442538be883a34ca403e864a8393198439a83b10a9250d20bfca6f14f20cd4223807b28b229fa02fc18f00be499c06e8d63012e4b64091817f14fa2fc484987910f0a1df20bfc0dd24ce358c04b92d902460d1c2b78433001205fc5ea835103bd05fe53781c914a5017e0c781d100be05fc60141dd832245120bfcbf106a224f4279817f0fb61f740e9d09f0f0a0206a30909302c20204943405f83a607740f2805f03d607cc5b48bdf183a02cc02041eb8cc20d1c14392390d5211d49c082a903d61baa0f9c33509e6088c5ae8b6d03d316746a841e586a2129c602930b17b207860ea810728c1017e1a88c0f17f62d94497946d0fb6064402f41df8a5e424a0eec6610e6a15240ee84a716c6088c5ff41dd9812088c5b241d389e6066e0cd8bec83a329bc52981cf844629e20e4ca7f0db229d4536935f19b906de84f80f505f506d674c8b5e831f063c0da84f3036e24ec5f78351066e4664849816107ae071e0de81c58f0a0c2a0dbc18f036a13cc0db893717da0d4419b81bf858e12d484f909302c206f43c2878d0fba21f41e183e2837b016c3d38158836f063c21781b594de29ec53c83a114fe12bc53a8f0714da0bac0d9c34d0a550646279909f26f6424c0b0947d07e604940c4418f831e06440da81b3183e12bc60641b5983212bc60441b389e606cc25784a7180200240be8be0836706cc60584b517f600241208bda83672fbc0d4c4af17d103ae075916c82fb111c0be41a5a26251b20c8ca7b095e29d20c7c18f09e6064460f8bf1183612e425a8bf918063544411909f2126048c04c92d88337) (ReplayFast.packedGroup 6 0x19e0e4804904860a5403380750cc2090c055410b868e1be40b781d481fb4514057c351032205a40f740ab86a20ccc279935d28c21f6c3ee8107021e042c233909f0f0a424c0b0948702460acc0a680e701e2391a033c1c904860a54033807586a213cc9ae94610fb61f7484f878521260584a43805b01fa02bc055811301861db43b940678392019c02483470df2088c25a84a700ea34cc68f81dd193e0a1c1b0813f038e05bc04a936683bb287c1a88333048607720e4c1c900ce13cc25384b30cee33546608cab1b021e0c3c2909f213620949bf929f0a06048c2f884410c8d077e2b586ea83b70d840e3406780920744033835103b6088c68784af19fe3c1c90e8c8a83b7019c02481d1048612d425384b306a213cc9ae94610fb61f74087810b213e1e148498161290e048c15980bb137e19444fc41d186ca1cd433091fb031e133492c8730839313cc0288cb680cf012492884f300a21922024c1d1009229645338a6300ce01b4534406794c6299c35c84ef10e2297a024c1c903b607440248539175e01b45d4404983b60d0c0e481d104862e5c5c8890f17161e7c033804902b6043c08581be8393076c27981d10686072429c850b1751038e1a180e2839307440d38b8b094e12cc5c681c91711076e0e88bad172a076c5e6891f09e6090c0bf80cd0a06129c2598441176e0eec5d041db83a22eb443684a709662edc0e48ba083a3074474c8ae504462aca0e9c59d0ad9037604c859901ba49c20e8c4f30486074c74c81d1197627841a8946d0fb61f74a30909f0f0a424c0b0948701fa1d4a0e8c4f3094e12cc0288d211a6a33cc06681d083a713cc74c887103a6129c0288d1083a7014469041d188960eea0e4d3290d421da477381ca838f06b499141c590da29a20dfd37f05664bea0aec1b5176901ae0ae84b500d506d625384af175506ce5be84b5170906c63188fd483332cfc25a8b5882df0a1c93c809d02a305443b5416582ca078c0f8827309b61baa0b2c26f04d218040f381650dd500fe156803f0332494c0b786ea812b02540a641a7971612d45c940678686019a0cbc3470add063e39a8766830b3c6c9fe902c82ef06c42d481fe809f09dc1068345009d05be28d85170d85053e564881f14b904162d8820081eb32bc2248cd281bf32dc97c8cbc818f21d4236407b80ea343c25c8cde80eb12d42598cf080d712e45cc40678f3e0562025cae515da1a9c5604049868619aa023ca5d0966296a007ca65096a2972003c0470062003c0248cc115a60d3c279800702923482003c9f10cc20cd47918bb300f6348c9d3800702b62d0c05486c08093003c02380310092012c10d84f300cd012e10d844704b6075c5c6807b198d0126555834f01be111c1a7825b28ca297c03d947a801f011c01880490096003c03584f308b60d3c15287db0fc6427c40181612126140c05d812308824bc41db80c128c2070c083810480d700c402380490096003c19a84f308b60d3c15283390fb61f74220909f0f0a058484980bb02464bc41db946102b6041c054814d012e023c011927b06420c4c9b34065a13e017e07a814c801f017c1a78f2314c62b9427d8149054a3ad41fc84f10fba18c42e78ae7029e003a02fcf2314c6116c1a7866103d6019487e8a9f00ea0ba40358a4a80972abc279835b0096334c005909f02c2057c05d81230ca232ac2128f5080971984219804b196e031c2598caa8093011c01880490436017a099c0ed0849017e099834f066a51841b781070fb61f7484d88750646017c065ce4115d9017e43a84fb26521a8402f842501960d148b882e50e660c6469f8acd09662b02099c661009610cc1a78083018e04ca0a5c449042d04ce9e887db21360c8c074c4b31585032e06584b30265032e52d881f158101260238031009213cc06580e90c9a1ae466d4141888e060a074c45b06b613cc35084470a06208c414909f0eb6057c091856509420edc07480c103860274082c023011e0532074c6a10bd603a42f885ff0cca0b2c37540e98d4213ec994873306320c3c18d8eb10cca00eca2786ea81971984219804b018e111c0eb945c818f0eac22583df01320ff406580c70a22027415640dd90e621ec84f837302be4c5c996405f87b6112c26f816e80971cd42a4404980962acc1a184470bae142c26380e9070a03740248aa88097111c12d81d714b201ec55a40478062017c279835b008e012c0828d1f13e20cd40a081bf1a41050619a8d1f06b612d425c8cff19ce13ac415866d26fa0474004809908f61cfca348c9108aa0bac79184e11766134c07b83ac820b00c402f80470436012e2798cc10096019e35c8cc4809733041ad84f3284205dc275882b0cda4df4225873f023a11ec23e844700a211541c78183171a0b9405d932b09a5011e018805f06b613cc023804b0436019c08284b9029234c2082c35b09e603b4080c14919e5019e19a835b00ce34c429b8d0e80cf13cc25a84b91a22337c163909f02c21bd4849404b8096334425a8cb7097203b4655404b89e601c425a84b9009603b42238067195d03b622984fb0756112c04c83fd07220fdc20580c7086d01c635c8cd680971ae465d404780be00c4038821b086603b46878f2309662f0c67883ab0896026420083fd0a9e36a4023804b00a604042c185b481db10cc25a84b913ae)) (q (ReplayFast.packedGroup 6 0x49a402c812302be1e4484f88750fb65144416805e80730d6c03c8039103e01dc65b407986b651bc671945128c202643ed8107213e4fea03bd451218604b201fc295003a000c1ad8025000e13bc241803f00ee0674351812302be12b484f87db27a202045c483ed24d101de0048295003a000c012800709de120c25684a70e7a01dc19a80790cce49a49078ba1173a0ddc5d14079812a0de45d4407781022e24333920f24d100fe0048295003a000c1ad8025000e13bc241803f24d2012419a8059008f048c276403f894e120c0408bad02f22df2004c295003a001c0018025007e129c2568075008e00240ea810728ce1e0c3c2909b0fba514406f40758cc20d1c0cb873523f6063c37784cd248a1cc418c945b27023e0c7918ca4808f00fc19f8295003a001c0018025094e08141ad84ef008e499c934937d00b205d42e7812302be1e443da821e808f3c8c0338c6c807f0a5400e8007094e00942778483000600fc00483b101022ea42be8094807f0a5400e8007094e00942418049007e065c10d8ba8807f00943308295003a001c2778483007e140c220804724d234ec02c8425012e0a240a185b100ee1002023c483015e0252012c025052a007400384ef008e12bc0288ae2808f0a54012801d00ea001a012c295003a001c0128003008e3a642578f2319ad009614a801d00060094003866d26fa173c0238079009a05d49324079895e002463a87991c2d011e14a801d000e12bc241816904362f0a01dd45125de059a012c295003a000c0038483004a3c8ca104025852a00740da8006803b011c00e8025018a032406c804700f200ec06480c5004a3a642578ad680f30324062802500f2036674c8ae880f303240628079004a043c74c8aa28193031403c802514ce29941d081c4818b011c004843301c901e6012804714b201e474c8ab280f32ac421984af155501d62578a64804b011c012801da4d201d402c80c504f2499c0c6811d0cce1d84099801d02860a249ff8425061e483c39e80cd02c901d613c811d0cce1d8406481af1af209a418c93fe803b4df40d58319051247fc00e403b83b600ea02cc09725b100e6439887b213e0dcc08f403380b21e42012c047052a0094019803900f2002406c845f048601d206cc33506a213cc14a811d08be3f5431880d90e06042c092887281b32edc2578bc880f300e414a804708be090c03a8039052a011c073833506a20094279845f0486036403c909302c2042c1a884f301fa06f4163891c81cf00cc02380e5823a13ac336882b26fa1cfc1b2847d08f6155426b845503961ccc29085e8807300cc0b480391d32039a01cc04710561cfc9be866d068e13ac0198025023a11f423d8d6309c6115401c9437078e1b2a019c025052a011c1218433007600cc07880e4825b0d4427993f7024b03f41f5410b823a1e3443e81b125d503c622f807481cb0cd41a8807921260364279835108be0f443ed87dd0f0a03f206cc4f306a201e40b09093170e247c57b82e9024a51f40c494608077116c08e828706c249e409f85450d023f540a686af0cde039404780f101b20ca401d802304de17240534033808e10cc279845f0066017c1a0882d10e621ec1b9829509e6427c085811f81fa057a085c35f06ae21b463c40fda13e1bc40b087cb0379017e0288cd2806713cc5ca83430f150096023811d012e009401980c501fa017c1a8935d00ca1f6a02fc35100f2017a062c279050e06b49d292790316008c06282130b4103f62798169029a048c073882d10e6427c0af835718de12bc63a40e7998a12bc66b40cf998a04b463b403384f20474336882b26fa34ec08f92650ec21cfc18c828b051206340e58033019e1d0a012c097008e047421981db029a048c01283512126427c9fb8079a13e1f6c8cc8bc903da2e1a012c047086601e43a084f3023a140c07380fd06820094932847d01da3bd2012c6310cde196c3818873213e057c9bf835718f213f401240fd81da03d2073cd51172101e62798823104a427c43a909302be0d5c367406b98f2019e98584a7197901265c88b7b02fa2e32023c06b00ce011c534804903a2003a023c06700d629740248a6300f2042c52b8047094e297c22382d70be21ca203cc067001e01ae024806b03a20124035810b00ce090c03c808106a20cd404a80af01fa2dfa057c4a726162df204acbaf094e2ee201fc35109e6208c412909f0f0a057c84a8123020e053404b803e81032e2c2538b8c80f30124035810b09e6019c03c8081012a02bc12a8b82815f0cd403580490cc2019c12180af0f061f6c84a9447020e0ba415684f30a061104288825517522bd4259809721ca2e7204acd51178d01e62798b9717162e442598b891aa20eac36f406b89e6019c03c806b1e0e06cc0d380951786039c6a84095896a07b41198ba880d7019c0358079836a13a40ae406b80ce01ac02483470df2116c03c828724f205bc0a8813f012a008a03cc06709e606cc0c88079038e128c6a88bc2838f2ebc25a8bca8323019c0d34169972612bc5c640e780ce090c0d9882f0fca07b45d5891d02fd01e619a882f0fca07b42ce8bca80cf012403c81d10216039c03341139592129c56940e78c8a4b72033c04900ce01e40e88aaf2582014203cc06701ce088c03c410f869a4872073c0670a5902ae41280e702fd) (q (ReplayFast.packedGroup 6 0x11ec2a08476809b0134079c4b919b234cc224821715d5013625c8443009a00c40eb8cd101e62b8a026c4f10a0620943c288230676043c248929b005e0424026833919a1043e5718ab106f229ea085caa7097a2a5a07fcaa707422b0207dc4a3095e0cd427886f305e24efca3e83f30c1a4bcc3ed80ad0162042402d92210f960ac2079c443042d03c657691df1525039e25684b901be2a3a068c09d0d39008605a802080ab00c47228a9080a71a8c0a285ff0c0a08842a181de805b067407f813b01a20274029402b869213ac02a87750692055200ac6fb04ee0d940279127005605cc2e785e3005a005485a404786a2011a027c0b7009d0396241800681bf0a5400340b5816a070a03ec6a500f9036627c83d481af049c3c288750bb900667c48018809b075c02640d59586193453840c98062310c3268c48818f13bc2798aaa818b111c0fa8d5080d701ac66340b9811603ea059c2ef05c62902057c4ef1aa212bc57140a1994a32bc61680c724d5026e61b84af1861025665d84b519ad012665e84b519b1003e61784b5186d000e001800f0176033405784f303360d6c0b087910f0a01240078003019a02bc27980bb03360d6c0a0406395062aa486b8ab2809713cc0c1850306b620943c2803e808f0d7c1ad8bf2807f00c49c98be680070cd400780bb28520cd40078003007e03340238a6314a6111c1a7837506b251842778a67020e044452f806314b9011e00780cd0856012a012c1370141007e3c2938b27262b3200dc37106de0bc436e400f801e006c02384f3003e00945c88bed06b63a646c08cd30f061e1484f909b104a057c2818443195603b466084af1c2e12246688c730e3e08b466a4025803e011c279801b001e000c04a867716de354419e833b104a2e543c28159020e0094a1384b9095e1e740768b8c804b15bc1878024812b19dc5af864d172d014690382f9223d007e02384f30036003c00f8b911d32360466987830f0a427c84d88250a06110c65580ed198212bc668925100f2335200fc04709e6006c007800300a219dc5b784471aa20cf419d8825172a1e1400f8159284e041c25784b9171a1e742e3947f09760222028c4f30cee2e5c2238d511e62208c84f802926fe12245c640499b022e4200fc5e7003e0122026d09f0de60d7c3e581be808f006c52c850d0129006e0078003009a13cc028801b16ee011c5e3809b1766171c0768b83173a121c221877e8137000c5bb835109e612bc06b8bc3170608b40a48bc4808f0cd427993a7212a041c0238bb301da00a431a8b9c808f0cd41a884f3095a2e7402382fa8037006c02640818c1a048c2a84051843601360078051009a02041118a531c8a299a040c003007e0cc41118a53088e0d3c1ba946109de041c52f806381da11cc52d84b900c50146007800300a22a345318e991b022b943c284eb0fba040c2438a4b153e025c13c81ad0b424b6ca0b826d06260854922862a80a3003c001803f044601441a9834d14d2295c2e38a5f09de12bc19e8a65003e299a028c05114ce0cf42fe84f109de299453492b114bd0146198805114be03b452d84b914ca179c2398081020e474c4124051888e44da026ca630dae4b7201acc2d1862129461d400f801e026c05784f3006a32dc0288b8a806b003c04d80af09e6000c25984a7009a1e144128d51172233043248cab1d3219c406a803519a502be52c8aaf04b629ba04dc00f01362aa465b86771715026e00184a7009a1e243c28801104a0254279850308820954660864908da4ac466a409594b22abc0598778809b36040264083a13e426c03cc48b26fd003e007808300f2086c5d493930f06427c84984a70966048c5d98651173901e6007808304460254791807917fd025603b8083866a000c04180b916ed020e2798003034a140c2208223189a3a646c08f23094e12d463187850062314c630846d0bce319203cc9d7066a0d44279824328da1f6c3ee909f0f0a424c0b081590e96056a03bc3510ab9003e001803f00f201dc9c990d7096a1e143ee84870106003c533822d14ad020e025822315c62b9400f8a9e80f301e41cf8ac900a2297203cd393096a12cc3c287dd104a020403c804a8103298c39c8a6880f3121c081822314962a7c55e809b15c501de564822314b901d636c946102222b240418a7280b31b64a308111159d015e1a7855c809b4e4c5b7404ba8a2073a01fca8d0446295201dc0a9092100e63229464804b1cd432f825d00ae060200ec44715c900269a785d70695000e0048295003a001c0018039094e012c14a801d000e00fc0018039040a002401284ef24ce05d402c834f066644d40268417007501663138ab280973c8c554403f807e00e414a8025003a001c00184a7095a01d201fc295003a001c0018009007201dc25680250e7a00fc33392690dd2483c33e8aa700b2012a03bc295003a001c25380390012009427784830006017c933937d1a7605d42e7827f009a2ad418f8aae80bf2aa4041811280b33bbc561403f8906129c0898acf159a053c2ec85f706ba0d04079403980120a5400e800709de296401c8a67066e142c5314039852a007400480250072001c1a3856f094e297201cc00914d20a5400e80030012001c2778a59066a0de45314009807e0a5400e8007094e0024001835b004a13bc24192370072) (ReplayFast.packedGroup 6 0x302026c33b0c8a17f45768061154500ae56783a11599006e0018017247a000c00b82f1000e0264006c2770896033439380f90c8a003200bc01b09e6005c02d8cd100e2016c00b80c319b2334400d808906b6001c22584f3000635442238823104a060c84f87850176057c1e481230ca2330c70b8c75005601340928cb88187005c02d8cd10c9a022202dc01b00b60222057ccb92726508428e8782813f13cc6348c6718aa020c00540898036005c0ca8c188037005c53d8ab1066a006c06f84ef065e2b8a00dc017000e29ec558834f066a2a3c00d94610fc604444018acb01da02bc56a408182721942032c33b104a20c441740178112005a026c36301d5005e003804d002e00c4257812700b70d6c0038099066a0dbca3087db020e0192026c007002e12bc06f8a8901da12d45434017809a001c02d835b096a0a5400180c304f602043a0809f0bde005c58d919505e6415a00bc017000d027e00384b509e60cec076809f095e047c2858cc4817b111c669409f8a0a12bc10b84471a410206001804d000e016c1ad80c304f612d42798081002e2c6c4c38cb70b260bcc2238d510306208c4128829104e02ec05f80bd213e03bc3c2875b0eb2057c94d858d024610a421686510f9a32ca00bc4b509e60cec17880170c1a12bc05d81230ca2086c67f4081800603fc026800700b60d6c061827b089612d4076802b254e020404f84af163a31bc17981a1088e3fc2040c4f306760202061c007089612d404c8069095e047c01dc4f3088e35440c1882501761e1401d80f8813f12bc08f405b81ce13cc19d835105e2005c30684af28fa02ec04f812300b6518432880c3021a042449785b681cf12d45f380ed035101ee439887b213e0dcc0b082d3092101a61a880e6809b0cec07f80070132000c22584b5095e03ec0268129158a2aa41d5922d05e20d3c30a84010a9e51f42fe87db0fba1f843f194610b1604f40548acd0f7e1d6c4018a9906920a0403d84471aa201a430f829f025904a600380ff096a12bc02680fb0896000c0768129155600ac1788a9b088e403413d8a47254e50c2096c5cf054104a653a8aab0c222b5a08cca750b8e29ca089c44714f103fe00380030e7e03fc0898031095e037c08c8127986203b4090c4b5185d0466279833502320cbc632411989e60e8419c837918c603642208c5306921c5a089c0ff008e001c2578113023201240768cc6823303fc02384af022612d400381190c9a047e65b80ed198104665f492c317cd044e19d84f3000e020604c82f10101042e5468a8302522a4a07fc4b5000e12bc02680f30c9a03ee56480ed15a503ce56c80ed159d006600184af00324b0c916846d012a14449ec4019998a263400c40e785e2139a069ca9107422a4a044c4af01bd01ee288922d1589013653980ed14e9001e001804d247a001a00bc4f306a2005a003c0d301e6001c6788447042e32b2003c0f301a601ec0448007006212bc06f8c431c8a311a044c4f306760224655850b195d022627985c30a0a1f8c1188cf280f703cc069807b0112001e0038c2c811312bc06f821b188501ee07980d3009a000c25a80fb00f632ac65284ff0056111c6358089095e048c0738ca680f703cc1ad833b00060d2427980d3009a170c17884af0fc618349798803024602ec281844101fe0f2497883b50216354403d410b88a6021408740ff9aa2339a07dc33b09e624ac5f283510b860bc43ee860d28fa4bcc3c2874e81e7034c55f80d301e62a14003c4af000d03ce06980f3096a0a54069804d000603ec1e28aa700060d2425a833b17ae0db4a3e84af0fb61f743f180a90f0a1efc3ff88032536041c55e8ab7152e2ae42758453050204d423d83850c62111c6a884c71eea0a8207dc02b156d03ce5538a710c222b0206ac35706a231d2069c04d000648f40698295095a001a069c0d509e612e4026800301a62fbc668835b089212cc28184ff1972208c412909f02be048c15f8cd7005631d470b8cc301cf470c358862d0241034e06a84b901a6052c63040d3866a035427984b9009a12b425980d308860dd2069cc191802302c22485c70a06034c5f040d581aa0a5407340d589722ac425c804d00060cd45718a7b151e1b74224837506de518426384c909de1f6c3ee810702222b543c287ff10ea03545658491154202a41408e41010e2ba41018349026a0e1477a924f0835035656a85c71595013600180d504ee013439f80f3196233e4561835101f6025c36a84e705d6321a07dccf519f216ec94e8b3481e7013400180d509e203cc6568cf1157e0cd40368cf70e4e07a464140f3809a000c06a80f301f603fc25a844706be12bc27887a30a061a0c4118c7b005231f207fc00301f6083413b8361088e0c3207dc10b0e4e03fa079c00319562af419a806107420d4c6408cf3014a03ca06ac04d01aa32c456186e1042d035602684f101aa2fdc656857d19e1035602690db01aa12bc06f80f3095e037c064864d17ca0bc40b540f3995603ec62140d5809a035455e404d81e613c4001804d048612e408984490a06208c412882f213e1e143f2811d1e62440c08f937b288e426c0018277213e1394881944d0b4600a48768cb9023204969c98c36823f4dfc63a897502c5047678a8ab08227000c2788cd115c60cd42b688230b3a440c64f410f89d6)))) (q (q (ReplayFast.packedGroup 6 0x140c4128785250e02a401c873d005603c41a9843d0f4617c433e826d070e0c3c11b8fad0dd900e60018041247a1c9c01c401b8006004c91e800108be006c27784f128f603cc2f2863d02662a945768a93002a3f6a00dc0030002004c066923d0036026422580ed01f202a494387850f1a1f74412887d0a06015c39e801d1f3e18c4907805b02da017e6a88a8c80b7111c5738a4b05de0c9202bc099019a112c07c80a9250e1e0c84d8003247a00041a48727001a44bc322823524ce041495280b30be20b04549401b8006083400084250082140c412882f0f0a00543f29095020e005c00d404994fa2b3402b8a90805f00c486b8a72802700bc5378aaf00262acc9a7887321360c8c55a88791002175c22383430002142c26380c708360c0455383d90011004e00180010256004c55a402f805e1c04024805b09de037c02f90d70099017e5648e4514e5016e19a805b004e05ec8864049805e000422f804901da017c277848d01f5017e017833500b60d3c0a4405b8a1629e202ac6d9029101263808015084a01043ee88250a0613bc2788d030092121c026c0551519012622f910d023229b201ec78310e64e2484a402f805e00f453e801d15ca2b341a7815309de518406f811100a900f60178003000204ac01e84ef01be01d4007403d800600bc000812b007a140c089804580ea010e08580df01ca129c02f40418886111c55e403d8db20e6a017c003016a000401e8a7d003a232c572834f02a61934277946123aa2bb406f8ad7005e02b402a85e508de0424551812302720b8c2ba808f0346068406d8f0c807b000419a80030256197c27586d9007a41542258099250e4254054810701f211f423d839108ae008201ec003000204ac36c8335084a18f4007947b007a140c370811308860de455e403d80060d24897865f066a208c412882f0f0a1f9484a836d020e0a6414b829d002e080c1148e03010d00ae41787e5104a007c1b8401b80362a42013c50b15910056001878510ea4f6400a90948037000c2438aa30daa040c52740178692197c34c847c802b3e7c77a8e3080271934557400f821600c2003c335105e01943f2848706da0bbc58a40018006001c04c801704ee0054279800f0026112c06680f90152006c00080d523aa01c4668401b8006001c225801704ee02640078015003603540138c3700763342013c0070132005400780030896005c13b80cd01f202a491e801b008203b401380d50026139c171809e8037000c003844b002e09dc04c80cd01f202dc91e80b5001e0054106836104d206e40118025003600f461b401b800602d4003844b002e09dc04c80cd01f202dc106836104d206e40118025015248f4009800f002a4a1c3c18091220631a400d8cd721ae32e200dc35105de139a009c003002e48f40098003002e083413b8349001e005400380990e7e112c06680f90152006c0209331006e4ce401540418896009c0218c37008231a2021c4910f0a1f74243803d815e3362013cc750436327a00dc34909d643c438a85e30bc2195c0e680848027000c3938016801f000c00b923d001e0054279801b004e004c00cccdb0d723352009c003002e09dc00980370036001c22580cd254a17c41a2800f004e0054021919d1106048c86a8651019d004e007801b004e00542798003002e09dc00380990896004c00c803c804f0054001801704ee001c04c835100d2139c17582f5004e00dc5898b1500da2c5a021c4af09b213cc63b8c6f0126002a01eccdb18f2431c1ab807a804f30a41d08c2a8037003c00a8003002e083413b800701320d8436a80010036009c012803d0882016a01ec4f30a060c344128c3b21a2336a013c63302421c8c04a401b86a201a427382f5161a0e84585400f8006005c91e8003002e083413b8349000e0264013801b0e7e003c0099331267200dc22580cd00574a948a6803c8027005400b80070056112c066821b18760eec04d400f8036009c00a84f30006005c13b800701321b5405280130176003c19a835109ce058417a80d90331006e01380030692005400b8277000e026427583890e7e43c42f0825f0036010c076809a80870d4427382eb05ea05dc57f402b98ca30d42518c26804f000c00b8277002a001c04c84b500d2009c024835f196e112c01d4027800e000c00b834909d61cfc87887150bc6178432b825f089603340e6401b841a09dc04c83610daa004c0dd910501c21a3c13540158006005c91e801515d62b8c00a8447023900560018017247a000c00b8027002a2acc00d8a83068a09dc39d8ab500562a5426c90d5110500ae13b8e550085005600180170036009c541801507120132013c003002e48f4013801b0006005c13b80d3068a00ac000c345041a09dc02180010ace0112013c003002e48f419a801b0006005c00380990e4e018405a800d1f420234068802680c32a4c0308a80805700ac0f68aa507422a8a015c7db0fba426c86a80f109b22a8a00dc01b00560a54031801b000e12bc0768aaa8057000c00b923d003600ac026c4b5155100ae001801700362ad4960820d04ee0d24003809909d61cfc55790f10bc6178412f8d511046426c26c8a9506c21b540dd8a4304d645340c2401b802e000c91e801b096a000c00b820d04ee001c04c802b009a0d84012844b00b7033407c82690372) (ReplayFast.packedGroup 6 0x426c3718083253e33042fb8be8801b09ec006401b89e6140c411909f0dc64dfc00d8013996e129c660400f8002002c003800909e6000c22f80ed001e004c00c8025003a140c05e8343006613cc2858014803b208c412909f10ea50949a78015823e385c63940138256004a007c00b000e0004001871b0026003c05e800906be1c6c00084f301ba19f48cf871f0246220c1f882fa801f002c004845f000e13cc281800f1046020c08f4013889602d404c8349225e1784009811b022e051c01083af08724bfc200400b803a002c0038009002a10bc013ccbb096632ba00ec01d0016001c00080030256517200ec00b000e0024013801d0906037c015844108860282015c4f30a0620943c2803f03ae3dda00ec00b000e00742218ca7094e3292013c00906be002c00384f30002000c1a4801f0a06012c3d1843d003a208c05d867d0be213ec2d18d55213e366c03e83b708b2481c07b8192803f111c2218caa803b002c003800909e6140c411909f26fe006c00ac0071eed002e003800909e6000400a800b088e140c4128875001e00742f2934f19b631dc125846e803b00240038001001600542178007198a12b4657400f89e6140c411909f0052006c9bf400b80020024003801509e600745f68cab19aa0d6c005909f02be048c237800e803b00040048007002a13cc1af8bed19a6266c655800b0886427c014850303061e8c21e815f1982209405f856901ad002e4118503001603d200ac42509e6000c1a4812b225e197c31e810f008e005422385030306208c41280bb213e1e14028815f0246006c61d929b020e11f496f814c803713cc281882321364a8c798848917d10056655800f895a3302003c0090036001c0018277019a0d4419a8015000609dc91e820d048613cc00f801d0056009c3708503001e28dc0bf402789e6009a015c33509e600ac2858d1480570cd4279806d088e3544186859d06c2323200ec01f000648f400e802b0a62000c13b800102e213cc03b91030016318a015c4f30006344c3968d10804f1bcc0138d50803f000c393821b003b000c91e8243066a13cc00e801f0dc2289c0bf8502803f000c0668243016a13cc3798077003e009c281844108460edc01584b3188500ae027845b0045009e1a883350155007e25384b319cd00762798c8b19be074c6894007803600240018277019a0d4419a8007002b0264225806f01f1001e001800104ee033491e820d016a13cc00b8425000e005400788830f221f742819093288e1104370812300da11b438f929f00f2314c33e82bb0be200f464890cf033d001e10d8007088633ca00dc009042e006c1a88335003e0072012c4ff00a500761a884f3088e110c080401b86a20cd400080030256085c00d801d003f51841b78107036e1f6a00ec447003a037c25384ad19bd00762218cdf00ee032200dc0010006085c220812b06920d4419a84f3225e197c275946106de041c3ed847b213e1fac028400f904a1e1484a8823213e424c43a8351066a13cc0328f9f08ce03f2006c0a3020a43940c38da8800f000c106827700020d44279942b0a0602ec4118825213e1e148499287212a048c0548107029a0bec04b808b011e109400a800d014e008c012800718c5003626f84d108f251a2004c001001e006c0048aa9001a0c042598aa6801b003c0048aa9094e2aaa004c00f0006000400d812b15660d0c006827b14862abc0048595154e03b4063850a8037003c00d8aa92582000c0068aaf04ee29bc55a8da3110e1d6c2fb84470966187455384a70b16026422593cf1555006e00792c100060034557827714de2ad400d8ab30686382200dc00f2582000c0068aaf04ee29bc55a8da3110e1d6c2fb8001069244bc2e784470c35003e001800d04ee09ec0008335001e04ac00e8027069e0dbc3ee87e10f5e006c24183012736037c024807f096621d43c28a871592291454c801f0b0a16542d34027805e29f200ec003000204ac013801b8036044c00e86212219009e0018001025604cc9cd846f0246013405983710fba21d4013802b1c822a8c0978a4e8057292c0978a9e804f29e47208a7c80370cd400d834f0dae0e9c0fd8a7c80370cd41b794650fba13bc43a8ad71c822b4a007c003001a09dc0078075008600c2007c00d000609dc007801b008203b4006800304ee003c00d801d28f6015200dc3350db20dbc3ee887528b2032c573400f801a000c13b86d928c2041c000800f0882044c020804500270d24897865f09d611f423d839108ae0084028400f801a000c13b86d928c2041c19a800128ca5164277947b01be11cc02c800e801b000c009923d001a4b0455a8aaf019a006c04c844b01f202a46a88823104a426c3c28d7d0922056c5598a8305fa1c9c01b928080370034553801b09662aa200dc00d000600040098aaf247a4b0406680b5084a2a0c00b833d1565005e1068349002e197c03984eb225e1a640a3810f0aee0ee4304941e801b006c00980cd000648f405a802b0132112c07c80b7001a0204a3d400d8132033422580f901524a1c3c6887d0f0a20943ee83350a06003400e86f11f3e4fc40138461081a132a006c5030132000c91e8727001a00e424382e900be00dc6a88a4a8073111c54f402b8036000c009923d005613c4074839e8057000c00080130082006c066923d041a)) (q (ReplayFast.packedGroup 4 0x13cc281830d0e6e2092006c003001609dc003800909e6117c91e80cd001a026422580f90152003c38083431afa00643c1879f213e440c00a400f8006002c006809904ee112c0768001247a001c00484f3001e1cf400c8cd302da0d7c01d8c38801f000c00580cd001a026413b844b01f2000491e800700120d24393912f046a499c0078cd5187631e41ab803a801f000c0058727001a117c003800909e6003c6a88c732616047a007c009000e003422f800300161c9c066809904ee112c07c8001069244bc2e7865f015208342798823104a427c84d934b0f0a139400a815704ca03140838385022900360018001001609dc066923d016a0834003800909e6007c00b85030032208c412830d2206427c014830f21aa5092005c007001213cc000800b001e008400d8025060200346a88012801b000c000800b001e002400380210036009400683011046209400e909f01c65092006c4ff089602d404c86a302620514016800d0bfe1814008813b210a008c7ce81d90ad60e4a008c2dd05f600440e04025997a18cc25380de8043003c005844b000602d40008007001213cc095801b19aa111c6a8804b104a02ec3c283df0c7201ac33081d5050e43f404e91d91b5202e200dc00f0016001c004801b00421e0c2238cb7094e4e4c06f8c348043) (q (ReplayFast.packedGroup 3 0x13cc00c800f0132033422580f901520ef4106830d06c20042007c003003e003c01340018006002c13b80cd247a02d4006800700121c9c00083bd0132112c07c80a9016e00540358013002300241af800b000648f4006820d04ee001c2798503087a208c00885f1006e067a00ac13926e1004e2238012802313cc41188250f0a1244610806700690006001800b247a0034003801f0022517400086610006002c00484f30a06208c84d909f04ee08341af87a3061a139433e805c8023002427980070006002c00f8503104a1e1491e800d048618dc31c84b3104a1e14411909f130e30bc248929b021202c40df400f841a) (ReplayFast.packedGroup 1 0x14001800b04ee033491e800d000e002427980010032003c22583bb00260024003800b000609dc0068001247a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36052 : (runProg 6 (evenMask 217) (s36052,get4 s36052 0) p36052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7611 u64 64),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z4688,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1869 u108 108),Z5569,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2828,Z6386,Z2828,Z2828⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3881,(R Z7811 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R Z5235 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),(R Z5668 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3005,Z6554,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z420 1),Z4302,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1470 29),(R Z5341 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2440 44),Z5840,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3158,Z6808,Z3158,Z3158⟩⟩,⟨⟨Z907,Z4512,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6058 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3430,(R (R Z7247 u64 64) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7651 u24 24) u64 64),(R u65 Z31 65)⟩,⟨(R Z1118 u24 24),(R Z4711 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5587 u96 96),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u49 Z2895 49),Z6440,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4206 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1329,(R Z5255 u79 79),Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R Z5703 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3031,(R Z6599 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z510 u78 78),Z4366,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5369 u96 96) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z5858 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z6831 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z941,(R Z4542 u96 96),Z941,Z941⟩,⟨(R Z1786 u39 39),Z5471,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2653,Z6148,Z2653,Z2653⟩,⟨Z3495,Z7495,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R (R Z7704 u64 64) u92 92),(R u65 Z65 65)⟩,⟨Z1147,(R Z5196 u79 79),Z1147,Z1147⟩,⟨Z2030,(R Z5612 u112 112),Z2030,Z2030⟩,⟨Z2962,(R Z6478 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4239 u79 79) u120 120),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1380,(R Z5275 u79 79),Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5739 u96 96) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3050,Z6674,Z3050,Z3050⟩⟩,⟨⟨Z554,Z4423,Z554,Z554⟩,⟨(R u29 Z1509 29),(R Z5403 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),Z5964,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6855 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z985,Z4579,Z985,Z985⟩,⟨(R u44 Z1820 44),(R Z5502 u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2705,Z6212,Z2705,Z2705⟩,⟨Z3566,(R Z7519 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,Z7739,(R u1 Z102 1)⟩,⟨Z1184,(R (R Z5217 u79 79) u112 112),Z1184,Z1184⟩,⟨(R u44 Z2139 44),(R Z5647 u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2985,(R Z6512 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4263,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1412,(R (R Z5306 u79 79) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3083,Z6722,Z3083,Z3083⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4476,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5421,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,(R Z6989 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u24 24),Z4665,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z1836 44),Z5529,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2769,Z6276,Z2769,Z2769⟩,⟨Z3617,(R Z7565 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R (R Z7633 u24 24) u92 92),(R u1 Z9 1)⟩,⟨(R u29 Z1057 29),(R (R Z4694 u112 112) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5573 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z6402 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3885,Z7846,(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1286 93),(R Z5241 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2199 44),(R Z5688 u112 112),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3011,Z6564,Z3011,Z3011⟩⟩,⟨⟨(R u14 Z465 14),Z4314,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1477 29),(R Z5348 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2493 49),(R Z5844 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3196,Z6813,Z3196,Z3196⟩⟩,⟨⟨Z922,(R Z4527 u96 96),Z922,Z922⟩,⟨(R u38 Z1729 38),(R Z5454 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2626,Z6072,Z2626,Z2626⟩,⟨Z3455,Z7323,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R Z7659 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z1128,(R Z4719 u120 120),Z1128,Z1128⟩,⟨(R u103 Z2015 103),Z5596,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2928 113),(R (R Z6451 u24 24) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,(R (R Z4211 u79 79) u96 96),Z247,Z247⟩,⟨(R Z1355 u92 92),(R (R Z5261 u79 79) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2244 44),(R (R Z5712 u96 96) u112 112),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3035,Z6612,Z3035,Z3035⟩⟩,⟨⟨Z529,(R Z4378 u96 96),Z529,Z529⟩,⟨(R u93 Z1497 93),Z5375,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z5865 u112 112) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3247,(R (R Z6838 u64 64) u92 92),Z3247,Z3247⟩⟩,⟨⟨Z959,(R Z4548 u96 96),Z959,Z959⟩,⟨(R Z1791 u39 39),(R Z5490 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨Z3503,(R Z7502 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R (R Z7711 u64 64) u92 92),(R u65 Z69 65)⟩,⟨Z1164,(R (R Z5203 u79 79) u112 112),Z1164,Z1164⟩,⟨Z2047,Z5616,Z2047,Z2047⟩,⟨Z2968,(R Z6484 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z332 72),(R Z4244 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1384,(R (R Z5294 u79 79) u120 120),Z1384,Z1384⟩,⟨(R u45 Z2304 45),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3055 44),Z6682,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4448,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),Z5407,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),Z5978,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3320,Z6876,Z3320,Z3320⟩⟩,⟨⟨Z991,Z4587,Z991,Z991⟩,⟨Z1824,Z5506,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6220,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3581,Z7526,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R Z7758 u64 64),(R u65 Z116 65)⟩,⟨Z1195,(R Z5221 u79 79),Z1195,Z1195⟩,⟨Z2156,Z5651,Z2156,Z2156⟩,⟨Z2989,(R Z6520 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z392 72),(R Z4271 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1418,(R Z5310 u79 79),Z1418,Z1418⟩,⟨(R u109 Z2328 109),Z5776,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6778 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4493 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5427 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),Z6016,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3357,(R Z7015 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1021,Z4672,Z1021,Z1021⟩,⟨Z1847,(R Z5536 u96 96),Z1847,Z1847⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6292 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3632,(R Z7575 u24 24),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R (R Z7638 u24 24) u92 92),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4699 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1934 38),(R (R Z5577 u112 112) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2843,Z6412,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z179 72),(R Z4194 u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1299 93),(R Z5245 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R Z5694 u120 120),Z2230,Z2230⟩,⟨Z3020,Z6578,Z3020,Z3020⟩⟩,⟨⟨(R u14 Z478 14),(R Z4326 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),(R Z5358 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2498 49),(R Z5848 u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3205,(R Z6820 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z927,(R Z4532 u96 96),Z927,Z927⟩,⟨Z1753,(R (R Z5460 u96 96) u120 120),Z1753,Z1753⟩,⟨Z2645,Z6084,Z2645,Z2645⟩,⟨Z3462,(R (R Z7352 u64 64) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7681 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1136,Z4724,Z1136,Z1136⟩,⟨(R u103 Z2022 103),(R Z5602 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,(R Z6458 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4227 u79 79),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1359 u92 92),(R (R Z5265 u79 79) u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2250 44),(R Z5716 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3042,Z6654,Z3042,Z3042⟩⟩,⟨⟨(R Z536 u12 12),(R Z4401 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5379,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R Z5869 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3261,Z6845,Z3261,Z3261⟩⟩,⟨⟨Z969,Z4563,Z969,Z969⟩,⟨Z1799,(R Z5494 u112 112),Z1799,Z1799⟩,⟨Z2674,Z6184,Z2674,Z2674⟩,⟨Z3525,(R Z7507 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7726 u64 64) u92 92),Z88⟩,⟨(R Z1170 u24 24),(R Z5207 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2095 45),(R Z5638 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2973,(R (R Z6490 u24 24) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z345 103),(R Z4250 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1403,(R (R Z5298 u79 79) u112 112),Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R (R Z5747 u96 96) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3062 44),Z6694,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4454 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5411 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z5986 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,(R Z6948 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z998,(R Z4653 u112 112),Z998,Z998⟩,⟨Z1828,(R Z5516 u112 112),Z1828,Z1828⟩,⟨(R u38 Z2737 38),(R Z6246 u24 24),(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3589,Z7540,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7767 u64 64),(R u65 Z126 65)⟩,⟨Z1199,(R Z5225 u79 79),Z1199,Z1199⟩,⟨Z2179,(R (R Z5658 u96 96) u112 112),Z2179,Z2179⟩,⟨Z2993,(R (R Z6531 u64 64) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4286,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1426,Z5320,Z1426,Z1426⟩,⟨(R u45 Z2385 45),(R Z5783 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6796,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4499 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5433,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6026 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3385,(R (R Z7127 u64 64) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z1028,(R Z4677 u120 120),Z1028,Z1028⟩,⟨Z1854,(R Z5540 u96 96),Z1854,Z1854⟩,⟨Z2787,(R Z6358 u92 92),Z2787,Z2787⟩,⟨Z3641,(R Z7580 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7643 u24 24),(R u65 Z26 65)⟩,⟨Z1095,(R Z4705 u112 112),Z1095,Z1095⟩,⟨(R u38 Z1943 38),(R Z5581 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6428,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z4199 u79 79),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1321,(R Z5251 u79 79),Z1321,Z1321⟩,⟨Z2235,(R Z5699 u112 112),Z2235,Z2235⟩,⟨Z3026,Z6586,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z499 76),(R Z4352 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),(R Z5363 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z5854 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z6826 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z932,(R (R Z4536 u96 96) u112 112),Z932,Z932⟩,⟨(R Z1761 u102 102),Z5466,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2649,(R Z6122 u24 24),Z2649,Z2649⟩,⟨Z3467,Z7390,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7692 u92 92),(R u1 Z45 1)⟩,⟨Z1143,Z4731,Z1143,Z1143⟩,⟨(R u103 Z2026 103),(R Z5606 u96 96),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2953,(R Z6470 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4233 u79 79) u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1369,(R Z5271 u79 79),Z1369,Z1369⟩,⟨(R u44 Z2259 44),(R Z5735 u96 96),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3046,Z6664,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z542 76),(R Z4406 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),(R Z5398 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z5956,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3312 u96 96) u120 120),Z6850,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z979,(R Z4572 u112 112),Z979,Z979⟩,⟨(R u103 Z1810 103),Z5498,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2678,(R Z6192 u92 92),Z2678,Z2678⟩,⟨Z3536,(R Z7513 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,Z7733,(R u1 Z92 1)⟩,⟨Z1177,(R (R Z5211 u79 79) u96 96),Z1177,Z1177⟩,⟨(R u109 Z2121 109),(R (R Z5643 u112 112) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z6496 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4257,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1408 u92 92),(R Z5302 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5751 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3072 44),(R Z6707 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4466,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1566 29),Z5416,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),Z5994,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,Z6963,Z3333,Z3333⟩⟩,⟨⟨Z1005,(R Z4658 u120 120),Z1005,Z1005⟩,⟨(R u44 Z1832 44),Z5525,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2749,Z6260,Z2749,Z2749⟩,⟨Z3613,Z7544,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R Z7790 u64 64),(R u65 Z130 65)⟩,⟨(R u72 Z1233 72),(R (R Z5231 u79 79) u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2184 u108 108),(R Z5662 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,Z6546,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z402 72),(R Z4295 u112 112),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1438 u12 12),Z5333,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2398 45),Z5787,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6801,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z895,Z4504,Z895,Z895⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6046,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3420,Z7207,Z3420,Z3420⟩⟩,⟨⟨(R Z1037 u92 92),Z4681,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,Z5549,Z1863,Z1863⟩,⟨Z2802,Z6371,Z2802,Z2802⟩,⟨Z3647,Z7588,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R Z7622 u64 64),(R u1 Z4 1)⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨(R Z1870 u108 108),Z5570,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2829 103),Z6391,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z164 u8 8),Z3882,(R Z7816 u64 64),(R Z164 u8 8)⟩,⟨(R u29 Z1261 29),(R (R Z5236 u79 79) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,Z5669,Z2189,Z2189⟩,⟨Z3006,Z6556,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5342,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5841,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6809,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z908,(R Z4515 u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5450 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6060 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3451,Z7285,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7652 u24 24),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R Z4715 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2009 103),Z5588,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2908 49),Z6444,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4207 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R Z5256 u79 79),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R Z5704 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3032,(R Z6600 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z512,Z4367,Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z5370 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z5859 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,(R Z6833 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z953,(R Z4543 u96 96),Z953,Z953⟩,⟨(R Z1787 u39 39),Z5472,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2654,Z6150,Z2654,Z2654⟩,⟨Z3496,Z7496,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7706 u92 92),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z5197 u79 79) u96 96),Z1148,Z1148⟩,⟨(R u38 Z2041 38),(R Z5613 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2964,(R Z6480 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4240 u79 79) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1381,(R Z5276 u79 79),Z1381,Z1381⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5740 u96 96),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3051,Z6676,Z3051,Z3051⟩⟩,⟨⟨(R Z564 u79 79),(R Z4426 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5404 u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2529 49),Z5966,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩,⟨⟨Z986,Z4580,Z986,Z986⟩,⟨Z1821,(R Z5503 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6214,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3570,(R (R Z7521 u64 64) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7740 u64 64),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z5218 u79 79) u120 120),Z1191,Z1191⟩,⟨(R u44 Z2150 44),(R Z5648 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,(R Z6514 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z389 72),Z4266,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1414,(R (R Z5307 u79 79) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z5772,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3089,Z6723,Z3089,Z3089⟩⟩,⟨⟨(R Z750 u13 13),Z4488,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1592 93),Z5424,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6010,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,(R (R Z6991 u64 64) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z1016,Z4667,Z1016,Z1016⟩,⟨Z1837,Z5531,Z1837,Z1837⟩,⟨Z2778,Z6280,Z2778,Z2778⟩,⟨Z3618,(R (R Z7567 u24 24) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R (R Z7634 u24 24) u92 92),(R u1 Z11 1)⟩,⟨Z1065,(R (R Z4695 u112 112) u120 120),Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5574,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R Z6404 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3886,(R Z7847 u64 64),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u93 Z1287 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R Z5689 u120 120),Z2209,Z2209⟩,⟨Z3012,(R Z6567 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u14 Z466 14),Z4318,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1479 29),Z5350,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u49 Z2494 49),(R Z5845 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3198,(R Z6817 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z923,(R Z4528 u96 96),Z923,Z923⟩,⟨(R u38 Z1730 38),(R Z5457 u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2628,Z6078,Z2628,Z2628⟩,⟨Z3456,(R (R Z7332 u24 24) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7666 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z1131,(R Z4720 u120 120),Z1131,Z1131⟩,⟨(R u103 Z2016 103),Z5597,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4212 u79 79) u96 96),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1356 u92 92),(R (R Z5262 u79 79) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2245 44),(R (R Z5713 u96 96) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3037,Z6616,Z3037,Z3037⟩⟩,⟨⟨Z530,Z4381,Z530,Z530⟩,⟨(R u93 Z1498 93),Z5376,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R Z5866 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3258,Z6839,Z3258,Z3258⟩⟩,⟨⟨Z960,(R Z4550 u96 96),Z960,Z960⟩,⟨(R u103 Z1796 103),Z5491,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2668,Z6160,Z2668,Z2668⟩,⟨Z3505,(R Z7503 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7722 u64 64) u92 92),(R u65 Z70 65)⟩,⟨Z1165,(R (R Z5204 u79 79) u120 120),Z1165,Z1165⟩,⟨(R u103 (R u72 Z2063 72) 103),(R Z5633 u112 112),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2969,(R Z6486 u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4245 u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1385,(R Z5295 u79 79),Z1385,Z1385⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z5744 u96 96) u112 112),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3056,Z6683,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4449 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,(R (R Z5408 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z5980,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3321,(R Z6877 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z992,Z4588,Z992,Z992⟩,⟨Z1825,Z5507,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z6224,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3582,(R Z7530 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7760,(R u65 Z117 65)⟩,⟨Z1196,(R Z5222 u79 79),Z1196,Z1196⟩,⟨(R Z2161 u46 46),(R Z5653 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2990,(R Z6522 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4274,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1420,(R Z5311 u79 79),Z1420,Z1420⟩,⟨(R u109 Z2361 109),Z5777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6793,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4495 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5429,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z6020,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩,⟨⟨Z1022,(R Z4673 u112 112),Z1022,Z1022⟩,⟨Z1848,(R (R Z5537 u96 96) u112 112),Z1848,Z1848⟩,⟨(R (R Z2784 u102 102) u120 120),Z6350,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3633,(R Z7576 u24 24),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7639 u24 24) u92 92),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z4701 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1936 38),(R Z5578 u112 112),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2846,Z6416,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z181 76),(R Z4195 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1304,(R Z5246 u79 79),Z1304,Z1304⟩,⟨Z2232,Z5695,Z2232,Z2232⟩,⟨Z3021,Z6580,Z3021,Z3021⟩⟩,⟨⟨(R Z483 u12 12),(R Z4349 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5359 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2502 49),(R Z5849 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3206,(R Z6821 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z928,(R (R Z4533 u96 96) u112 112),Z928,Z928⟩,⟨Z1754,(R Z5461 u96 96),Z1754,Z1754⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3463,Z7354,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z7686 u24 24) u64 64),(R u1 Z42 1)⟩,⟨Z1137,Z4727,Z1137,Z1137⟩,⟨(R u103 Z2023 103),(R (R Z5603 u96 96) u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2949,(R Z6460 u24 24),Z2949,Z2949⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4228 u79 79),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1360,(R (R Z5266 u79 79) u96 96),Z1360,Z1360⟩,⟨(R u44 Z2253 44),(R Z5732 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3043,Z6656,Z3043,Z3043⟩⟩,⟨⟨(R Z537 u12 12),(R Z4402 u112 112),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),Z5380,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),(R Z5870 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,Z6846,Z3263,Z3263⟩⟩,⟨⟨Z970,Z4564,Z970,Z970⟩,⟨Z1800,(R Z5495 u120 120),Z1800,Z1800⟩,⟨(R Z2675 u120 120),(R Z6186 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3527,(R Z7509 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7729 u64 64) u92 92),(R u1 Z89 1)⟩,⟨(R Z1171 u24 24),(R Z5208 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),(R Z5639 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,(R (R Z6491 u24 24) u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u72 Z380 72),(R Z4251 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1404,(R (R Z5299 u79 79) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R (R Z5748 u96 96) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3066 44),Z6696,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4456 u120 120),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1557 29),(R Z5413 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),(R Z5988 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z6951,Z3326,Z3326⟩⟩,⟨⟨Z999,(R Z4655 u112 112),Z999,Z999⟩,⟨(R u44 Z1829 44),(R Z5517 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u38 Z2742 38),(R Z6248 u24 24),(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3591,Z7541,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7770,(R u65 Z127 65)⟩,⟨Z1200,(R Z5228 u79 79),Z1200,Z1200⟩,⟨Z2180,(R (R Z5659 u96 96) u120 120),Z2180,Z2180⟩,⟨Z2994,Z6535,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4288,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1428,(R Z5322 u112 112),Z1428,Z1428⟩,⟨(R u45 Z2386 45),(R Z5784 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6797,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4500 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5436,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6027 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3412,(R Z7151 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1031,(R Z4678 u120 120),Z1031,Z1031⟩,⟨Z1856,(R Z5541 u96 96),Z1856,Z1856⟩,⟨Z2791,(R Z6360 u92 92),Z2791,Z2791⟩,⟨Z3642,(R Z7582 u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7644 u24 24),(R u65 Z27 65)⟩,⟨Z1114,(R Z4706 u112 112),Z1114,Z1114⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5582 u120 120),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6430,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4202 u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1322,(R Z5252 u79 79),Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z5700 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3028,Z6588,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z500 76),(R Z4354 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),(R Z5366 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z5855 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R Z6828 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z933,(R (R Z4537 u96 96) u120 120),Z933,Z933⟩,⟨Z1762,(R Z5468 u112 112),Z1762,Z1762⟩,⟨Z2650,(R Z6126 u92 92),Z2650,Z2650⟩,⟨Z3488,(R Z7489 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7693 u92 92),(R u65 Z62 65)⟩,⟨Z1144,Z4732,Z1144,Z1144⟩,⟨(R u103 Z2027 103),(R Z5607 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2958,(R Z6472 u24 24),Z2958,Z2958⟩⟩,⟨⟨Z300,(R (R Z4234 u79 79) u112 112),Z300,Z300⟩,⟨Z1370,(R (R Z5272 u79 79) u112 112),Z1370,Z1370⟩,⟨(R u44 Z2263 44),(R Z5736 u96 96),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3047,Z6668,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z546 76),Z4409,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5399 u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2525 49),Z5958,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6851,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z980,(R Z4574 u120 120),Z980,Z980⟩,⟨Z1815,(R (R Z5499 u112 112) u120 120),Z1815,Z1815⟩,⟨(R Z2679 u120 120),Z6196,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3540,(R Z7514 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,Z7735,(R u1 Z99 1)⟩,⟨Z1180,(R Z5212 u79 79),Z1180,Z1180⟩,⟨(R u109 Z2122 109),(R Z5644 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z6500 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u72 Z385 72),Z4258,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1409 u92 92),(R (R (R Z5303 u79 79) u112 112) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5752 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),(R Z6708 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4467,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5417,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩,⟨⟨Z1009,(R Z4660 u120 120),Z1009,Z1009⟩,⟨(R u44 Z1833 44),Z5526,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u38 Z2750 38),Z6264,(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3614,(R Z7545 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7795 u64 64),Z139⟩,⟨(R u72 Z1239 72),(R Z5232 u79 79),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2185 u108 108),Z5665,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,Z6548,Z2998,Z2998⟩⟩,⟨⟨Z406,(R Z4297 u120 120),Z406,Z406⟩,⟨(R Z1439 u12 12),(R Z5335 u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5788,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z897,Z4506,Z897,Z897⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5443 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6052,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3422,Z7210,Z3422,Z3422⟩⟩,⟨⟨Z1038,Z4683,Z1038,Z1038⟩,⟨(R Z1865 u108 108),Z5566,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2805,Z6372,Z2805,Z2805⟩,⟨Z3649,(R Z7596 u64 64),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,Z7625,(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R u103 Z2830 103),Z6392,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z165 u12 12),Z3883,Z7835,(R Z165 u12 12)⟩,⟨Z1278,(R Z5237 u79 79),Z1278,Z1278⟩,⟨(R u44 Z2197 44),Z5670,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3008,Z6560,Z3008,Z3008⟩⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨(R u29 Z1474 29),Z5345,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z5842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6810,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z920,(R Z4516 u96 96),Z920,Z920⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z6064,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,Z7312,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7654 u24 24),Z35⟩,⟨(R Z1121 u24 24),(R Z4716 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2010 103),(R Z5593 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2916,(R Z6447 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z232 65),(R Z4208 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R Z5257 u79 79),Z1353,Z1353⟩,⟨Z2241,(R Z5710 u96 96),Z2241,Z2241⟩,⟨Z3033,Z6608,Z3033,Z3033⟩⟩,⟨⟨Z524,Z4370,Z524,Z524⟩,⟨(R u93 Z1495 93),(R Z5371 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3242,(R Z6834 u92 92),Z3242,Z3242⟩⟩,⟨⟨Z954,(R Z4546 u96 96),Z954,Z954⟩,⟨(R Z1788 u39 39),Z5488,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2662,Z6152,Z2662,Z2662⟩,⟨Z3498,(R Z7500 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R Z7707 u92 92),(R u65 Z67 65)⟩,⟨Z1160,(R Z5201 u79 79),Z1160,Z1160⟩,⟨(R u38 Z2042 38),Z5614,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2965,(R Z6482 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z329 72),(R Z4242 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1382,(R Z5292 u79 79),Z1382,Z1382⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5741 u96 96),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3052,Z6678,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4427 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z5405,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z5968,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,(R Z6862 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z988,Z4583,Z988,Z988⟩,⟨Z1822,(R Z5504 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6216,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,Z7742,(R u1 Z104 1)⟩,⟨Z1192,(R Z5219 u79 79),Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R Z5649 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,(R Z6516 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4269 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1415,(R (R Z5308 u79 79) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R Z5774 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u108 108),Z6766,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4491,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5425,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,Z6996,Z3352,Z3352⟩⟩,⟨⟨Z1018,Z4668,Z1018,Z1018⟩,⟨(R u44 Z1838 44),(R Z5532 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6284,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3619,(R Z7572 u24 24),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R (R Z7635 u24 24) u92 92),(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),(R (R Z4696 u112 112) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1927 38),Z5575,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2835 u120 120),(R Z6406 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4190 u79 79),(R Z7848 u64 64),(R u76 Z175 76)⟩,⟨(R u93 Z1292 93),(R (R Z5243 u79 79) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,Z5691,Z2215,Z2215⟩,⟨Z3017,(R Z6568 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u14 Z476 14),Z4322,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5351,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2496 49),(R Z5846 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3200,(R (R Z6818 u24 24) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z924,(R Z4529 u96 96),Z924,Z924⟩,⟨Z1736,(R Z5458 u96 96),Z1736,Z1736⟩,⟨Z2633,Z6080,Z2633,Z2633⟩,⟨Z3458,(R Z7341 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7677 u24 24) u64 64),(R u1 Z39 1)⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨(R u103 Z2019 103),(R Z5598 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2939 113),(R Z6454 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z4215 u79 79),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R Z1357 u92 92),(R (R (R Z5263 u79 79) u96 96) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2247 44),(R Z5714 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3038,Z6620,Z3038,Z3038⟩⟩,⟨⟨Z531,Z4393,Z531,Z531⟩,⟨(R u93 Z1499 93),(R Z5377 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R Z5867 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3259,Z6840,Z3259,Z3259⟩⟩,⟨⟨Z967,(R Z4551 u96 96),Z967,Z967⟩,⟨(R u103 Z1797 103),Z5492,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2669,Z6172,Z2669,Z2669⟩,⟨Z3506,(R Z7504 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R Z7724 u92 92),(R u65 Z71 65)⟩,⟨Z1167,(R Z5205 u79 79),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z5634 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2970,(R Z6487 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4247 u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1400,(R Z5296 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3060 44),Z6684,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4451 u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R Z5409 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z5982 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3323,(R Z6882 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z993,Z4651,Z993,Z993⟩,⟨(R u44 Z1826 44),Z5508,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,Z6228,Z2731,Z2731⟩,⟨Z3585,Z7531,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,Z7761,(R u65 Z118 65)⟩,⟨Z1197,(R Z5223 u79 79),Z1197,Z1197⟩,⟨Z2170,(R Z5656 u96 96),Z2170,Z2170⟩,⟨Z2991,(R Z6524 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4276,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1422,(R Z5312 u79 79),Z1422,Z1422⟩,⟨Z2382,(R (R Z5779 u112 112) u120 120),Z2382,Z2382⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6794 u24 24),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4496 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5430,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6022,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3382,(R Z7030 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1025,(R Z4675 u112 112),Z1025,Z1025⟩,⟨Z1850,(R (R Z5538 u96 96) u120 120),Z1850,Z1850⟩,⟨(R Z2785 u102 102),(R Z6354 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3637,(R (R Z7577 u24 24) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R (R Z7641 u24 24) u92 92),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4703 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1937 38),(R Z5579 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2852,Z6420,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z182 76),(R Z4197 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1307,(R (R Z5247 u79 79) u96 96),Z1307,Z1307⟩,⟨Z2233,Z5697,Z2233,Z2233⟩,⟨Z3022,Z6582,Z3022,Z3022⟩⟩,⟨⟨(R u76 Z488 76),(R Z4350 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z5361,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z5852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3207,(R Z6823 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z930,(R (R Z4534 u96 96) u112 112),Z930,Z930⟩,⟨(R Z1759 u102 102),(R Z5462 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2647,Z6108,Z2647,Z2647⟩,⟨Z3464,(R Z7361 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R Z7688 u92 92),(R u1 Z43 1)⟩,⟨Z1140,Z4728,Z1140,Z1140⟩,⟨(R u103 Z2024 103),(R (R Z5604 u96 96) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2950,(R Z6462 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u72 Z276 72),(R Z4231 u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1362,(R (R Z5267 u79 79) u96 96),Z1362,Z1362⟩,⟨(R u44 Z2254 44),(R (R Z5733 u96 96) u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3044,Z6658,Z3044,Z3044⟩⟩,⟨⟨Z538,(R Z4403 u112 112),Z538,Z538⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5381,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2522,(R Z5871 u120 120),Z2522,Z2522⟩,⟨Z3291,(R Z6847 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z971,Z4568,Z971,Z971⟩,⟨(R u103 Z1808 103),Z5496,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2676 u120 120),(R Z6188 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3528,(R (R Z7511 u24 24) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R Z7730 u92 92),(R u1 Z90 1)⟩,⟨(R Z1172 u24 24),(R Z5209 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z5640,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,(R (R Z6492 u24 24) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4252 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1406,(R Z5300 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z5749 u96 96) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R Z6700 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4458,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5414 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z5990,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,Z6954,Z3327,Z3327⟩⟩,⟨⟨Z1003,(R Z4656 u112 112),Z1003,Z1003⟩,⟨Z1830,(R Z5521 u96 96),Z1830,Z1830⟩,⟨(R u38 Z2746 38),(R Z6252 u92 92),(R u38 Z2746 38),(R u38 Z2746 38)⟩,⟨Z3594,Z7542,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R Z7775 u64 64),(R u65 Z128 65)⟩,⟨Z1228,(R Z5229 u79 79),Z1228,Z1228⟩,⟨Z2182,(R Z5660 u96 96),Z2182,Z2182⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨(R u72 Z398 72),Z4292,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1431,(R Z5323 u120 120),Z1431,Z1431⟩,⟨(R u45 Z2394 45),(R Z5785 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6798,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z883,Z4501,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6032,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨Z1034,(R Z4679 u120 120),Z1034,Z1034⟩,⟨Z1857,(R Z5547 u120 120),Z1857,Z1857⟩,⟨Z2794,Z6362,Z2794,Z2794⟩,⟨Z3644,(R Z7583 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7646 u24 24),(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),(R Z4707 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5583 u120 120),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6432,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4203 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1323,(R (R Z5253 u79 79) u112 112),Z1323,Z1323⟩,⟨(R Z2237 u108 108),(R Z5701 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3029,Z6592,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z501 76),Z4357,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),(R Z5367 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R Z5856 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3233 u64 64),(R Z6829 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4538 u96 96) u120 120),Z934,Z934⟩,⟨(R Z1763 u102 102),(R Z5469 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z6132,Z2651,Z2651⟩,⟨Z3489,(R Z7490 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7694 u92 92),(R u65 Z63 65)⟩,⟨Z1145,(R Z5194 u79 79),Z1145,Z1145⟩,⟨(R u103 Z2028 103),Z5610,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2959,(R Z6474 u24 24),Z2959,Z2959⟩⟩,⟨⟨Z314,(R (R Z4235 u79 79) u112 112),Z314,Z314⟩,⟨Z1375,(R (R Z5273 u79 79) u120 120),Z1375,Z1375⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5737 u96 96),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3048,(R Z6671 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z547 76),Z4413,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),Z5401,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z5960,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6853,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z983,(R Z4576 u120 120),Z983,Z983⟩,⟨Z1818,(R Z5500 u112 112),Z1818,Z1818⟩,⟨(R Z2680 u120 120),Z6200,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3559,(R Z7516 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,Z7736,(R u1 Z100 1)⟩,⟨Z1181,(R Z5215 u79 79),Z1181,Z1181⟩,⟨(R u109 Z2128 109),(R Z5645 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2983,(R Z6504 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z386 72),Z4261,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1410 u92 92),(R (R Z5304 u79 79) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),Z5768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3079,(R Z6711 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4470 u96 96),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z5419,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z6000,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z6976 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R Z1010 u24 24),Z4663,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1834,(R Z5527 u112 112),Z1834,Z1834⟩,⟨(R u38 Z2751 38),Z6272,(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3615,Z7559,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7807 u64 64),Z141⟩,⟨(R (R Z1249 u96 96) u120 120),(R Z5233 u79 79),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R Z2186 u108 108),Z5666,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),(R Z4298 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5339,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z5838 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6806 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z898,Z4507,Z898,Z898⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6054 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3424,(R Z7216 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z1039 u92 92),Z4684,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1866 u108 108),(R Z5567 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2810 u39 39),Z6378,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3651,(R Z7604 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7626 u64 64),(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),(R (R Z4693 u112 112) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5572 u112 112),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2831,(R Z6399 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3884,Z7844,(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1281 93),(R Z5240 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2198 44),Z5671,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3009,Z6563,Z3009,Z3009⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R u29 Z1476 29),(R Z5347 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2492 49),(R (R Z5843 u112 112) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3195,Z6812,Z3195,Z3195⟩⟩,⟨⟨Z921,(R Z4525 u96 96),Z921,Z921⟩,⟨(R u38 Z1723 38),Z5452,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2617 113),Z6068,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,(R Z7320 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7655 u24 24),(R u1 Z36 1)⟩,⟨Z1125,(R Z4717 u120 120),Z1125,Z1125⟩,⟨(R u103 Z2013 103),(R Z5594 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,(R (R Z4210 u79 79) u96 96),Z244,Z244⟩,⟨(R Z1354 u92 92),(R (R Z5258 u79 79) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2243 44),(R Z5711 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,Z6610,Z3034,Z3034⟩⟩,⟨⟨Z525,Z4373,Z525,Z525⟩,⟨(R u93 Z1496 93),(R Z5372 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z5864 u112 112) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,(R Z6836 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z957,(R Z4547 u96 96),Z957,Z957⟩,⟨Z1789,(R Z5489 u112 112),Z1789,Z1789⟩,⟨Z2663,Z6154,Z2663,Z2663⟩,⟨Z3501,(R (R Z7501 u24 24) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7709 u92 92),(R u65 Z68 65)⟩,⟨Z1161,(R Z5202 u79 79),Z1161,Z1161⟩,⟨(R u38 Z2044 38),Z5615,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2967,(R Z6483 u24 24),Z2967,Z2967⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4243 u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1383,(R (R Z5293 u79 79) u112 112),Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z5742 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3054,Z6680,Z3054,Z3054⟩⟩,⟨⟨(R u76 Z593 76),Z4447,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),Z5406,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),Z5974,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3319,(R Z6873 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z989,Z4584,Z989,Z989⟩,⟨(R u44 Z1823 44),(R Z5505 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2714 113),Z6218,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,Z7523,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R Z7747 u64 64),(R u65 Z115 65)⟩,⟨Z1193,(R Z5220 u79 79),Z1193,Z1193⟩,⟨(R u44 Z2152 44),Z5650,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2988,(R Z6518 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u72 Z391 72),(R Z4270 u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1417,(R (R Z5309 u79 79) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2326 109),(R Z5775 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3100 u92 92),Z6770,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4492,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5426 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3355,Z7012,Z3355,Z3355⟩⟩,⟨⟨Z1019,Z4671,Z1019,Z1019⟩,⟨Z1845,(R Z5535 u96 96),Z1845,Z1845⟩,⟨(R Z2782 u120 120),Z6288,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3620,(R Z7573 u24 24),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7637 u24 24) u92 92),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4697 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1928 38),Z5576,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2841,(R Z6408 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4191 u79 79),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u93 Z1293 93),(R Z5244 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z5693 u112 112),Z2229,Z2229⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z477 14),(R Z4325 u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1484 93),Z5353,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2497 49),(R Z5847 u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3201,(R Z6819 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z926,(R Z4531 u96 96),Z926,Z926⟩,⟨Z1752,(R (R Z5459 u96 96) u112 112),Z1752,Z1752⟩,⟨Z2644,Z6082,Z2644,Z2644⟩,⟨Z3460,(R (R Z7342 u24 24) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7680 u24 24),(R u1 Z40 1)⟩,⟨Z1134,Z4723,Z1134,Z1134⟩,⟨(R u103 Z2020 103),(R Z5601 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2942,(R Z6456 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z264 14),(R Z4216 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1358,(R (R (R Z5264 u79 79) u96 96) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2248 44),(R Z5715 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3041,Z6624,Z3041,Z3041⟩⟩,⟨⟨Z532,Z4397,Z532,Z532⟩,⟨Z1500,(R Z5378 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R Z5868 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3260,Z6842,Z3260,Z3260⟩⟩,⟨⟨Z968,(R Z4552 u96 96),Z968,Z968⟩,⟨(R u103 Z1798 103),Z5493,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2670,Z6180,Z2670,Z2670⟩,⟨Z3512,(R Z7506 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z87,Z3827,(R Z7725 u92 92),Z87⟩,⟨(R Z1169 u24 24),(R Z5206 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2089 45),Z5635,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2972,(R Z6488 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u103 Z342 103),(R Z4248 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,(R Z5297 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3061,Z6692,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4452 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5410 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z5984 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3324,Z6911,Z3324,Z3324⟩⟩,⟨⟨Z997,Z4652,Z997,Z997⟩,⟨(R u44 Z1827 44),(R Z5510 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,Z6244,Z2734,Z2734⟩,⟨Z3586,(R Z7538 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7762 u64 64),(R u65 Z125 65)⟩,⟨Z1198,(R (R Z5224 u79 79) u96 96),Z1198,Z1198⟩,⟨Z2171,(R Z5657 u96 96),Z2171,Z2171⟩,⟨Z2992,(R Z6528 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z395 72),Z4285,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨(R u45 Z2383 45),(R Z5780 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6795 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4498 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5432 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z6024,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩,⟨⟨Z1027,(R Z4676 u112 112),Z1027,Z1027⟩,⟨Z1851,(R Z5539 u96 96),Z1851,Z1851⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6356 u24 24),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3639,(R Z7578 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z25 65)⟩,⟨Z1091,(R Z4704 u112 112),Z1091,Z1091⟩,⟨(R u38 Z1940 38),(R Z5580 u112 112),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2861 u64 64),Z6426,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4198 u79 79),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1310,(R Z5248 u79 79),Z1310,Z1310⟩,⟨Z2234,(R (R Z5698 u112 112) u120 120),Z2234,Z2234⟩,⟨Z3023,Z6584,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z489 76),(R Z4351 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),Z5362,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R (R Z5853 u112 112) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3208,(R Z6824 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z931,(R (R Z4535 u96 96) u112 112),Z931,Z931⟩,⟨(R Z1760 u102 102),(R Z5463 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2648,Z6118,Z2648,Z2648⟩,⟨Z3465,(R Z7376 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7689 u92 92),(R u1 Z44 1)⟩,⟨Z1142,Z4729,Z1142,Z1142⟩,⟨(R u103 Z2025 103),(R Z5605 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2952,(R Z6464 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z285 72),(R Z4232 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1368,(R Z5270 u79 79),Z1368,Z1368⟩,⟨(R u44 Z2256 44),(R (R Z5734 u96 96) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3045,Z6660,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z541 76),(R Z4405 u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5397,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z5935,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6848,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z972,(R Z4571 u112 112),Z972,Z972⟩,⟨(R u103 Z1809 103),Z5497,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u120 120),(R Z6190 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3531,(R Z7512 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R (R Z7731 u64 64) u92 92),(R u1 Z91 1)⟩,⟨(R Z1173 u24 24),(R Z5210 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z5641,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R Z6494 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z382 72),Z4254,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1407 u92 92),(R Z5301 u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5750 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3068 44),Z6704,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4464,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1565 29),Z5415,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z5992,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R Z6959 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z1004,(R Z4657 u120 120),Z1004,Z1004⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R u38 Z2748 38),Z6256,(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3596,Z7543,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7789,(R u65 Z129 65)⟩,⟨(R u72 Z1230 72),(R (R Z5230 u79 79) u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2183 u108 108),(R Z5661 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,Z6540,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4294 u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1437 u12 12),Z5325,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2395 45),Z5786,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6800,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z894,Z4503,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5439 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6036,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3417,(R Z7204 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4680 u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1860,Z5548,Z1860,Z1860⟩,⟨Z2796,Z6370,Z2796,Z2796⟩,⟨Z3645,(R (R Z7587 u64 64) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7647 u24 24),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),(R Z4709 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5584,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6436,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4204 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5254 u79 79) u120 120),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R Z5702 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3030,Z6596,Z3030,Z3030⟩⟩,⟨⟨Z505,Z4361,Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R Z5857 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z6830 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4539 u96 96) u120 120),Z936,Z936⟩,⟨Z1765,Z5470,Z1765,Z1765⟩,⟨Z2652,Z6146,Z2652,Z2652⟩,⟨Z3493,Z7493,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R (R Z7696 u64 64) u92 92),(R u65 Z64 65)⟩,⟨Z1146,(R Z5195 u79 79),Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z5611,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2961,(R Z6476 u24 24),Z2961,Z2961⟩⟩,⟨⟨Z317,(R (R Z4236 u79 79) u112 112),Z317,Z317⟩,⟨Z1376,(R Z5274 u79 79),Z1376,Z1376⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5738 u96 96) u112 112),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3049,(R Z6672 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z548 76),Z4422,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5402,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2527 49),Z5962,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z6854,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z984,Z4577,Z984,Z984⟩,⟨Z1819,(R Z5501 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6204,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,(R Z7517 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,Z7738,(R u1 Z101 1)⟩,⟨Z1183,(R Z5216 u79 79),Z1183,Z1183⟩,⟨Z2136,(R Z5646 u112 112),Z2136,Z2136⟩,⟨Z2984,(R Z6510 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4262,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1411 u92 92),(R (R Z5305 u79 79) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),(R Z5770 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R Z6712 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4471 u96 96),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5420 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,Z6006,Z2575,Z2575⟩,⟨Z3339,(R (R Z6981 u24 24) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z1011 u24 24),Z4664,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z1835 44),(R Z5528 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u38 Z2754 38),Z6274,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3616,(R Z7560 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3880,Z7810,(R (R Z162 u8 8) u12 12)⟩,⟨Z1254,(R Z5234 u79 79),Z1254,Z1254⟩,⟨Z2187,(R Z5667 u112 112),Z2187,Z2187⟩,⟨Z3003,Z6552,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R Z4299 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1469 29),Z5340,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5839 u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6807 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z906,Z4508,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6056 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3427,(R Z7238 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R Z1040 u92 92),Z4687,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1868 u108 108),(R Z5568 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2827 103),Z6382,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3672,Z7606,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36052 ok36052)
