import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s12719 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1564855) (lf 3424565) (lf 7822284278442500816950)) (node (lf 10134659219) (lf 103367511432038389123694614) (lf 6641539514444890226704) (lf 10134659219)) (node (lf 125356406513796) (lf 1827031) (lf 7084333434206809341976) (lf 125356406513796)) (node (lf 9002857885867424645268) (lf 68727329169461) (lf 1753174) (lf 9002857885867424645268))) (node (node (lf 11208417415) (lf 1026937276964839556) (lf 3490125) (lf 7822338327135587500096)) (node (lf 1237015) (lf 6510288921) (lf 9297933711458680799248) (lf 1237015)) (node (lf 90673421238057828838834188) (lf 1925351) (lf 9298023787849274884120) (lf 90673421238057828838834188)) (node (lf 106115288719541) (lf 729145) (lf 7896026213243641315372) (lf 106115288719541))) (node (node (lf 95117487743109) (lf 663629) (lf 3408225) (lf 8707529812508821061644)) (node (lf 101715094462601) (lf 12765696389844770111562) (lf 116557896908816) (lf 101715094462601)) (node (lf 1450033) (lf 16040943819) (lf 138549069316126) (lf 1450033)) (node (lf 1564827) (lf 140753462083774) (lf 100067235512366) (lf 1564827))) (node (node (lf 783705509597364358) (lf 64327135043605) (lf 3506557) (lf 1153055660864077932)) (node (lf 532511) (lf 8389369933) (lf 8264852997332330070040) (lf 532511)) (node (lf 12282405043) (lf 909359) (lf 123156845821996) (lf 12282405043)) (node (lf 16980123837) (lf 3391773) (lf 9298113871936450363438) (lf 16980123837)))) (node (node (node (lf 80273610948740) (lf 1581121) (lf 3424567) (lf 138550679928886)) (node (lf 3556974613) (lf 135804250415255) (lf 9297870661063897497616) (lf 3556974613)) (node (lf 1400875) (lf 12986944728738600517712) (lf 7895990173451506008088) (lf 1400875)) (node (lf 135802102669463) (lf 1135041812513980628) (lf 138553498501216) (lf 135802102669463))) (node (node (lf 84122371432581) (lf 128656552321162) (lf 3490127) (lf 9298167925027583557696)) (node (lf 118208171548823) (lf 123709622493337) (lf 98965710602256) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 16443613413) (lf 123155503644696) (lf 8707709976289488486564)) (node (lf 105565532897460) (lf 14020088513050675347548) (lf 7896071249239915102252) (lf 105565532897460))) (node (node (lf 918828891648401546) (lf 6510223437) (lf 3375473) (lf 9076770938758344933388)) (node (lf 1302683) (lf 1810587) (lf 7822338300747308433424) (lf 1302683)) (node (lf 35737416605713) (lf 8389500973) (lf 98966650126366) (lf 35737416605713)) (node (lf 4362575925) (lf 17248821441) (lf 105564793733166) (lf 4362575925))) (node (node (lf 1187857) (lf 134704738771155) (lf 83572547584016) (lf 1187857)) (node (lf 532505) (lf 15101305037) (lf 100065759117336) (lf 532505)) (node (lf 1482805) (lf 909361) (lf 100067638165556) (lf 1482805)) (node (lf 1135012671898681516) (lf 3522845) (lf 105565196386356) (lf 1135012671898681516)))) (node (node (node (lf 11074183301) (lf 141300197728433) (lf 3473723) (lf 7896161326730020814902)) (node (lf 99516071190675) (lf 1777753) (lf 100065222246416) (lf 99516071190675)) (node (lf 15772000427) (lf 1013431976714764496) (lf 7822230218754297856024) (lf 15772000427)) (node (lf 9076653869361651925142) (lf 1135041811574325428) (lf 7527055302971760164908) (lf 9076653869361651925142))) (node (node (lf 7453250302387237781643) (lf 8707800064226900869260) (lf 3539285) (lf 7896161338824648720460)) (node (lf 118208171532423) (lf 761939) (lf 100065222246416) (lf 118208171532423)) (node (lf 8707709976289488437388) (lf 15369543845) (lf 9298077831044803428376) (lf 8707709976289488437388)) (node (lf 499755) (lf 141304224653533) (lf 9298122878036193493036) (lf 499755))) (node (node (lf 2080514063) (lf 14027423888) (lf 3252619) (lf 9076770943156391444500)) (node (lf 1279072875734794252) (lf 999920077649821850) (lf 6346391613663047041048) (lf 1279072875734794252)) (node (lf 106114751783085) (lf 130307497500845) (lf 105563719991326) (lf 106114751783085)) (node (lf 4094074925) (lf 3449251) (lf 112161863598126) (lf 4094074925))) (node (node (lf 97316511015053) (lf 8117540287063797563540) (lf 6715299469142098378768) (lf 97316511015053)) (node (lf 794689) (lf 16980353229) (lf 138548666662936) (lf 794689)) (node (lf 93091568025198314593337380) (lf 16443662547) (lf 105565330604086) (lf 93091568025198314593337380)) (node (lf 4228309023) (lf 3457325) (lf 7896125296833490157620) (lf 4228309023)))) (node (node (node (lf 2617319431) (lf 1153027620231119024) (lf 3522881) (lf 116561118134336)) (node (lf 117108257235077) (lf 6510288983) (lf 138548129792016) (lf 117108257235077)) (node (lf 26941055131685) (lf 1153045214430691536) (lf 105563317338136) (lf 26941055131685)) (node (lf 4362543159) (lf 16577880247) (lf 7527082324569524437036) (lf 4362543159))) (node (node (lf 42334217707533) (lf 12322848423588385046542) (lf 3359067) (lf 9298167937122211463254)) (node (lf 1253401) (lf 778315) (lf 7527136352371890192400) (lf 1253401)) (node (lf 131403519221903) (lf 16577781927) (lf 105563719991326) (lf 131403519221903)) (node (lf 1564861) (lf 1153060608667254972) (lf 7822230230848925761582) (lf 1564861))) (node (node (lf 87420906365063) (lf 5839167571) (lf 3391869) (lf 9002983986652628320312)) (node (lf 999903581552459926) (lf 794717) (lf 86871619387416) (lf 999903581552459926)) (node (lf 97318457409680) (lf 1067481769849749676) (lf 9298122870339612098590) (lf 97318457409680)) (node (lf 8389107757) (lf 3383707) (lf 7822338317239982850094) (lf 8389107757))) (node (node (lf 114910844559503) (lf 9003002018649834291348) (lf 7822104113566684741648) (lf 114910844559503)) (node (lf 99517413499013) (lf 778327) (lf 7527046284777389129752) (lf 99517413499013)) (node (lf 134702322573477) (lf 2007157) (lf 117660629778496) (lf 134702322573477)) (node (lf 12953575583) (lf 3440943) (lf 9298122882434240004148) (lf 12953575583))))) (node (node (node (node (lf 1138821) (lf 12819226783) (lf 3522869) (lf 7896071254737473241142)) (node (lf 12013723795) (lf 135804250415315) (lf 7084261372214724771856) (lf 12013723795)) (node (lf 126455515504774) (lf 14967038111) (lf 95667712540696) (lf 126455515504774)) (node (lf 93694038668630720082395158) (lf 139104664461525) (lf 1835104) (lf 93694038668630720082395158))) (node (node (lf 1122313) (lf 15436669062) (lf 3359055) (lf 7896125303430559924288)) (node (lf 87421443301523) (lf 123709622509781) (lf 7084333429808762830864) (lf 87421443301523)) (node (lf 97318390292645) (lf 1990887) (lf 112160387203096) (lf 97318390292645)) (node (lf 101717107974297) (lf 1693418338862694456) (lf 9297978762848117375020) (lf 101717107974297))) (node (node (lf 112709673787525) (lf 5436448785) (lf 3440993) (lf 9002803818478277361676)) (node (lf 119309428007063) (lf 1827037) (lf 117657408552976) (lf 119309428007063)) (node (lf 3288719405) (lf 16040943787) (lf 94568603549726) (lf 3288719405)) (node (lf 1466539) (lf 135255903944894) (lf 7527091332868290822190) (lf 1466539))) (node (node (lf 783713206245908618) (lf 102762974726248130400632852) (lf 3539325) (lf 783713206245908618)) (node (lf 794655) (lf 761933) (lf 9297870665461944008728) (lf 794655)) (node (lf 12148170899) (lf 16040943791) (lf 1425454) (lf 12148170899)) (node (lf 12685058221) (lf 3440925) (lf 9298122879135705120814) (lf 12685058221)))) (node (node (node (lf 2483101701) (lf 11806208975238779568176) (lf 3506487) (lf 7822338321638029361206)) (node (lf 5704458261) (lf 135804116164759) (lf 94567664025616) (lf 5704458261)) (node (lf 3154485291) (lf 141302345490641) (lf 9297942723055982067736) (lf 3154485291)) (node (lf 135801968418967) (lf 1135041812513980596) (lf 6715398563727063498796) (lf 135801968418967))) (node (node (lf 9597722763) (lf 100344827939109294114947084) (lf 3539279) (lf 138552156323916)) (node (lf 100615985488019) (lf 123159866687700) (lf 7822230214356251344912) (lf 100615985488019)) (node (lf 8707655931444491223180) (lf 15906676933) (lf 138548666662936) (lf 8707655931444491223180)) (node (lf 101717040857240) (lf 14020088513050675216444) (lf 8265006130714777223212) (lf 101717040857240))) (node (node (lf 918828891648401540) (lf 5436448785) (lf 3408241) (lf 9003074034455920082956)) (node (lf 1269907) (lf 1827019) (lf 9298077826646756917264) (lf 1269907)) (node (lf 4362477613) (lf 7315497005) (lf 7896017198347805163550) (lf 4362477613)) (node (lf 4362575917) (lf 141304224555201) (lf 7527136368864564609070) (lf 4362575917))) (node (node (lf 1140957193) (lf 134705007239381) (lf 6346364587667236257808) (lf 1140957193)) (node (lf 794649) (lf 16980386013) (lf 105563317338136) (lf 794649)) (node (lf 31339638579237) (lf 893009) (lf 1474612) (lf 31339638579237)) (node (lf 4362592311) (lf 3244321) (lf 116560312827956) (lf 4362592311)))) (node (node (node (lf 13221666949) (lf 869299194305118384) (lf 3375425) (lf 9298113876334496874550)) (node (lf 117108257235091) (lf 53332287348821) (lf 105562780467216) (lf 117108257235091)) (node (lf 11745452171) (lf 1153045214564942040) (lf 100065759117336) (lf 11745452171)) (node (lf 1515577) (lf 2023543) (lf 7822203208151649861676) (lf 1515577))) (node (node (lf 1155085) (lf 8707854107422429315212) (lf 3359063) (lf 9298113888429124780108)) (node (lf 118209782210711) (lf 761931) (lf 7822239221555506102288) (lf 118209782210711)) (node (lf 61026049810471) (lf 16577847527) (lf 9298113859841822457880) (lf 61026049810471)) (node (lf 516139) (lf 1153060609204256988) (lf 7084360467899201519662) (lf 516139))) (node (node (lf 3154255887) (lf 123159329734800) (lf 3424633) (lf 1153051258119880742)) (node (lf 1302559) (lf 6510321749) (lf 6420178589958019465240) (lf 1302559)) (node (lf 97318524526737) (lf 139104127393965) (lf 8265006123018195828766) (lf 97318524526737)) (node (lf 499765) (lf 3482023) (lf 116559910174766) (lf 499765))) (node (node (lf 114908697059469) (lf 9003002018649834406036) (lf 7084234350616960499728) (lf 114908697059469)) (node (lf 6509764625) (lf 1135030266232471756) (lf 6420241640352802766872) (lf 6509764625)) (node (lf 93091568025198314593337364) (lf 16443662515) (lf 1490998) (lf 93091568025198314593337364)) (node (lf 4228243487) (lf 3506477) (lf 9298077846437966217268) (lf 4228243487)))) (node (node (node (lf 10134610055) (lf 1153027620096901296) (lf 3547567) (lf 117660629778496)) (node (lf 117110136316053) (lf 5973401625) (lf 6641602564839673528336) (lf 117110136316053)) (node (lf 90671650296583557193433100) (lf 1892581) (lf 7527136356769936703512) (lf 90671650296583557193433100)) (node (lf 3825655833) (lf 16577781975) (lf 8264952087519248678956) (lf 3825655833))) (node (node (lf 5167751181) (lf 12322920488879407054862) (lf 3473755) (lf 1153018270757289992)) (node (lf 84122774184073) (lf 680011) (lf 7822284257551779889168) (lf 84122774184073)) (node (lf 131403384971407) (lf 16040960235) (lf 1294366) (lf 131403384971407)) (node (lf 1548467) (lf 1139544861982818492) (lf 7896017207143898185774) (lf 1548467))) (node (node (lf 96217938927759) (lf 14430150867) (lf 3416479) (lf 1153055657374416952)) (node (lf 999903581552459918) (lf 6241820749) (lf 7526983234382605828120) (lf 999903581552459918)) (node (lf 105564995960976) (lf 1135037413930401964) (lf 9298167906335885885470) (lf 105564995960976)) (node (lf 1024061) (lf 3227913) (lf 7896125293534955274286) (lf 1024061))) (node (node (lf 97316510998665) (lf 1761367) (lf 8264825971336519286800) (lf 97316510998665)) (node (lf 98967590576260) (lf 15101321431) (lf 7822194189957278826520) (lf 98967590576260)) (node (lf 9002857885867424759956) (lf 8389566549) (lf 123158187999296) (lf 9002857885867424759956)) (node (lf 1581247) (lf 3457327) (lf 9298167918430513791028) (lf 1581247))))) (node (node (node (node (lf 1204357) (lf 1564847) (lf 3359031) (lf 116560447045686)) (node (lf 14161207443) (lf 119311441748119) (lf 86871082516496) (lf 14161207443)) (node (lf 126456052375686) (lf 1826975) (lf 7527055291976643887128) (lf 126456052375686)) (node (lf 93696104730989123407855638) (lf 139104664461493) (lf 2064508) (lf 93696104730989123407855638))) (node (node (lf 1188959098322862084) (lf 630859) (lf 3440975) (lf 7896161332227578953792)) (node (lf 87421443301511) (lf 119311441764505) (lf 95667175669776) (lf 87421443301511)) (node (lf 130304007577771) (lf 1990891) (lf 116558433779736) (lf 130304007577771)) (node (lf 106115288719513) (lf 1024123) (lf 105564659515436) (lf 106115288719513))) (node (node (lf 112711552835717) (lf 794705) (lf 3490145) (lf 8707745985290935238668)) (node (lf 828746454143238280) (lf 1810643) (lf 123154966773776) (lf 828746454143238280)) (node (lf 4362477615) (lf 1941613) (lf 8264916051025648255006) (lf 4362477615)) (node (lf 855787295240175770) (lf 17249050849) (lf 7896026214343152943150) (lf 855787295240175770))) (node (node (lf 783713206245908614) (lf 102762974708232082422267924) (lf 3383707) (lf 783713206245908614)) (node (lf 6509813777) (lf 1024093) (lf 94568200896536) (lf 6509813777)) (node (lf 16308936883) (lf 131407344877742) (lf 117659421818926) (lf 16308936883)) (node (lf 16980091061) (lf 3473693) (lf 7896026217641687826484) (lf 16980091061)))) (node (node (node (lf 10000375941) (lf 106115557171377) (lf 3359035) (lf 7896125297933001785398)) (node (lf 46732801155093) (lf 8191327264458147414166) (lf 95667175669776) (lf 46732801155093)) (node (lf 11745468587) (lf 123709890961617) (lf 98966247473176) (lf 11745468587)) (node (lf 135801968320663) (lf 1135041812513849524) (lf 7084333445201925619756) (lf 135801968320663))) (node (node (lf 11476787339) (lf 130306155323595) (lf 3391829) (lf 138552693194836)) (node (lf 118208171532435) (lf 119311374647448) (lf 9297969740255699828752) (lf 118208171532435)) (node (lf 8707709976289488486540) (lf 15906676901) (lf 7822338305145354944536) (lf 8707709976289488486540)) (node (lf 105565532897432) (lf 14020088513050138345532) (lf 7896125292435443646508) (lf 105565532897432))) (node (node (lf 1171471) (lf 6510223377) (lf 3457393) (lf 1153051256375050252)) (node (lf 1269899) (lf 1826971) (lf 9298113855443775946768) (lf 1269899)) (node (lf 3288702993) (lf 68726792233005) (lf 8264952079822667284510) (lf 3288702993)) (node (lf 532541) (lf 141304157438144) (lf 7822284274044454305838) (lf 532541))) (node (node (lf 5435957257) (lf 134704738771141) (lf 6420151563962208682000) (lf 5435957257)) (node (lf 532497) (lf 14832804045) (lf 1245208) (lf 532497)) (node (lf 29140480991253) (lf 1657385143260282928) (lf 116560312827956) (lf 29140480991253)) (node (lf 4362592303) (lf 3375405) (lf 138550545711156) (lf 4362592303)))) (node (node (node (lf 13221798021) (lf 1153027620231151800) (lf 3408193) (lf 9298122883533751631926)) (node (lf 117110136283283) (lf 5973401685) (lf 1179664) (lf 117110136283283)) (node (lf 1053937981860438154) (lf 1153045214564942032) (lf 7527091320773662916632) (lf 1053937981860438154)) (node (lf 35737953558581) (lf 7986667575) (lf 7895990184446622285868) (lf 35737953558581))) (node (node (lf 3020038157) (lf 8707854109071898083468) (lf 3473751) (lf 9298122895628379537484)) (node (lf 7895918115861830975622) (lf 1007709) (lf 9297978747454954586128) (lf 7895918115861830975622)) (node (lf 91277957943850287122169870) (lf 16040911015) (lf 8265105198911463276568) (lf 91277957943850287122169870)) (node (lf 417835) (lf 1153060609204256956) (lf 98967723868206) (lf 417835))) (node (node (lf 3154370575) (lf 15034097808) (lf 3449251) (lf 1153051258790969392)) (node (lf 855771350710796430) (lf 6510321741) (lf 6641539518842936737816) (lf 855771350710796430)) (node (lf 106114751783057) (lf 1135037413930598604) (lf 7896125284738862252062) (lf 106114751783057)) (node (lf 8389107765) (lf 3514795) (lf 117659421818926) (lf 8389107765))) (node (node (lf 97316511015049) (lf 9002984002601856041108) (lf 83572547584016) (lf 97316511015049)) (node (lf 10625756967207314849808) (lf 6510338135) (lf 7084324427007554584600) (lf 10625756967207314849808)) (node (lf 101716973740197) (lf 16577880243) (lf 123157516910646) (lf 101716973740197)) (node (lf 12953575607) (lf 3359023) (lf 7896161325630509187124) (lf 12953575607)))) (node (node (node (lf 11208351879) (lf 1613893) (lf 3391821) (lf 123158187999296)) (node (lf 117110136283269) (lf 6510288981) (lf 7527046280379342618640) (lf 117110136283269)) (node (lf 90673421238059478307651620) (lf 1925349) (lf 7896071238244798824472) (lf 90673421238059478307651620)) (node (lf 4362543157) (lf 16577650871) (lf 9297969755648862617644) (lf 4362543157))) (node (node (lf 95117487743115) (lf 1712209) (lf 3490139) (lf 9076770936559321677832)) (node (lf 101715094462613) (lf 1007699) (lf 8265006115321614434320) (lf 101715094462613)) (node (lf 7010555477762724118670) (lf 15906726091) (lf 117658348077086) (lf 7010555477762724118670)) (node (lf 1548459) (lf 140753999085790) (lf 9297969756748374245422) (lf 1548459))) (node (node (lf 96217938911371) (lf 14295916691) (lf 3441021) (lf 9002983999846767853648)) (node (lf 253977) (lf 8389369941) (lf 7822131139562495524888) (lf 253977)) (node (lf 105564995944592) (lf 1135037413527748780) (lf 1409068) (lf 105564995944592)) (node (lf 12953559221) (lf 3408145) (lf 9298077843139431333934) (lf 12953559221))) (node (node (lf 792713258540826760) (lf 48934106587207) (lf 9297843639466133225488) (lf 792713258540826760)) (node (lf 125356406571173) (lf 1843423) (lf 7895981166252251250712) (lf 125356406571173)) (node (lf 9002839869819446395028) (lf 8389566517) (lf 1671244) (lf 9002839869819446395028)) (node (lf 12819292335) (lf 3506479) (lf 105565330604086) (lf 12819292335))))) (node (node (node (node (lf 1138823) (lf 1564831) (lf 3408183) (lf 117659958689846)) (node (lf 14161436819) (lf 122610110881943) (lf 8264852992934283558928) (lf 14161436819)) (node (lf 1035927981531652230) (lf 1843297) (lf 7822203197156533583896) (lf 1035927981531652230)) (node (lf 101717107957911) (lf 139104664330421) (lf 123159664394326) (lf 101717107957911))) (node (node (lf 84122371432583) (lf 13758980235) (lf 3457359) (lf 9298122889031309770816)) (node (lf 100615985504407) (lf 123709622509721) (lf 7084360451406527102992) (lf 100615985504407)) (node (lf 6936768500368374268044) (lf 133056612319460) (lf 117657945423896) (lf 6936768500368374268044)) (node (lf 106115288703129) (lf 2072701) (lf 7822284272944942678060) (lf 106115288703129))) (node (node (lf 918813498284261508) (lf 663569) (lf 3514795) (lf 8707800028486463782924)) (node (lf 972878684850651272) (lf 1810635) (lf 138548129792016) (lf 972878684850651272)) (node (lf 3288719377) (lf 8389501005) (lf 7895990176750040891422) (lf 3288719377)) (node (lf 1548349) (lf 17249050817) (lf 9297978763947629002798) (lf 1548349))) (node (node (lf 783713206178758790) (lf 102762974726248130400518164) (lf 5829855753602429288464) (lf 783713206178758790)) (node (lf 204817) (lf 15101305045) (lf 95667712540696) (lf 204817)) (node (lf 1089971177462849682) (lf 909421) (lf 123156980039726) (lf 1089971177462849682)) (node (lf 16980091053) (lf 3490077) (lf 9297978767246163886132) (lf 16980091053)))) (node (node (node (lf 11074117765) (lf 141300197728441) (lf 3391803) (lf 9298077847537477845046)) (node (lf 5704687637) (lf 9076798002144061571222) (lf 98965710602256) (lf 5704687637)) (node (lf 11611234443) (lf 141302345441489) (lf 7527082313574408159256) (lf 11611234443)) (node (lf 7010591510958326464662) (lf 1103514964915290292) (lf 95669054717996) (lf 7010591510958326464662))) (node (node (lf 13624270987) (lf 8117504253868195217548) (lf 3424597) (lf 138552827412566)) (node (lf 100615985488007) (lf 778333) (lf 7084369458605781860368) (lf 100615985488007)) (node (lf 8707709974640019669132) (lf 16443547845) (lf 7896125281440327368728) (lf 8707709974640019669132)) (node (lf 516157) (lf 114852565098911132447113276) (lf 7896161321232462676012) (lf 516157))) (node (node (lf 25840603766799) (lf 123709085556881) (lf 3482023) (lf 1153055654555844622)) (node (lf 172045) (lf 1728715) (lf 86871619387416) (lf 172045)) (node (lf 4362477585) (lf 139104127639725) (lf 9297969747952281223198) (lf 4362477585)) (node (lf 8389140541) (lf 3416479) (lf 7896071250339426730030) (lf 8389140541))) (node (node (lf 82209907429028706310520840) (lf 119311307415701) (lf 6641512492847125954576) (lf 82209907429028706310520840)) (node (lf 794641) (lf 16980353237) (lf 123155503644696) (lf 794641)) (node (lf 31339638464533) (lf 16577896691) (lf 123157382692916) (lf 31339638464533)) (node (lf 4228309039) (lf 3391789) (lf 7822338320538517733428) (lf 4228309039)))) (node (node (node (lf 7231862348606289805445) (lf 1153027620231151792) (lf 3473729) (lf 112163071557696)) (node (lf 99516071190661) (lf 48934106603545) (lf 117657408552976) (lf 99516071190661)) (node (lf 1417261) (lf 1153045214564909264) (lf 9297978751853001097240) (lf 1417261)) (node (lf 3825655861) (lf 16577880279) (lf 9297942734051098345516) (lf 3825655861))) (node (node (lf 5167521805) (lf 7449698375) (lf 3490135) (lf 9298122900026426048596)) (node (lf 7896026202252887867526) (lf 778323) (lf 105562780467216) (lf 7896026202252887867526)) (node (lf 97318524510351) (lf 16577781959) (lf 9298122867041077215256) (lf 97318524510351)) (node (lf 11585104751533025017898) (lf 1153060609204125884) (lf 7527082325669036064814) (lf 11585104751533025017898))) (node (node (lf 87420906365067) (lf 1728595) (lf 3375485) (lf 1153055656837546032)) (node (lf 999886538786652302) (lf 8389402717) (lf 7084261376612771282968) (lf 999886538786652302)) (node (lf 106114751766673) (lf 1135037413930598572) (lf 8265105202209998159902) (lf 106114751766673)) (node (lf 499757) (lf 3547567) (lf 138550143057966) (lf 499757))) (node (node (lf 114908697059465) (lf 9003002017000365523092) (lf 7526956208386795044880) (lf 114908697059465)) (node (lf 1351717) (lf 794719) (lf 94568200896536) (lf 1351717)) (node (lf 134702591025331) (lf 16309182643) (lf 1572928) (lf 134702591025331)) (node (lf 12953575599) (lf 3408175) (lf 8265105214304626065460) (lf 12953575599)))) (node (node (node (lf 13355835527) (lf 117111747289221) (lf 3457357) (lf 138551351017536)) (node (lf 954846693886673028) (lf 5973385241) (lf 7822194185559232315408) (lf 954846693886673028)) (node (lf 90673421238059478307651596) (lf 1990885) (lf 8265006119719660945432) (lf 90673421238059478307651596)) (node (lf 4362543129) (lf 1112522164304265398) (lf 7084369473998944649260) (lf 4362543129))) (node (node (lf 112709673787531) (lf 6510223437) (lf 3375457) (lf 1153051256106614792)) (node (lf 119307280507029) (lf 1007691) (lf 9298023783451228373008) (lf 119307280507029)) (node (lf 8781505959783715651726) (lf 15906726059) (lf 123155906297886) (lf 8781505959783715651726)) (node (lf 1548443) (lf 140753998954686) (lf 7084369475098456277038) (lf 1548443))) (node (node (lf 96217938911367) (lf 1089988771796639890) (lf 3473789) (lf 1153051261475323992)) (node (lf 253969) (lf 761941) (lf 7895918115857467949080) (lf 253969)) (node (lf 3691421747) (lf 1957999) (lf 117659287601196) (lf 3691421747)) (node (lf 12953559213) (lf 3375389) (lf 7896161322331974303790) (lf 12953559213))) (node (node (lf 936845489248239752) (lf 103367511432038939215151126) (lf 86871082516496) (lf 936845489248239752)) (node (lf 125355869642884) (lf 15101321375) (lf 9297933715856727310360) (lf 125355869642884)) (node (lf 9002857884217955877012) (lf 7852433461) (lf 1736788) (lf 9002857884217955877012)) (node (lf 12819292319) (lf 3522863) (lf 7527136373262611120182) (lf 12819292319))))))
set_option maxRecDepth 524288 in
private def p12719 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19ce21084608cdb08a4168465988be107c115432b86561926093811106a9147e0fa81a5042906de09a83fb036d138617e83be85830f4c1604331864609e207fc331002a03fa1f3c3e704fd0dce181866a86870dcc0b3411586860452203c01b0cd9048e09181c482030cc408042c78272018211ac407030908c611882c7046911961908354830f061c05b445b840e0c1433542cf83f20352117c2cf045d115618280d688a30bfc335444f87920862223c51f01c21382222c3a50c910e861d283a0887b0e94339441b8cb218f21d7c3a5075d08de0ca823686e30e941b843dd874a0f721d5c3a507550eb61d283ac87d3106c1f44411888e104221dc447088910a622384288843111c210441f889e107a200c4550801103e22d840e883b116c20e443988ca10e2202c46508090fae22883ea858310ec160443988720b02208c43d058106de20881b6881f103c0db44a5864a0d5a1c8c2a307210e7617e868e861f07dc18740d78192035a06ac0c901a90d460ed8350837b08041ce40bb85e202ea0d6c1ab03ba06b2098c0a3001104ae09581bd026107f60fe84a4885b08440e2433f88b610b2092c33f024906361998286820f00840c681068d2f0bf418a440d88ca10340db42c586ca0c941cf4279864a0d9213ac275058a09e234ac375038904de0c381c4824b04dc0928693805a0452348c33b06b110de10281c4850f0cec1b240bd817a10da142c207060a0efa111c207060a03620ddc39f066618f20c0c287050a0b420b2c38902ca0d7205ac0010169007e00f822282fb06040dd817c87230b9c17d8310851f02a4181828e871b08041df40fb801e03ea1aec391063e0e321adc35d063a0d6a347c1b9078a0f02346c45f07e3113c1f8468b821604d2344c14d055d116609a845908b60fda343c37502cd0116064804505a1041e19c81068d0b0f24161431983be07ec10b431781de1a12161c31905860c5a204c45508111a1607380df09c11136077844c8d070bfc18840478056011a340c10f0011027e0fb82128027004c04f447f81c611fa333c45d085f1154217419f874a199a0cdc19b033e17f233fc1ed0415114e22e83a307a30f44229467d81c6134a1d4c3a5075105de0bb81c48cf70d9408681c48cef04940e24387870e0eda33ac081013d012e1828207078101260248003009501960ff8064873b0c041ce83be8ce707641a683ac81b3032406c465983f60bf41e483bf06660784175865187720cec10d463d85fa18f2324c2e1068e199a31ec3c90aa307ec1e0444d81ce03b428f436f85e20ee210dc3b707720dbc19483268433086c0dc821885170a2c168430f82a20c3a225c36f03120e7a21bc081016d03361b7839e8063033401844338806115a211c42308ca10fa049c093013200221f6c3ed0807119421143d787ae100a213c46508650f4e1e9842687df116c1f744258cca11021f3c437088e102a1f1c40908aa10920adc1df02b50f86200845507c50f761be81d507550f6619d8356879f0f5423043a186e20d2422f836d07a611321b8c1d70c790c3e0ef821284bb074c12e430b834e0f9a0adc10d025902ee0f383530775008e339824f061e0c2c17483c5079202ec0ad802286a30e9433a425d874a0b941be83aa846f07ac33b415b81da093c24a40db88b60f82035c3f50415011604280d880470e8425b815b06e217f430f823d0192036406d801b00ba039c28c80a90146186c0048395004602f40068099012e18642f4837b052a065c32c806b06de0e32011c0a90c360e5405180090c3e0b940ed80a1074a09741d5845708b2117422f83d9079e0f441e98405086610e41ee844b085e0fc401185a5021a011411b861906a201be14a825904c5008e0ed814d006a01bc3248023036606d4063819303090dc602680510cd615421a8c0a101161464054861b072a0a0614a82f904e7096413f42378c3e0e9410f827904e2095c167837104b608cc30d834506a20e5417c828107160b040f180f9046e049c0a0836c84bb0de41bd861904e609e412e821f001119261a4811e8c7b0b941a483ac894b0584242c10d03c607121fac665082902ee05d83a1874212dc07380df0a3201942a842af874a07641a4836d0892112c1ec83cf084611641d682af05650e861fa8065098502ee05d83a107eb03b40708484874312dc0adc0df0aa102ee06480d901b6028400d804d00c200bc015802d05a2095c25284b70c3e17242fe814706c219ec054861b05f2056c1ca845701760f64219827e82b70b940ed83a507560eb41be8345069217a42d281e302b604b205dc1ef08ae0f641fa8405026a06d41d0818480d71924067806b0ca202ec31e467b81ce1462252c4a5098703a40768474894b12c405484a4896307b40f585c0894b12c40cc84a4896303b425844a5814203b426384a509860d840e78145072a082c33cc41307b20fd42028135036a061233bc15f030919d617283aa8137026c06340658192029c06c406380c6001c0324673849e0f2433980df0ce910661eb841887ff0f5c1ff4675849e0f2433980ed040e1542339c4b701c2081c24243fb889e0fea338c135089219be23283f48cdb0204004466b8192036a334c25b04e5199e1b683ad0896199622d845885670acc11d43e783ba084a1eac3d507cd198e19283210192036405480a7073d) (ReplayFast.packedGroup 6 0x6b403481150c761514142804b0d860c140ac833301b20864225837d0cad18ee29f806d822a07ec0d6806900960c140ac835f01b20864060863b00da0e820acc6f102b106b6226831703f60c1406c82850e0a052437881ad04311c160fd830501b20a1403481590432085c0d6c18903591a6e0e982df0d35151606f85448e0703b406f85528e03037c2a6453f81be14fa37fc0e709dd05ce0e48172844f0b2c113440f82160744207435383ce0d4a37ec1e703890ce61dc834f067107560ea8522866b023c19a46f1809604e422d46cd811e0dfc0b9413b838a00b609d802c8d8f012c142868d8cc615f22b0c6f108bd0f86172808f0d9904060518166802b0054080433587c205ca0a4c45b0406085c09c804a827f05242bd413d86020f0a090c68d024102be05780ab001100860828021027904560a68560820b04fc09e8335020901860008060805b00b408a41ff82c207fa15dc2f90806109c11d82bb04fd0abe1b082ae875707e43354339850a1b1c02541a383f208520c8c0d9003619aa0c7c1cf0755007610081a302c2029c0c781910672007237dc35f07261b8237cc0c301b11bb608881c48263029409841638692042c08e40cb8196058c242410380be1bb201cc1b50ce600e200ec18f014e007408141758cd600ac0ba46f7860a019237ac2f305a11bce335802d02e91bc601b8243883e090a01cc2e1069a00e2113c22702e9007600e84548ddf071408883648ddb017400446eb81b2011405b46e982c600220a4c1490ac11b9e18f831b073d05d606c866b00360182091c1e302ea048a372c0f902551b861828207078504be0ba812e807300e4121c2430db507fe0ff81c48a470d1c29146c58d861b1236ec1f90ccd09ce17a8272811b07540464483847e120a163c079058d061e041818684c70c1c13146d383c21b72228c1f908a107c60f081f08d8b0c14025828500ca0ccc1cf46c383f2113a360c2ff05520c4a1c6c2fd07191a8e02a82070cb51a3e0a2867e8ccf055c10b4273852609ca0c7c0a703fe063a32dc66b00a90dbe103805486a70d4c1b740678036019a315c08f011611ba131c0ef04c515f61998364875f15ec070853e84c703241d780c904c5158e06e84868a770b940ed83ac8a53070416683c0875f03c4070848684c70ebc25e408d811a098a190c32106b10e1e17781e5070d12561a082d0816302b4058800889070b5436d40b383fe0c0c05980d8871f0c8c18d838e886b07fc05380d487a70f4c21a444f860602a406c43af81de0e8e0718482852f0e941d1426385ba0e041d7866704b20a5c131443d86020efa21cc2d50d6610f2215c259087110460118250874710441d641cb8396052c10542a785d60bf41e2831480ab01542bb80e10a7508461be837f0c5907ce0fd83c9023107c6175852883770b5c1ee411f83c207ec1e3821680ab015424a853a80ab10ac29d86c500aa157208cc1dd034e085202ac1190d86084428f86a30746047c02a81f103e6170208fc3f707de06ec17482eb0bae075c315814302160d2c01d811e837707ec31e82fd077e0c4c19982a706ca0c940dd40558d2e1a8c2b181430216015409a43a38232084436181d906920dc422e83d105ca07ec31e82fd0d5208541af83bf0282064c0d3819f072608f4161856b05220df41d1421187921b0a0b5c6d308b904663618119089e05040aa821102d5083e154868e841b0bf4189416b83ba07840e385850ad6158c1d2834906e20df40f9810b08ae117c20683f10dbe047401d816b0afa196c127835d05520b0a08cc1dd03c2071c3618193034a083410785850ad615cc1d2834906e20b941be81f102be115c22e86c1081a100404781190afe1954154835b049e0b0a0b8c40102e11b760fd83c704290ffe09a83ff04751a760fb86e087d3075c34e838107d2118c36e452987960ee2291c2e1075910ae29d852908561b1406e84f708360f2417e852b05ca0d241b8845f08c20fc420f83d50dca0c5411e824f0a4600ec36d46e583ae0ba417385230a4a00ec34e86df0a1a140c0ee86a28d6f114c1a8469786be18f2196c3c90d2d03f619680fc8a530374294442b81ba1ada0b6c16d01a10f3e36e83cf01a10ae6173842a845708ac15c83088dc7117c1f886de89b303ac26c46e182aa0c2a36fc10b0286047a36ec34d05c20eba0dac2e1087904660da811902e11b6e112822a8db30a541bd83a28daf096414a827e8dab0ca41c7832506b11b4e21782628d8b1b1429d46d188c210ec12483088d9f010401e8008886305840bd44118822118211bc395046d01ae03583aa87af0f5c21846cd87021b02365c20b07ea0eb2364c2eb05fa0f1418946c183aa1b02347c2fd0d1d1b1e199821a8d8b1b1407085768d8b077c24a81570d521b0e0718582892b037c24a46c182e6100422e83aa8d43077c0a886a08d7f089411d46bd84a20b0a35dc24b08891ae61bd837d0bd51ade06f84748a53038c29446b583be1aa2359c46108760c22358c2dd07b91abe17f80648d5b0784351469984061a62355c1df02ae1aa60fd83c9042d1a9e16e837b07551a961bd835084f306ec19982788d470554350c1f7042d1a7e13482d088570bec215469d83a20b6c01d869b811e034234cc05b08a11a3e173831287cb08ac1f280d088570a8c18943ff87fe10aa1f2c41f07c9)) (q (ReplayFast.packedGroup 6 0x18c174812f85fe07dc1e486f1075e1be410c406380a2051c02f824b092e0f240f986f10d4210240ec835d009204bc3214051890e092c0a383a100be0ba424b82fd079207cc189806300a20aa40ec8484890f092c0a38497074218f41af81db0d76037c2aa43a18496051c1d0805e890b0d7432743a183f20bfc31e868d0b550c96154821f04e90c8e0ed82e5068e1584291431785520c5a125c1b10c35090e0cc868e83b30df41bd85f4836303b424b417183da124a0a3c4870b0d04de0a8848480a711740af817080a301440298546825f00dc01a85ac817b0c8c19284bc80bf017c24b80e70a6d017e24b80ed00bd0096097802480bf076424b85350a3a04dc0a382e900be13f40a680df017a137a02fc1b1021a077c0fb80c908a2119c02f8567061d051e29a852f05c2125c1a380370a76090c22f41378a6a125c0ec851d0a1204dc0a381b181be137a0a3c2e9028e02f62338451003607e417f80c90c7a0f242d5832d06be0c4c199823d074202f427e41378a12125c29780df09be11440268697035d048e0fb81df021a04dc18740bd83be0c6410a8189019a061c33380bd024605fa0d7c3470496051c222836d036206bc338453581ce125a249c1eb0b8907f606581fd016d076624b848701ce14d20cfc1d9033d121e077849688a7081c06481e10ade0f1c362802d0d2a0a121fac37d08a5072e1b883f503950f0e33984828347079c0ca40d785fe07e40f083cb01ae068c14642c586660b12153c2a7049e01121ccc20107320f0a226c3c10a5206e410d82d1067a0ee220ec2f70925101e1228308866f1074243431180b2015c00440b5860a02d2178c24f0d050ac614485aa851b0bac1e5831284e30bf4011c2e900460c42133c0930012087c138401f851a0cdc00f4045878a0a9c025828506660944226833b00960d04192820704460a1417f80c905d61b2424a83b3008a0a24134825e838307040df8194840b08140ca4265828a073c1208361088904f613282b104cd02d60fd81e105e2101a03dc6e1040204f405a403180f6044c0184667818606240d5465985ce0ab232bc07508b5067e1a4824505ae067a2c4c2d70d661ac2229c19d00d50f7610186fc800b0b5c1be845307b900060028001016d0b8e182858880870b8c02144d7811e135a0b1c14302c519460c886ea82c707640b1433983ce0ce2203c3c70b3a15420cac3c5080d05ce0ca815f02e51166085836108b20dc231dc141024d128616382c2831f0b741bd8295031d127612086be84ef09dc24e8347094118a621d840a81af07e417f819108ce114406481e103e20f2c2258215024a159a003c0070002035a2f9c2ff0af50356101805b01a9035e17f813100b2035a2cec59d077d0c9e1cd8397064d0036233800d08a116ae17e83c903f60efa203c2fd05d60efc2ce83c080570df40ce818e801b00ac00684068b3b0ccc328459985521b222c4c207008915ee174824f0629130e261851901ce12da0b5c2dd02d5006600c8349068e166200cc5f306961672005c01900150f3e10886b90bd9010e0ed803b079d00fe01f8042816b001405a457581c603ac268443580b610d21dec2fd0779068e37c81a28adf0c142a8c3c70aa1159e0c381c48ac70f742a9c2990d6515161be842488f7016c23d453f80b6116a29cc2bb087e0c22275c201060a03641428189043113a60d0821489b30904112865889af0b7c1bf806e8277059c09d44cb84821b6a0b0c1dd02c112f61b286e082f7081c227406b839e01aa0b0c161034205ea249c23f0871121e220830882b705440ad437383f20dca242c1a7013d11ee101866a888f076c291432186360c821d7c2ff06250eb60ec834905ae0eb218bc2e7062106b60d683ae8047008c189419b862e03cc2b1847a82b3066c0ac4115822a1c0c24380e1097903760c5844701ba03a42a9427786960d24265422f85da08bc13b447f81b20152233c2ff03f20362012c1e3090a1bba005c00b0049113634c8364876b07841da42a385ce0a8c334412f83c6070c097442585ca0c242128350889707841e58216831f114c0c7416b8d620e040b5440985ce1b021fcc1df0db90a5e0e782968747038c26c437581f205ba04fc1dd013d0cbe150847483ff03240ff4165865e05921abc0ef08fd03ce0718307062e03ac23340e581e60394267404380860022135c26b0d3d0ad607880ef092506b607880e30a71062e07180f101d6135a0b7c097002d057607784ae82b313a40cc84ea827f0c1c078844d01d611ca08dc299053a189208ac0ef01e20e8a07ec6e9038903ee0fd81df0ccd036e07f80fd01f608c2036c1c500cb062c0364061823614fc032828503be07ec10a830501b2062422d804d00960d7c350821702821bfc2ba856701b6046408a81ef0b1215bc08483a503b6057c0db40038006018208ac1fb01921a5436240db83f60efc2a8833303be032406c86c30d8a112c1ba86770769019608d853f03f601940f0806902b2085a036c0830d0d0196036870300da04540d6806d050a012c1828065040e113c06d833300d2057409f83490cc60e7c32a831f06ad046e076857a822b03b431440db81da16aa036c1ad03f6046406d859b0bf601b438040db822a1622068c15f03a6042c0f78135036e0fdc1fc82b501b60fbc20480d1023605bc0c2411583f6) (ReplayFast.packedGroup 6 0x7e417d81e105d60f2c0a8831480670a841e486a9057207741ae852b08ca198200cc03b0065002e00d84ef0d5601a400d820909de015406980f507d60f6c06b835b0d32119c2288069003213e428285310b560f241b8814306921954083845f00ea194c1f8863f0016058a00cc45100ae0bfc0fc819101ae1a6431e85ab07920ccc198839f09d60b1c19682c305ce0a4427884e50076006427d85070542111c0ed86e2803316ac1c983c903f60dec1ad86b70d4a064c230821507aa077434d835d00321982019c1b505c21362015c1ed07e9006e277803900aa006c28d80a90d3214141b081ed028a0bfc064845b0446081c026805900ae068c29882e507ea143c0f1802b0a2a0664035837900660dec058852d013a0a8a019c5150332078c2978001016e0e5407e8085031e043c16882e70a5900ae0f6814505ca0fd428781cd03fe042409a83f707f6199420b86a506a21a3c296837903260254218401b8a3213bc01c804500aa081c0d18129048200cc06782510722092c0e7852308ae100c132834708b6013411282e10446006c10380c904f60be424e823906be1b841c980ed052e11b413e81fd005611ba067c0ed08f100ce1a382e1039e148c22f841f099600cc231841908ba100422b8265074a0dec088824b016603b4067846d08e205cc08682c503d60664237820b03c603e431d414b833201aa088c22505f210aa022c4ef0072015434c804504ca140a022c207034614aa01cc4ef00aa0444022814b09ea00e428d414b815201140e7852308be107c1a382e1033e132a088c4ef00aa1a6402281110a3613d428081b90d3214040e1845a822313bc02a8045029613e434c850503da116c0268110829713bc02a804509de1a640a5826509e5052e0e7852308be107c1a382e1031902a60768476808b02a40228521025303b423e40a98d3202a40948530815302a40de852081531a640de84ff0a16052c0f6836101521124337845b009a1a2a0dec699025100e61d38038831b00ec2654129831a04a20dcc145028613d2094c2fd05d61b241e281c1037204a40cac3c1077e0cc4199857d032a0e7a0dcc2fd05d61b241e281e5070e0edc1dc82ad070a0c8434883bd05061132094c1b9076e0ee436a826b070604a20cac2830929063610082fd05d61b240ca83c503820e741c681bd031909a60f28194831b15f40c682ad092a09a41d941c3809a090415741a18a7e03720cfc037007611aa002c3950009044e089800882ff0c1410386f282ef0c1410381910446116c06481e10ade1b4c0168566812b027404a80af0622115209cc595036a178a010c05b0042035201ec03d029d00e623980390a4104b62b78139023d00f61d1830308f600f2094c33d06b103ee1a58482813f068404f403d807a053a06cc3610286067a01ec0d9087a0c1c09480c901660dcc02680fb007a03ac28285150a6204ae27c81ef022104a607580e309b503660a780d9087a0c1c1d180c901660dcc07d803d01d6142c1b684f3068e0f0a06cc43d07460324059837301f60362093c157051503ee0fd830103c20f1c369855101f60efc0c6802d035605dc1da40d9887a0e8c0598373009a0c1c01e80eb048a036428b812709fd036606c8446824f07bc17b822506c210da06cc361064a115a01ec37303f60c0406c80ad0622077c0ab8319007a0a2c07c8127051e04ac0e1810f06360ca40bf812d013a04a21f9c0eb0cf908ae0eb803b0696092411583f30dbd08ae16a843b084208aa244c0ef08d1121e077846e890b03bc23e43c380760f0a22cc0ef09110c96201834085430d1c1a584fe842f0a842814151842e01e41b940a9848202a204cc0990649027e0a8809e8223050c22c410f821e044411442d385aa0b4c296436d888e142a054c36106d900f6020803d01510db61a5836c88cb0df41bd8510887b03c4075851881a30c241b080d086db050c1b644378216050c1ff442383d607b42e341f583ea13a20fbc68703ed0c9e1df8327078100960fc80c903be08540ba802487bb15f421e400f82a204340ef800e87630ec41a7866c825b0a1c096428b83f21b0c05981ab042504b6096836482530c0c06483c70dc20bcc145400f82b6003c09442a586361192147c6490255096e16b82d50a6102a60588222803f096c152845b01520c0c00f828e808f04341ee400f801e011a044c62b08f20224255412d822204b21d7c10d086d0c9e1cb831f02ce1bb4193434185ee1272008c12d02560044340431f86360c7c18e81670cf500be1a0802f04510e862df81970b650c4e11f84c8858b0c0c101866b01b202b4081414f829e0d5a0fbc681038907ce17b823f0b1106c619b8482829f053c0bd813e829f1b0c0a6c0ef01d611a20a3c24b078e013a097c29d0b5d0346211849c80bf0d84345405186c21272027c497009e01440a3804f02821ad40278497029e15e2028c14d0abd013e02884970626014424b805f058a16c40fb81b10c4e013c2f181f30bf20f2401a812f08121bc4174835d0c6e01241bf8642809f00d402780d10627037c2ac40d183e617e42d583930c7a0d7c23386af0142034430a404f809a013c22d8558858b017c0fb831303be18f41e485ab0d42147c162431380a206c431341f780a2125c077863880c70c7c252405180a2125c06f853c80a3017c125814700a2))) (q (q (ReplayFast.packedGroup 6 0x18c430580a90c66001614c8004808b116c026853f003605ec37b803105b203c40478095016e02a402283e9020a07ca022c5b10c2a00ec0af8197008902de2d485cf014b0bdc05640958dee188c30680a902be18d40cb83e0811f14fc111845b0142013417a80630036023c149825902d61bdc04a80a900d2183a04ac01b00d217fa031c293047e0894184843f0806109c11d86fb04e500c616c814d006203bc07886f702f6125c03184ab097612cc05484cd00ea0012031c03101de03c40bd84970dee0534031805b8152096414982f500b6023c0b5806902c9016e0a6805b048a1aca031c497094e01a4257405b895a0dc424d403182361b0c02d80a900c600c431b80d90b5d00c614c80630dee00c402d801b012a001430240958446028422d804d01521bdc03e861280c7088c22d8057026200a436180a30dee00c4054805b0036023c052829d03f20c140c8803f08b6013400d80c9029a02541c086b102d6117415b842f0b1204f411e821d00fe08c40318125016e059c216804a812b185404a85b0814b00c400d808f01521bdc149825902d601a4304407d85ea037a002c1970009016e018801b0d8602a42e9812900b6178c1c082f7048a109202dc2f5031900c601880d500b6055405280a3007e01f209dc6e1066204ea0bec2930b11046e29f801b029a03c422d82230dee05ec02680a102fa0bdc08d818f031a037c300418f8c0607bc1b08245020e0ff402f85a8831b135c2178443080d01a60af819700d105f62df85cd0b9e0e840af8068829b0b640a64175860e06820a6c055029a05a40b9c53f003505be11486f4829b0ad40b480ff02e614fc0b7814c82e70e8c0b7c16902e605bc0fc801b0d3a05d20bcc0ef093d05d62278245074e013c0ba82f50aa60eb20bac0ef091505be0b7835682e7069c0b4817300361a74369816c82e705cc0b7c16902dd05ce0d380e30da611620b7c69d01fd04be0b486d3078e069c07f86ad01e5041614c812e8063035405280a308f60b2c21a805b040600a40988031020905b6077849882cb03bc25a412b807a0a64095411389ba0a4c26f410582260412000c0010445058e0ee81f4801300a4004415380360e8a0a3c0eb09c504d6075852e825703ac26f41298526175207fc01b00a901d614c804e803b0a642e7401b825604d4078801d0b6a17240fc830b02ae01d405280a3034e1b0c0ee80c9060e116c01680a900e2195c04080570622071400d80c7052204a407f8179055608bc2e8858f083a175a09ac01d026905063688446826b03bc246412b803a03ac273405f8286017a00ec01d0ad5036e04080da824f077c093412181de123a088c37702cd043e0758486803b03c4103810f022200740d3830b0da6055c090412982fa05bc13681648243157406c8584803b088c22d82070142013400e844f02120b6417b857901be15c2016c45b060a081c349802d0cc61b82088c10f040e05ec15a86f70232116c1118147014203bc16c804d05320bd406f8490821f03ac276410d81b2139204ac14306c2091417b81ef00be041c1fe407583f20c2c0d382cf00ae016403a809482130a6430d4107887610a4159830881eb066407a40fd848a0b5406840f5872a063a06fc24506c20e5429c406d8192081c025828508b601b411140c585ca0e940e8803b018a06d422b8461081a0f540b640d382be07bc2078234819f0bb413340c5869a00ec09081b4816f0a1c18d83d8810301e422d406d805a01b2009c0810025010602086e480e301c422d40b185920b342ce8528815b075c1a5803b00a20fb436f40a988a6116a034c4d707ae01a204ec3310731025e10481ac812b006c0624091804e00860a9810d00410216028843303a901be1f1818480d3074c366404583a61a6c1bf8334807303842ad4021886a080c0104027879a00da004c027001100de18282070d8d00960ce868e8037024404b8008801713bc00d800b0072011401b847708ce02b4228804d05f6106c31e85ab079214c41af839b048e1a2427c86a1004900de0228039079202cc01b809505f607e40ba8467015a18f42d583dd07360cec012819f068e1932012c1f907ba0cec05980c9004900de037808507920ae4059846708a20bec299863d0b5600dc1cd839700d202560a486f1011307740d5821880d302b405981f9019205d400183dd050e19d418e8389044201a4012c1df004a0c9a034c2a100d2192c1308644810b01bc23e82410c7a0f241a381db06be02142228141063101be17d82510065011603780450a5a106c298804f03f616ac1e4839303b61a9c14a837b08ba1adc217819309ae08540ee850e808b0114037c2e704a20cb2034c35b00921902022c41b0792013c02281f908a2119c02680a1009e18f42d5835f072601a4170834700de1a84042c35b0092067c32640698a660be424e83d30dad011602282db00d101be31e85ab06be0e4c0378479035e141a037c34706f601ba034c04500d218f40fd85ab06f60d1c1af839300df0ea422e842f07a201bc36c8193043208540a081c703ba1aec044406988fa037c271404589ba037c23c403988d2037c267403385d60f2c18a400b8016006c27780550072114402680b30d3200cc28285150a621aac09540338d5600e41ad803908a2015c17d81f90322119c31e85ab07920a2425080328073) (ReplayFast.packedGroup 6 0x69416b801f049a158a028c01701ca005c234401180220144010815280a3004400d8051025e00c2008c16900a20f1c0fd808f03c201642b780b5050a004419986d3023e088c22d806d031201940a780cd0dfa04941da405181d6014c02c801b02d2016c0318051024e149a031c48900b7016400d816900a6077c0fd80210dee000a00fc0050921000e11180a3060a064422d80c902fe000c0e281f7017a007a02cc3a300420d5a029c05308b6013400b82d900b2016c27983ad08c210ec10b801c80b7005c029845b009a043402cc01b002e13fc285848503a2042c0a180510a6e02cc17b824506c2016428b4053802e15d402980d907e501660af81ef07fe0afc0db405381c6051a028c17300a20b5c17a82450ac5014601e802109e100f60108011016a10f2008c0e3004203ac008805102aa01fc0ab803d09b6134c268812b045500f60aa8157004200f407580a900e20204029850509f20364298405386b603ac052803d0542191c01d805b09f9005607885208023014401080eb002200f400a84db09be044c17a807d023e138a00ac051002205cc29f8021007a03ac17b81f9060e047c22d8223009a015c02c80a100a6018c00a8509016202b427e406383f203240ef86ed030e084a029c2f3060a0324114816f0ca20b8c04e825e80a3008418380dd0a7e021a00ac0eb014a0bdc04a805300a20054149850701b213ea029c0eb0a5a05f4298405180c614ca00ac589087213ea008c02101d600f400880150a7e137c17a84db023e138c095807c802b004401081748023008401e80eb00fe004426d84df05aa0bd41248015023e031a00ac0210316004601080eb00fe008401e80eb010e0bdc08f845b009a03040088537010a02c2008c11f00420b6407582f7014a00442b185308023008407580a505ee0b6408f80c10446028422d804d03f200540ef8213032600442b1851700a2057c0f7839500dd004622d805900ae0134182822303f2032404e80ab002202ba00ac2f7015a016a008c11f00420b6401e80eb05ee029402981df0d9e084c0c381890dda01ec1b2831b054a0e2c1478011002a09d414880d08183047c01082d901d60bdc05280c0810f008422d804d01d6034c075803d01b6021c17b829901f9036e078851c810f03c428d405b81d60bdc04384f900b613fa069c0f10a01031e2b184e2818300f4075850b0ac6142203fc0530036135203ec2d90281019e0d480c6808b04c40334021802e01140108054808b005c03e815703be07ec08f821300aa0b6400b804508b6088c0bd805901460304367807f047a1614069858080fb0b6402a80f108b6088c0bd86f70b92186c08485fd009a028403e40d587620eea069c2f50ac500ae0a2802a815302a40bb40c583f20542058c03d026900960e48024814f04b422d40a5848a002a04ac2d30015023e0df80b0808f0324023408784b6002a029c16901fd01260438110808b008400d403f81c61162018c0e301de120200bc01700a9007617b8406802f00743618017008a1bdc054814d02da15cc002856a803f029c080401d856a005e00e845b009a14fc37b8031003e005c2e285a105ee036407880ad0c2a180c05a860c802f00c400e853f0036088c050845b009a007c0af8017032e00fc0f78049015218bc0e983a50376115c2018405081a060c0858133068216b2024c09501e20294311403f8a7e00c400f801d002e0b642ca85db00760d2c07884cb0b9e107c054845f0271005e29f801b00620074111845b00ae04c40148207060a0644049801f0146013437b803f043e005c07b81970092023c05481d30c5e0df402981ba812b03c42d4408f85ee03c4084818e809300c400e801f0a7e175200ec53f011e0bd400d86f7003a012404a80a905b2091406285630b45031617a8563053208ac3074095812a03c42cf4095853203c411585fe8093007429f808f05ea006c37b82d90b16170c11f856301e2012405485be803b14fc22d82230036028402680c50062007c29f808f0036007405480050b2e012616c82f50bba0a64124834b007606c200ec01d01e2163200ec2d905ea03c4122801d066e0122047c2f50446116c02b81310052081c18281910062024c29f801b0146053401f821f002e023c16b80db00fe08f42b1408f8dee023c07885fd01521822047c53f0036001429f845b009a088c050801b01e2023c04a80c583de057c17a819705320e541b08245030a041c20540958b2e02d42c6408f8a7e088c050801b011e07bc0af82f5032e0a641ca80d3030a0af41f3408f8062007c37b853f040e0c140c8845b009a088c05080a300ae04c4049814d0052087c01f801701e203dc04780a90bad023e00d81d305b2057c17a83a1003a0e541228309087e110420282bb07de06140d9836706d2047202dc23f0ac501262e5803b01f5011612580a9009d00c6022805b02f200c4024830701de03c42648313097600ec054825306b609dc323405b8446028422d804d02f61bdc022803105b203bc078849700b60bd403184b8808b00c416c853f0dee05ec00d804501e2023c04a86110b5e18942ef81ef0152042c0628636812b006c047822301421bdc17a80950152035414c82f5047e151206ac2f50c26178411f815f03de0a640cb8395016f0c243148184812b116c02685a7015a1732047c6f70c42)) (q (ReplayFast.packedGroup 6 0x114402680e70576115c263825d095207740b181490071000602a800905fe001c000852b0046004422b825d06a214ec1b8850d06f20d1427b81dd0015004600380550012000417f8023052211d4006804f08a2013423380a1048e16ac31e839306be0aea006c055000e003400f80e70039003602a81f9060611fc1588055000a015418183c90021002e00681610015001e00386c300a9001e0018013004e000c0038573003216ac1c9841b02d20f3c17e819700aa005c012801100d20a4435b862c804f0154001800703f2035c3578467081204640128573014217ac2f683cf072a0d4422b84270501000e02a800700060076002801c804b0014027401180461af2007c00f0412130c02a800500220154357857302f60bfc104824b01da009426380f509820c5c2088408804b1abc2b98207078a09a420484a900d21302008c00f01da0072006c2e908ce07e400680bf0022056c11382328043001425b40198792083a009c6af00a9002e0fc82ff01920ba41e481490329002617f80c905d6119c06b800903e20f2c18a8013045a002a003c3c9000d004e1868180802309bc009400f800a0152005c2ff006600a4128400985fe0a32002c007003215dc007802101d2001c00581ed028a0064002800902b214ac292837b05ca01aa004c007000a0084005817b0b0a07b40a2857f05ba00241bd814b0c0d002607a8572800b07340038699004203a400581ed028a116c02b804d0446006417f8011000205ec0518045001200141548317004a026c0408193008219fc209866f00be1572008c1cd004203a4003800b03da051411180a108b6013400c82ff049e004418b83910522144c0ac85270a56090c1ca836105ca104c365836b0575008600386af01d213b200cc45108ce1a641e485ab002e00dc14480b30d0a01e404480c4802f0f2434c8017006e020400d400b804e0f24005802705ce114417f82b9062a01e400bc69909d600e2005c0270d3200ac01685f307f2008400585d90032164a005c017004e00a401685f307f20d6c34c802b0042002c00084670062176c2d5829f0512197a018c08b06f6010c2c7401780561a6401685f3004e0fe4010800b00020234228804d05f2096413d82dd074a00c431e835f002d00e631e82790b5500c62db863d0b56058c13c402d8792009a015c0270052002c34c85e10a160b7c04583c90d32009c01485f307f217742cb8241044a075c01d834b07c900a60fc845105fe112c03c8032804f002c34c850301d21a642e4400b8d32009c01b83c90446028c22d805700120114007817b0d5e0bfc2e085d70ba617240cc8317000a12c4127808100e6002c0e5858e804f1a6400785d70d3200dc1e480270d5e172407a85c0804f05ec34c85d4804b081c15282870dc2198c373835480430d241a385908017078c02080f906560dd2000c0010015007e00084ee803b0004262401b85fa0b0c32c8314802f0894160849c802b000430e401185d20bc2002c005000f00042c14005800a045c02a86af0d32088c01680a3000e0a9c0f4400788b6081c06481c50d0e04ea002c001000a001c008801501c2155a008c007000a18bc008800700aa1a64357817105ca0fd40a28564800f00040028017000e005401c4007802e0044002801d000e1abc34c822308b602840518057062200a400f82a90035007e00f80250bc201a42e3401f88261054202833f046e135c309401d802e00140708540802f001400b8015012d005e008825d08ae118c2028419004a015435786990446028411b85c0802b14fc01340118002001400885fb0bf20734070854f0d5e1a64111845b0bce108c2de80a1009a0e540cc8243028a0d8433c4011800200442fb82e501c2152c35786990446116c2f281710b76028c1888199028a099403585f106f202640ec401180020014008859b01c202442a6401180221abc34c8017049e007400a85b904ca17ba00ec6af000e0aa422d805700ee006e0498066802f0bfc35783170ada005607a8568802303842a44005800a00042c185990002079c2c1820503ce0bac1e283b9076e0d3c1c7821b050e0ef2002c005001f00041538582800b03842a1400380c2000602c8003003614fc00082b4800700040018021060e037401e8004800703c40008307022a04fc0bd824b05320bd411180a30142001400b81e708b6081c18286f702d205740af8395032e003c1778339002202ec1a18047000500460ae813f002e079c183811504c6004402e80470686012406a401185b203bc25c84a3049207bc05b400f81de01a425d400581d6003c00282d700020c1c09f80dd0a7e034c0158518800b0004010814f001e092c0008021060e045437b80f1000a0572007c00f01e2000401080ef097d003e00a80018022000429f80210745000600881fb003a053c00f8305001e027c09b80cb07560004081400f801e048200fc01d0022007c09b80f2803f003c018401d802e0534087800f802207ec0b4801f01920c14053822308b6064402e801d03be053c18783af024601240328083030e1b841a1831f01860d8c01f8355001d00fe122814f060e033c03a82550422197200ec0eb01de005c008801f014e12140dd846108760b64197801c803f004400f83c70d42005c079401f803e02e4079401f80220c1c028814f061e013c17b819b007e) (q (ReplayFast.packedGroup 3 0x1426186f702f615cc30d8395000e185c138829105521864353825908ae109c17c827e800f000400780550042000c191861e8007003c000801505fa0f1417581c10006185c02a820d0d460c54111804b050a0a44026802f047a02841af839305120b4430d822505f2095c11d83d304fd000e0078001002a1b240078001002a000c15483c505fa15ec26140038522003c0008015078a0d4c2d282eb05fa18642bd8315096e0dbc11e803504d213841e085e907260d7c34d83df00aa130c32d847f089e013405082bb0c3500060018055000a003402a8009009e119c05085ab0726001c1e4801b047a000414d863d06be) (ReplayFast.packedGroup 0 0x2003c001861f03b6005402a82230142)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12719 : (runProg 5 (evenMask 217) (s12719,get4 s12719 0) p12719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h52 h56 h60 h64 h78 h80 h84 h100 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u81 := (R (R (R (R Z4274 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4276 u20 20) u36 36) u84 84) u100 100)
  have u14 := (R (R (R (R (R Z5078 u20 20) u36 36) u78 78) u84 84) u100 100)
  have u39 := (R (R (R (R (R Z5374 u20 20) u36 36) u84 84) u100 100) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s12719 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u93 Z1592 93) 127),Z3566,Z5656⟩,⟨(R u65 Z434 65),Z2215,Z4771,(R u65 Z434 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R u127 (R u109 Z2420 109) 127),Z4968,(R (R Z933 u81 81) u84 84)⟩,⟨Z1359,Z2965,(R (R (R (R Z5376 u20 20) u36 36) u84 84) u100 100),Z1359⟩⟩,⟨⟨(R u65 Z128 65),(R Z1763 u97 97),Z3677,Z5718⟩,⟨Z512,(R u60 Z2261 60),Z4811,Z512⟩,⟨Z1120,(R u113 Z2511 113),Z5010,Z1120⟩,⟨Z1440,(R u60 (R u52 Z3072 52) 60),Z5448,Z1440⟩⟩,⟨⟨Z285,(R u56 (R u39 Z2033 39) 56),Z3759,Z6912⟩,⟨Z599,(R u45 (R Z2312 u13 13) 45),(R (R Z4861 u36 36) u100 100),Z599⟩,⟨Z1201,(R u113 Z2719 113),(R (R Z5206 u20 20) u84 84),Z1201⟩,⟨(R u93 Z1491 93),(R u127 (R Z3261 u125 125) 127),(R (R Z5522 u36 36) u100 100),(R u93 Z1491 93)⟩⟩,⟨⟨(R Z349 u103 103),Z2156,Z3878,(R Z7847 u64 64)⟩,⟨(R u16 (R u14 Z780 14) 16),(R u45 Z2337 45),Z4932,(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1281 93),(R u56 (R u39 Z2797 39) 56),(R (R Z5322 u20 20) u84 84),(R u93 Z1281 93)⟩,⟨(R u93 Z1530 93),Z3452,Z5570,(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1606,Z3575,(R (R Z5670 u36 36) u100 100)⟩,⟨(R u14 Z471 14),Z2225,Z4782,(R u14 Z471 14)⟩,⟨Z1042,(R Z2456 u64 64),Z4973,Z1042⟩,⟨Z1396,(R Z2993 u124 124),(R (R Z5410 u20 20) u84 84),Z1396⟩⟩,⟨⟨Z178,(R (R Z1920 u97 97) u103 103),Z3686,Z5745⟩,⟨Z545,Z2281,(R (R Z4828 u36 36) u100 100),Z545⟩,⟨Z1143,(R u113 Z2553 113),(R (R Z5016 u36 36) u100 100),Z1143⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z3179 u64 64),Z5458,(R (R Z1461 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R u56 Z2044 56),Z3826,Z7020⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2317 109),Z4869,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1215,(R u56 Z2749 56),(R (R Z5237 u36 36) u100 100),Z1215⟩,⟨(R u29 Z1501 29),(R u127 Z3300 127),(R (R Z5532 u36 36) u100 100),(R u29 Z1501 29)⟩⟩,⟨⟨Z353,Z2165,(R (R Z4735 u20 20) u84 84),Z353⟩,⟨(R u16 (R u14 Z789 14) 16),(R u109 Z2357 109),(R (R Z4940 u20 20) u84 84),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1307,(R u56 (R u52 Z2847 52) 56),(R (R Z5340 u20 20) u84 84),Z1307⟩,⟨(R Z1552 u78 78),Z3458,(R (R Z5598 u36 36) u100 100),(R Z1552 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1647,Z3594,Z5687⟩,⟨Z488,Z2242,(R (R Z4787 u20 20) u84 84),Z488⟩,⟨(R u93 Z1077 93),(R Z2483 u80 80),Z4984,(R u93 Z1077 93)⟩,⟨Z1409,(R Z2998 u124 124),Z5422,Z1409⟩⟩,⟨⟨Z244,Z1973,Z3715,Z5796⟩,⟨Z556,(R u45 Z2298 45),(R (R Z4839 u36 36) u100 100),Z556⟩,⟨Z1147,(R u113 Z2558 113),Z5027,Z1147⟩,⟨(R u29 Z1470 29),Z3198,Z5497,(R u29 Z1470 29)⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z2079 u100 100) u103 103) u120 120),Z3854,Z7276⟩,⟨(R u14 (R Z696 u13 13) 14),(R (R u109 Z2328 109) u125 125),Z4922,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1229,Z2779,(R (R Z5258 u36 36) u100 100),Z1229⟩,⟨(R u29 Z1505 29),Z3333,(R (R Z5542 u36 36) u100 100),(R u29 Z1505 29)⟩⟩,⟨⟨Z382,Z2184,Z4739,Z382⟩,⟨(R u16 (R u14 Z793 14) 16),(R u109 Z2363 109),(R (R Z4950 u20 20) u84 84),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1329,(R u113 Z2927 113),(R (R Z5352 u20 20) u84 84),Z1329⟩,⟨(R u29 Z1565 29),Z3531,Z5619,(R u29 Z1565 29)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1657 u80 80),Z3619,(R (R Z5710 u36 36) u100 100)⟩,⟨Z500,(R u60 Z2248 60),(R (R Z4797 u20 20) u84 84),Z500⟩,⟨Z1096,(R Z2487 u80 80),(R (R Z5002 u36 36) u100 100),Z1096⟩,⟨(R u60 Z1420 60),(R u127 Z3038 127),Z5434,(R u60 Z1420 60)⟩⟩,⟨⟨Z263,(R u39 Z1999 39),Z3733,Z5855⟩,⟨Z565,(R u45 Z2303 45),Z4850,Z565⟩,⟨Z1184,(R u113 Z2616 113),(R (R Z5197 u20 20) u84 84),Z1184⟩,⟨(R u93 Z1484 93),(R Z3208 u125 125),Z5514,(R u93 Z1484 93)⟩⟩,⟨⟨Z331,(R u45 Z2084 45),Z3874,Z7715⟩,⟨(R Z773 u80 80),(R u45 (R u14 Z2333 14) 45),(R (R Z4927 u36 36) u100 100),(R Z773 u80 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z2783 u120 120),Z5301,(R (R Z1250 u84 84) u120 120)⟩,⟨(R u29 Z1509 29),Z3341,Z5552,(R u29 Z1509 29)⟩⟩,⟨⟨Z389,Z2188,Z4744,Z389⟩,⟨Z926,(R u45 (R u39 Z2393 39) 45),Z4957,Z926⟩,⟨Z1342,Z2946,(R (R Z5367 u20 20) u84 84),Z1342⟩,⟨(R u93 Z1582 93),Z3539,Z5641,(R u93 Z1582 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1593 93),Z3570,Z5657⟩,⟨(R u65 Z446 65),Z2218,Z4773,(R u65 Z446 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2421 109),(R (R Z4969 u36 36) u100 100),(R (R Z985 u81 81) u84 84)⟩,⟨Z1381,Z2989,(R (R (R (R Z5377 u20 20) u36 36) u84 84) u100 100),Z1381⟩⟩,⟨⟨Z141,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3680,Z5719⟩,⟨Z539,Z2269,Z4815,Z539⟩,⟨Z1122,(R u113 Z2512 113),(R (R Z5012 u36 36) u100 100),Z1122⟩,⟨Z1442,(R (R u60 Z3075 60) u64 64),Z5452,Z1442⟩⟩,⟨⟨Z286,(R u39 Z2034 39),Z3760,Z6979⟩,⟨Z601,(R u109 Z2313 109),(R (R Z4862 u36 36) u100 100),Z601⟩,⟨(R u56 Z1205 56),(R u113 Z2720 113),(R (R Z5212 u36 36) u100 100),(R u56 Z1205 56)⟩,⟨(R u93 Z1493 93),(R u127 (R Z3263 u125 125) 127),Z5523,(R u93 Z1493 93)⟩⟩,⟨⟨(R Z350 u103 103),Z2159,Z3879,(R Z350 u103 103)⟩,⟨(R u16 (R u14 Z781 14) 16),(R u45 (R u14 Z2338 14) 45),Z4935,(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1286 93),(R u127 Z2828 127),(R (R (R (R Z5330 u20 20) u36 36) u84 84) u100 100),(R u93 Z1286 93)⟩,⟨(R u93 Z1531 93),Z3454,Z5575,(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1628 u64 64),Z3578,Z5673⟩,⟨(R u14 Z472 14),Z2231,(R (R Z4784 u20 20) u84 84),(R u14 Z472 14)⟩,⟨(R u29 Z1044 29),Z2469,Z4977,(R u29 Z1044 29)⟩,⟨Z1402,(R Z2994 u124 124),Z5419,Z1402⟩⟩,⟨⟨(R u65 Z221 65),Z1948,Z3688,(R (R Z5759 u36 36) u100 100)⟩,⟨Z550,(R (R Z2289 u100 100) u124 124),Z4831,Z550⟩,⟨Z1144,(R u113 Z2554 113),(R (R Z5019 u36 36) u100 100),Z1144⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z3181 u64 64),Z5459,(R (R Z1463 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(R u56 Z2046 56),Z3827,Z7028⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2319 109),Z4874,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u56 Z1216 56),(R u56 Z2750 56),Z5241,(R u56 Z1216 56)⟩,⟨(R u29 Z1502 29),Z3306,Z5533,(R u29 Z1502 29)⟩⟩,⟨⟨(R u16 Z364 16),Z2174,Z4736,(R u16 Z364 16)⟩,⟨(R u16 (R u14 Z790 14) 16),(R u109 Z2358 109),(R (R Z4941 u20 20) u84 84),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1309,(R u56 (R u52 Z2852 52) 56),(R (R (R (R Z5342 u20 20) u36 36) u84 84) u100 100),Z1309⟩,⟨(R u29 Z1554 29),Z3471,(R (R Z5610 u36 36) u100 100),(R u29 Z1554 29)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1653 u80 80),Z3614,Z5691⟩,⟨Z489,Z2243,(R (R Z4788 u20 20) u84 84),Z489⟩,⟨(R u93 Z1082 93),(R Z2484 u80 80),(R (R Z4992 u36 36) u100 100),(R u93 Z1082 93)⟩,⟨Z1413,Z2999,Z5424,Z1413⟩⟩,⟨⟨Z247,Z1975,Z3716,Z5800⟩,⟨Z557,(R u45 Z2299 45),Z4842,Z557⟩,⟨Z1161,(R u113 Z2612 113),Z5040,Z1161⟩,⟨(R u29 Z1474 29),(R Z3205 u125 125),Z5510,(R u29 Z1474 29)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z2080 u103 103) u120 120),Z3860,(R Z7626 u64 64)⟩,⟨Z724,(R u45 Z2330 45),Z4923,Z724⟩,⟨Z1230,Z2780,Z5263,Z1230⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3335,(R (R Z5544 u36 36) u100 100),(R u29 (R u14 Z1506 14) 29)⟩⟩,⟨⟨Z383,Z2185,Z4740,Z383⟩,⟨(R u16 Z795 16),(R Z2381 u78 78),Z4952,(R u16 Z795 16)⟩,⟨Z1330,(R u113 Z2928 113),(R (R (R (R Z5353 u20 20) u36 36) u84 84) u100 100),Z1330⟩,⟨(R u29 Z1567 29),Z3533,Z5623,(R u29 Z1567 29)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1658 u80 80),Z3620,(R (R Z5711 u36 36) u100 100)⟩,⟨Z501,(R u60 Z2252 60),Z4800,Z501⟩,⟨Z1116,(R u113 Z2506 113),Z5003,Z1116⟩,⟨(R u60 Z1423 60),(R u127 Z3042 127),Z5438,(R u60 Z1423 60)⟩⟩,⟨⟨(R u14 Z267 14),(R u39 Z2001 39),Z3738,(R Z6828 u64 64)⟩,⟨Z593,(R u45 Z2306 45),Z4852,Z593⟩,⟨Z1190,(R u113 Z2708 113),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u100 100),Z1190⟩,⟨(R u93 Z1485 93),(R Z3209 u125 125),Z5515,(R u93 Z1485 93)⟩⟩,⟨⟨Z334,(R u109 Z2110 109),Z3875,(R Z7731 u64 64)⟩,⟨(R Z774 u80 80),(R u45 Z2334 45),Z4928,(R Z774 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z2784 u120 120),Z5305,(R (R Z1252 u84 84) u120 120)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3353,Z5553,(R u29 (R u14 Z1510 14) 29)⟩⟩,⟨⟨Z391,Z2189,Z4746,Z391⟩,⟨(R (R Z930 u81 81) u84 84),(R u109 Z2409 109),Z4959,(R (R Z930 u81 81) u84 84)⟩,⟨Z1356,(R u60 Z2958 60),(R (R Z5368 u20 20) u84 84),Z1356⟩,⟨(R u127 (R u93 Z1583 93) 127),Z3540,Z5645,(R u127 (R u93 Z1583 93) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u93 Z1594 93) 127),Z3572,(R (R Z5665 u36 36) u100 100)⟩,⟨(R u65 Z447 65),Z2219,(R (R Z4774 u36 36) u100 100),(R u65 Z447 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R u127 (R u109 Z2424 109) 127),Z4970,(R (R Z986 u81 81) u84 84)⟩,⟨Z1383,Z2990,(R (R (R (R Z5380 u20 20) u36 36) u84 84) u100 100),Z1383⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u45 (R u39 Z1873 39) 45),Z3683,Z5732⟩,⟨Z543,Z2272,(R (R Z4816 u36 36) u100 100),Z543⟩,⟨Z1125,(R u113 Z2515 113),(R (R Z5014 u36 36) u100 100),Z1125⟩,⟨Z1445,(R u45 (R u29 Z3115 29) 45),(R (R Z5454 u36 36) u100 100),Z1445⟩⟩,⟨⟨Z292,(R u56 (R u39 Z2038 39) 56),Z3762,Z6996⟩,⟨(R Z612 u80 80),(R u109 Z2314 109),(R (R Z4863 u36 36) u100 100),(R Z612 u80 80)⟩,⟨(R u56 Z1210 56),Z2734,Z5217,(R u56 Z1210 56)⟩,⟨(R (R u93 Z1499 93) u125 125),(R u127 Z3293 127),Z5526,(R (R u93 Z1499 93) u125 125)⟩⟩,⟨⟨(R Z351 u103 103),Z2160,Z3881,(R Z351 u103 103)⟩,⟨(R u16 Z786 16),(R u45 (R u14 Z2339 14) 45),(R (R Z4937 u20 20) u84 84),(R u16 Z786 16)⟩,⟨(R u93 Z1287 93),(R (R Z2836 u103 103) u120 120),(R (R Z5334 u20 20) u84 84),(R u93 Z1287 93)⟩,⟨(R u93 Z1533 93),Z3455,Z5592,(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1643,Z3589,Z5674⟩,⟨Z475,Z2237,(R (R Z4785 u20 20) u84 84),Z475⟩,⟨(R u93 Z1070 93),Z2472,(R (R Z4981 u36 36) u100 100),(R u93 Z1070 93)⟩,⟨Z1406,(R Z2995 u124 124),Z5420,Z1406⟩⟩,⟨⟨(R u65 Z232 65),Z1953,Z3708,(R (R Z5772 u36 36) u100 100)⟩,⟨Z551,(R (R Z2292 u100 100) u124 124),Z4836,Z551⟩,⟨Z1145,(R u113 Z2555 113),Z5022,Z1145⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z3182 u64 64),Z5475,(R (R Z1464 u84 84) u124 124)⟩⟩,⟨⟨Z300,(R u56 Z2050 56),Z3829,(R Z7030 u64 64)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2321 109),Z4887,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u56 Z1217 56),Z2754,Z5242,(R u56 Z1217 56)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z3316 u120 120) u124 124),Z5535,(R u29 (R u14 Z1503 14) 29)⟩⟩,⟨⟨(R u16 Z371 16),Z2176,Z4737,(R u16 Z371 16)⟩,⟨(R u16 (R u14 Z791 14) 16),(R u109 Z2360 109),(R (R (R (R Z4942 u20 20) u36 36) u84 84) u100 100),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1315,(R (R u56 Z2864 56) u64 64),(R (R Z5345 u20 20) u84 84),Z1315⟩,⟨(R u29 Z1555 29),Z3527,(R (R Z5615 u36 36) u100 100),(R u29 Z1555 29)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1655 u80 80),Z3615,Z5696⟩,⟨Z495,(R u60 Z2245 60),(R (R (R (R Z4789 u20 20) u36 36) u84 84) u100 100),Z495⟩,⟨(R Z1091 u81 81),(R Z2485 u80 80),Z4993,(R Z1091 u81 81)⟩,⟨Z1414,(R u60 Z3009 60),Z5425,Z1414⟩⟩,⟨⟨(R u14 Z261 14),Z1976,Z3721,Z5805⟩,⟨Z560,(R u45 Z2300 45),Z4847,Z560⟩,⟨Z1172,(R u113 Z2614 113),Z5042,Z1172⟩,⟨(R u29 Z1477 29),(R Z3206 u125 125),(R (R Z5511 u36 36) u100 100),(R u29 Z1477 29)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z2081 u100 100) u103 103) u120 120),Z3861,(R Z7681 u64 64)⟩,⟨(R Z771 u80 80),(R u45 Z2331 45),Z4924,(R Z771 u80 80)⟩,⟨Z1235,(R Z2781 u120 120),Z5279,Z1235⟩,⟨(R u29 Z1507 29),Z3337,(R (R Z5545 u36 36) u100 100),(R u29 Z1507 29)⟩⟩,⟨⟨Z385,Z2186,(R (R Z4741 u36 36) u100 100),Z385⟩,⟨(R u16 Z802 16),(R u45 Z2383 45),Z4955,(R u16 Z802 16)⟩,⟨Z1335,(R u113 Z2934 113),(R (R Z5358 u20 20) u84 84),Z1335⟩,⟨(R u93 Z1580 93),Z3536,Z5632,(R u93 Z1580 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1712,Z3672,(R (R Z5712 u36 36) u100 100)⟩,⟨Z505,(R u60 Z2254 60),Z4804,Z505⟩,⟨Z1117,(R u113 Z2507 113),Z5006,Z1117⟩,⟨(R u60 Z1426 60),(R u127 Z3044 127),Z5441,(R u60 Z1426 60)⟩⟩,⟨⟨Z276,Z2030,Z3739,Z6867⟩,⟨Z594,(R u45 Z2307 45),Z4854,Z594⟩,⟨Z1195,(R u113 Z2713 113),(R (R Z5202 u20 20) u84 84),Z1195⟩,⟨(R u93 Z1486 93),(R u127 (R Z3258 u125 125) 127),Z5519,(R u93 Z1486 93)⟩⟩,⟨⟨Z340,(R u109 Z2116 109),Z3876,Z7800⟩,⟨(R u16 (R u14 Z778 14) 16),(R u45 Z2335 45),Z4930,(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z2786 u120 120),(R (R (R (R Z5317 u20 20) u36 36) u84 84) u100 100),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u93 Z1527 93),Z3393,Z5557,(R u93 Z1527 93)⟩⟩,⟨⟨(R Z400 u80 80),Z2191,Z4749,(R Z400 u80 80)⟩,⟨(R (R Z931 u81 81) u84 84),(R u127 (R u109 Z2411 109) 127),Z4960,(R (R Z931 u81 81) u84 84)⟩,⟨Z1357,(R u60 Z2959 60),(R (R (R (R Z5373 u20 20) u36 36) u84 84) u100 100),Z1357⟩,⟨(R u93 Z1590 93),Z3542,(R (R Z5653 u36 36) u100 100),(R u93 Z1590 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u93 Z1595 93) 127),Z3574,(R (R Z5666 u36 36) u100 100)⟩,⟨(R u65 Z452 65),Z2222,Z4779,(R u65 Z452 65)⟩,⟨(R Z988 u81 81),Z2435,Z4972,(R Z988 u81 81)⟩,⟨Z1389,Z2991,(R (R Z5403 u20 20) u84 84),Z1389⟩⟩,⟨⟨Z172,(R u109 Z1906 109),Z3684,Z5741⟩,⟨Z544,Z2275,Z4827,Z544⟩,⟨Z1142,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5015 u36 36) u100 100),Z1142⟩,⟨Z1451,Z3158,Z5457,Z1451⟩⟩,⟨⟨(R Z295 u78 78),(R u56 (R u39 Z2040 39) 56),Z3763,Z7011⟩,⟨(R Z617 u80 80),(R u109 Z2315 109),(R (R Z4866 u36 36) u100 100),(R Z617 u80 80)⟩,⟨(R u56 Z1211 56),(R u56 Z2748 56),Z5229,(R u56 Z1211 56)⟩,⟨Z1500,(R u127 Z3294 127),Z5530,Z1500⟩⟩,⟨⟨(R Z352 u103 103),Z2162,Z4734,(R Z352 u103 103)⟩,⟨(R u16 (R u14 Z788 14) 16),(R u109 Z2356 109),(R (R Z4938 u20 20) u84 84),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1304 u81 81),(R u56 (R u52 Z2841 52) 56),(R (R Z5335 u20 20) u84 84),(R Z1304 u81 81)⟩,⟨(R u93 Z1535 93),Z3456,Z5596,(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1645,Z3591,Z5678⟩,⟨(R u14 Z478 14),Z2238,(R (R Z4786 u20 20) u84 84),(R u14 Z478 14)⟩,⟨(R u93 Z1076 93),Z2478,Z4982,(R u93 Z1076 93)⟩,⟨Z1407,(R Z2996 u124 124),(R (R Z5421 u36 36) u100 100),Z1407⟩⟩,⟨⟨(R u65 Z233 65),Z1972,Z3710,(R (R Z5777 u36 36) u100 100)⟩,⟨Z555,(R u45 Z2297 45),Z4838,Z555⟩,⟨Z1146,(R u113 Z2556 113),Z5023,Z1146⟩,⟨(R u29 Z1468 29),Z3183,Z5488,(R u29 Z1468 29)⟩⟩,⟨⟨Z308,Z2071,Z3830,(R Z7171 u64 64)⟩,⟨(R u16 (R u14 Z682 14) 16),(R u109 Z2322 109),(R (R Z4921 u20 20) u84 84),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u56 Z1221 56),Z2769,Z5245,(R u56 Z1221 56)⟩,⟨(R u29 Z1504 29),Z3331,Z5536,(R u29 Z1504 29)⟩⟩,⟨⟨Z376,Z2177,Z4738,Z376⟩,⟨(R u16 (R u14 Z792 14) 16),(R u109 Z2361 109),(R (R Z4947 u20 20) u84 84),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1321,(R u113 Z2921 113),(R (R Z5347 u20 20) u84 84),Z1321⟩,⟨(R u29 Z1564 29),Z3528,Z5618,(R u29 Z1564 29)⟩⟩⟩,⟨⟨⟨Z87,(R Z1656 u80 80),Z3617,(R (R Z5708 u36 36) u100 100)⟩,⟨Z499,Z2246,(R (R Z4793 u20 20) u84 84),Z499⟩,⟨Z1095,(R Z2486 u80 80),Z5000,Z1095⟩,⟨(R u60 Z1417 60),(R u127 Z3037 127),Z5429,(R u60 Z1417 60)⟩⟩,⟨⟨(R u14 Z262 14),(R u39 Z1989 39),Z3722,Z5841⟩,⟨Z562,(R u45 Z2302 45),(R (R Z4849 u36 36) u100 100),Z562⟩,⟨Z1177,(R u113 Z2615 113),Z5045,Z1177⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z3207 u125 125),Z5512,(R u29 (R Z1483 u13 13) 29)⟩⟩,⟨⟨Z328,Z2083,Z3873,(R Z7686 u64 64)⟩,⟨(R Z772 u80 80),(R u45 Z2332 45),Z4926,(R Z772 u80 80)⟩,⟨Z1241,(R Z2782 u120 120),Z5298,Z1241⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3339,(R (R Z5549 u36 36) u100 100),(R u29 (R u14 Z1508 14) 29)⟩⟩,⟨⟨Z386,Z2187,Z4742,Z386⟩,⟨Z883,(R u45 (R u39 Z2384 39) 45),(R (R Z4956 u36 36) u100 100),Z883⟩,⟨Z1337,(R u113 Z2939 113),(R (R (R (R Z5363 u20 20) u36 36) u84 84) u100 100),Z1337⟩,⟨(R u93 Z1581 93),Z3538,Z5638,(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1756,Z3675,(R (R Z5715 u36 36) u100 100)⟩,⟨(R Z507 u78 78),(R u60 Z2258 60),Z4806,(R Z507 u78 78)⟩,⟨Z1119,(R u113 Z2508 113),Z5007,Z1119⟩,⟨(R u60 Z1432 60),(R Z3049 u124 124),Z5443,(R u60 Z1432 60)⟩⟩,⟨⟨Z277,(R u39 Z2032 39),Z3758,(R Z6877 u64 64)⟩,⟨Z595,(R u45 Z2309 45),Z4857,Z595⟩,⟨Z1198,(R u113 Z2714 113),(R (R Z5203 u20 20) u84 84),Z1198⟩,⟨(R u93 Z1487 93),(R u127 (R Z3260 u125 125) 127),Z5521,(R u93 Z1487 93)⟩⟩,⟨⟨Z343,(R Z2133 u97 97),Z3877,(R Z7826 u64 64)⟩,⟨(R u16 (R u14 Z779 14) 16),(R u45 (R u14 Z2336 14) 45),Z4931,(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 Z1255 29),Z2787,(R (R Z5321 u20 20) u84 84),(R u29 Z1255 29)⟩,⟨(R u93 Z1528 93),Z3451,Z5566,(R u93 Z1528 93)⟩⟩,⟨⟨(R Z405 u80 80),Z2212,(R (R Z4768 u20 20) u84 84),(R Z405 u80 80)⟩,⟨(R (R Z932 u81 81) u84 84),(R u109 Z2412 109),Z4964,(R (R Z932 u81 81) u84 84)⟩,⟨Z1358,(R u60 Z2962 60),(R (R (R (R Z5375 u20 20) u36 36) u84 84) u100 100),Z1358⟩,⟨(R u93 Z1591 93),Z3543,Z5654,(R u93 Z1591 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12719 ok12719)
