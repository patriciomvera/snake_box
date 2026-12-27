import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 139646433034268) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 9150539936938691559502) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 11141382182) (lf 909419) (lf 909419))) (node (node (lf 2885787659) (lf 107212987498526) (lf 2885787659) (lf 2885787659)) (node (lf 7449485351) (lf 8265060166213724373022) (lf 7449485351) (lf 7449485351)) (node (lf 680007) (lf 122608297689144) (lf 680007) (lf 680007)) (node (lf 9298276040563618513076) (lf 7674638258362913259556) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14027202697) (lf 954870336271843392) (lf 14027202697) (lf 14027202697)) (node (lf 16510337202) (lf 9372080988917983051816) (lf 16510337202) (lf 16510337202)) (node (lf 16980353237) (lf 130851011411976) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544365527102) (lf 8707664936990316838954) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999903581552459918) (lf 1144037463741677664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 9298113875234985246772) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 93468018163726) (lf 16040927463) (lf 16040927463)) (node (lf 3178809) (lf 104465550524466) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 352267) (lf 1117015860944044060) (lf 352267) (lf 352267)) (node (lf 100949364644900102929432590) (lf 9372081019704308629600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976881) (lf 11812470832) (lf 7449976881) (lf 7449976881))) (node (node (lf 42334217674757) (lf 1008898686447255592) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362477609) (lf 9372062969021915398174) (lf 4362477609) (lf 4362477609)) (node (lf 5973385289) (lf 14161576004) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 11006312484) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 123151745351715) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414197356559417370) (lf 918828887084433452) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1585320401457315920) (lf 6493992581253686394892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 114360618450986) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1008893184392282140) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 7822338327135587500096) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 103364831641620) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 15838576696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 7084324430306089467934) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 116011094409236) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 1540256) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1135001672419213347) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9150395800859894513704) (lf 1482805) (lf 1482805)) (node (lf 1007643) (lf 1062937482117349384) (lf 1007643) (lf 1007643)) (node (lf 8523849851) (lf 130852890460196) (lf 8523849851) (lf 8523849851))) (node (node (lf 14563942537) (lf 1135019269370642508) (lf 14563942537) (lf 14563942537)) (node (lf 8523358271) (lf 9298113870836938735660) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 6567833600744187363340) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 11811618864) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 864785690750451740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 9371954901322555981888) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 96766955749396) (lf 16846266603) (lf 16846266603)) (node (lf 3440973) (lf 1071986466303623276) (lf 3440973) (lf 3440973)))) (node (node (node (lf 891803995215036551) (lf 113262784528412) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915728511117) (lf 864777994706092062) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1004399485067329574) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 747687701855387684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11879440525) (lf 1116991674574110772) (lf 11879440525) (lf 11879440525)) (node (lf 99517816152213) (lf 1144006672785145896) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 846770197561163784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436585663037532) (lf 1044938478783889446) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 954862082686779444) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 8560172032700990390284) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 114361021104176) (lf 3195173) (lf 3195173))) (node (node (lf 57727649128487) (lf 1135006070465789980) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 1144037459110920264) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 129752305074196) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 130855037943876) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 1117004865827602460) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629901) (lf 9298167932724164952142) (lf 130306960629901) (lf 130306960629901)) (node (lf 909391) (lf 103365502828586) (lf 909391) (lf 909391))) (node (node (lf 11476770955) (lf 1008895937332641822) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 7822347315643144585246) (lf 2886000655) (lf 2886000655)) (node (lf 581655) (lf 1826872) (lf 581655) (lf 581655)) (node (lf 9298276040562678857908) (lf 96768029491236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 936845489046913160) (lf 1116998271643877440) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 35737953542185) (lf 8264952087519248678956) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 8707529812508821061644) (lf 778319) (lf 778319)) (node (lf 140204578889919) (lf 855787294702420010) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12953329823) (lf 1144050653250650179) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 9371954894725486215220) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 103363622928398) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 134152364916786) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 128654404575394) (lf 1144050653250650140) (lf 128654404575394) (lf 128654404575394)) (node (lf 131405666967695) (lf 122604673761288) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726417) (lf 104464342564920) (lf 7315726417) (lf 7315726417))) (node (node (lf 9887797121270128132100) (lf 1134999476013858856) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477613) (lf 774711499716657192) (lf 4362477613) (lf 4362477613)) (node (lf 8120901705) (lf 15839420524) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 1044938478649671716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14295408787) (lf 136352529055816) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472877) (lf 1116987273641525292) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714698912) (lf 7231862344203410636812) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 9003074050948594499626) (lf 3514795) (lf 3514795))) (node (node (lf 55528357404677) (lf 774711497837576220) (lf 55528357404677) (lf 55528357404677)) (node (lf 6912860231) (lf 9371864829330008408128) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 738671706507608084) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 12752224318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8264916051025648255006) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 1826976) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1044949473497514064) (lf 2007157) (lf 2007157))) (node (node (lf 43432789794823) (lf 1144008874291871788) (lf 43432789794823) (lf 43432789794823)) (node (lf 29140480991253) (lf 7527136365566029725736) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 846766899026231304) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 93469628776486) (lf 1007731) (lf 1007731))) (node (node (lf 14496727176) (lf 1144026468625399884) (lf 14496727176) (lf 14496727176)) (node (lf 8523341855) (lf 9371954890327439704108) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8707655913298387664908) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 1044938479454978096) (lf 3391773) (lf 3391773))) (node (node (lf 10847144904496058220550) (lf 954857684640038940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 927853678659469384) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 9002812830075578630164) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 7674728344649111994430) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205152082650513412) (lf 123151745048604) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 8265006123018195828766) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 14161362986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 8781397866791225835556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026924169) (lf 1144021519816441908) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460773) (lf 9298077839840896450600) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 1044909887320424456) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 114360350015526) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279072873654419468) (lf 1144030866671910996) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691421857) (lf 7822338320538517733428) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 8781713125362212110384) (lf 3162407) (lf 3162407))) (node (node (lf 31339370061861) (lf 927847081589604380) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551661581) (lf 7822347340931912024140) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 792723705108496420) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408225) (lf 127557308317776) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 1008919572671741980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132620) (lf 9150593983432754987092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983758) (lf 1044928582776586282) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476885643) (lf 774711497837576227) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 8265096195010743402526) (lf 7449403407) (lf 7449403407)) (node (lf 1777863) (lf 130856850522222) (lf 1777863) (lf 1777863)) (node (lf 17114800375) (lf 9002812838871671652388) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 1405158271937314856) (lf 864785691287486508) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827023) (lf 765699906978791436) (lf 1827023) (lf 1827023)) (node (lf 1148555359906676926) (lf 1062952877561839658) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1843361) (lf 756691601501437980) (lf 1843361) (lf 1843361)) (node (lf 97926681115943859833552900) (lf 918839882200711232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1062952875682791438) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 127555966140472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7084306415907579953182) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 950349690724188172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260479568) (lf 134151156957240) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988683) (lf 864785690951942188) (lf 11610988683) (lf 11610988683)) (node (lf 12953460909) (lf 8264916056523206393896) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 720652915320127496) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 12617809956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295670933) (lf 927853686511222860) (lf 14295670933) (lf 14295670933)) (node (lf 138551351550124) (lf 9150503889449974857772) (lf 138551351550124) (lf 138551351550124)) (node (lf 106994141370981130044981282) (lf 846767998806310924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 801737494453698608) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 918826688060915740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 9298086860234290741312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542568) (lf 6494019607249497178132) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424585) (lf 13154877508) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006706695) (lf 105557411520540) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059301) (lf 7084360459103108497438) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 122606552809508) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867093) (lf 1071984265401319528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671480967) (lf 864790088998453300) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 9150449844055423057960) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 8781388844198808289288) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 8560081975002093977638) (lf 16980599019) (lf 16980599019))) (node (node (lf 237595) (lf 1008919579315667022) (lf 237595) (lf 237595)) (node (lf 140200686117023) (lf 864790089333997620) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 1044912086343680012) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 12617908272) (lf 3522845) (lf 3522845))) (node (node (lf 1035920284480454790) (lf 1144008871808172060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 954876376337989704) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1098959680723943444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 114361960628286) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11342520455) (lf 136350381572124) (lf 11342520455) (lf 11342520455)) (node (lf 8707655931444491223180) (lf 918821190503039006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 122608164405296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 765702100364902436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805682313) (lf 107215269199936) (lf 10805682313) (lf 10805682313)) (node (lf 1098981675319574692) (lf 9371873823335123632168) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 936852085713534984) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 846773498377797674) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399822) (lf 1117015865977405536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304816) (lf 9371864822732938641460) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 134149814779916) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 134152230699056) (lf 3457327) (lf 3457327))) (node (node (lf 57728185999397) (lf 1135012667535654940) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 9371900864724097204300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1062939682751217700) (lf 139104127393965) (lf 139104127393965)) (node (lf 3514795) (lf 130855843250256) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957384) (lf 1008922871206674460) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535523139599) (lf 9372062998708729348180) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654017630414) (lf 103365905481776) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 24740957888523) (lf 864783498371137576) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 9150593953745941037086) (lf 1450033) (lf 1450033)) (node (lf 2023623) (lf 1827004) (lf 2023623) (lf 2023623)) (node (lf 2023667) (lf 1044925280483213348) (lf 2023667) (lf 2023667))) (node (node (lf 945853788618653843) (lf 1144021520621748288) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1414164371210584090) (lf 8265006130714777223212) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 12986944728738600517712) (lf 1044923083876270092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 8560145027595900534826) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 86866250678300) (lf 319523) (lf 319523)) (node (lf 954875284410613892) (lf 1116998268757803072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274569) (lf 114358739402766) (lf 7047274569) (lf 7047274569)) (node (lf 3440961) (lf 1044939574134423608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 9150341752166807830558) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 122608164110348) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385142991847472) (lf 127555966599272) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 13758472325) (lf 954870334929666092) (lf 13758472325) (lf 13758472325)) (node (lf 11289920812058490978322) (lf 7084360464600666636328) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007709) (lf 78074452492296) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 9003056033251550101540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080563207) (lf 1008918473160097859) (lf 2080563207) (lf 2080563207)) (node (lf 532543) (lf 9150512896649229615148) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 765688906225369100) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 103365904629808) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 1116985074618007580) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 6567833605142233874452) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 13960183888) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 10939334684) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 8264952079822667284510) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 1044957720103157796) (lf 1745107) (lf 1745107)) (node (lf 68727329300565) (lf 15839002732) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 113810124955783) (lf 1008905279020367907) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716796102272647188) (lf 927833887450136616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728667) (lf 8560036922513145774088) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 1044926379994841126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86871821664394) (lf 1144027568137027662) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356228145) (lf 8265006135112823734324) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 936852085981970444) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 107763951239216) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 927840484519739420) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 1135023662652096584) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 12617678868) (lf 7315693613) (lf 7315693613)) (node (lf 3473749) (lf 8707800059272789360708) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11342520453) (lf 139648916504604) (lf 11342520453) (lf 11342520453)) (node (lf 3288686631) (lf 1116979577060130846) (lf 3288686631) (lf 3288686631)) (node (lf 729171) (lf 1044957720908464176) (lf 729171) (lf 729171)) (node (lf 139104664461493) (lf 93469494558756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14027071629) (lf 927847087293972544) (lf 14027071629) (lf 14027071629)) (node (lf 12819259559) (lf 9298167911833444024360) (lf 12819259559) (lf 12819259559)) (node (lf 15101305045) (lf 8560145008904202862600) (lf 15101305045) (lf 15101305045)) (node (lf 1139544861982818492) (lf 8707655929791062081578) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 9298086853637220974644) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 855787295239290930) (lf 3277107) (lf 3277107))) (node (node (lf 57727649128457) (lf 116553870278684) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 9298276018015710412876) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 91270202982438) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342691) (lf 134155988795496) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 97318121824393) (lf 927853678659469340) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960629957) (lf 9298113889528636407886) (lf 130306960629957) (lf 130306960629957)) (node (lf 909415) (lf 792727003643379754) (lf 909415) (lf 909415))) (node (node (lf 5033271307) (lf 927848736225869854) (lf 5033271307) (lf 5033271307)) (node (lf 4228259855) (lf 9150503881753393463326) (lf 4228259855) (lf 4228259855)) (node (lf 679959) (lf 127558314950712) (lf 679959) (lf 679959)) (node (lf 9298276040563618382004) (lf 8560081973902582349860) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14027202721) (lf 1008911880586788928) (lf 14027202721) (lf 14027202721)) (node (lf 16510238886) (lf 7084360466799689891884) (lf 16510238886) (lf 16510238886)) (node (lf 16980353229) (lf 846754804666581004) (lf 16980353229) (lf 16980353229)) (node (lf 14093884494345342271550) (lf 97867943788586) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1319071) (lf 1135043458626453624) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 9371900851529957670964) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 846773496498749454) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 9003056040948131495986) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 876587) (lf 1135030259721961500) (lf 876587) (lf 876587)) (node (lf 100949364644899552838074382) (lf 9372081032898448162936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449944145) (lf 103366039699506) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217805837) (lf 1008898681950724136) (lf 42334217805837) (lf 42334217805837)) (node (lf 401449) (lf 9372080983420424912926) (lf 401449) (lf 401449)) (node (lf 8120901717) (lf 13959323728) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 855787294299766820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 123151745351747) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532353863706) (lf 927836086473392172) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1013431976714764496) (lf 6567779557548658819084) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3318163) (lf 8781695107665167712298) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1116979577059786780) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 8265060184905422045248) (lf 5302198343) (lf 5302198343)) (node (lf 7047028777) (lf 10738630676) (lf 7047028777) (lf 7047028777)) (node (lf 3195205) (lf 16375513144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 774706002158518302) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223439) (lf 14161182740) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 12751994942) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080497675) (lf 1135001675037114412) (lf 2080497675) (lf 2080497675)) (node (lf 31339638579237) (lf 9297969753449839362088) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608356753915930) (lf 6125057697579801018376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615723) (lf 134151425392676) (lf 8389615723) (lf 8389615723))) (node (node (lf 10738630792) (lf 1144026463994478627) (lf 10738630792) (lf 10738630792)) (node (lf 69823350956063) (lf 9371900847131911159852) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 792710503989641228) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 855787295105073200) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 94562832187420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 9298276011418640646208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 801722101290909716) (lf 15906726091) (lf 15906726091)) (node (lf 3457357) (lf 15839232108) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 116553869975580) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 7527136360068471586846) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135043605) (lf 122606687027238) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 846768000416923684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14026924173) (lf 1116999922052169780) (lf 14026924173) (lf 14026924173)) (node (lf 134702322573477) (lf 7822338313941447966760) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 846773496096096264) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1071960076548161574) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654468628) (lf 1117009268907638868) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 1008905279020531764) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8707908134668730171440) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174537) (lf 1144013269854748700) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 1135043453861691464) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824868412175078228012) (lf 134150351650836) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490139) (lf 134153572876356) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 1135019264605519900) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 9371954909019137376334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 855777398426681386) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 1008893184392585246) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 8265069173412979130398) (lf 7449436199) (lf 7449436199)) (node (lf 974871) (lf 116011228954686) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 801730897383931940) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254889100) (lf 1116998268757762112) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 66524816023605) (lf 9150395803058917769260) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 81373255860236) (lf 1040479) (lf 1040479)) (node (lf 140204578824383) (lf 882808892466692138) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15100813471) (lf 1144050657881211000) (lf 15100813471) (lf 15100813471)) (node (lf 46734143692805) (lf 9298276004821570879540) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911047) (lf 855787292823371790) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 104466221613112) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1144052852273938460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 116011094310920) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726385) (lf 107762877497400) (lf 7315726385) (lf 7315726385))) (node (node (lf 9887797121271134789642) (lf 1135014319756378152) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4362477609) (lf 7527046293573482151976) (lf 4362477609) (lf 4362477609)) (node (lf 15101272277) (lf 15973736558) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 1062952877159186468) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117110136283283) (lf 138549404860488) (lf 117110136283283) (lf 117110136283283)) (node (lf 139100905971885) (lf 1135001672419442732) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976446263456) (lf 8560027917512914272268) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 129753781469226) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 810740295393411100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 7822347334334842257472) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 846766899831537684) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 936856487249707076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 92369915805724) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 9150359766565317345310) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 1004393987374891044) (lf 6510223433) (lf 6510223433)) (node (lf 66528306159701) (lf 1062963872007028816) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301854223) (lf 1144021519279570988) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412517) (lf 7600923341861002149928) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 7010501413119470108680) (lf 2056413) (lf 2056413)) (node (lf 1007723) (lf 792724797640802342) (lf 1007723) (lf 1007723))) (node (node (lf 14496825480) (lf 954876383787122766) (lf 14496825480) (lf 14496825480)) (node (lf 8523341855) (lf 9298276000423524368428) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 96766418878476) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 1062952877964492848) (lf 3440925) (lf 3440925))) (node (node (lf 11342766215) (lf 1008900880973791260) (lf 11342766215) (lf 11342766215)) (node (lf 7181295691) (lf 954875276826345544) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 97866467393556) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 8707746012778725933118) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1188989886728839174) (lf 123156241842204) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 130303739076749) (lf 9150449838557864919070) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206597) (lf 14966669354) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 91270471270436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11879587983) (lf 105557948629027) (lf 11879587983) (lf 11879587983)) (node (lf 134702859460757) (lf 9371864816135868874792) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321693) (lf 1071931485487300616) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 129753513033766) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 1117015860944044067) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8265060178308352278580) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 9003074054247129382960) (lf 3391789) (lf 3391789))) (node (node (lf 26940786647049) (lf 954868679756480540) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 8265096220299510841420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 90170691354660) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440993) (lf 8781713142954398154832) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 1117005965339246620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663206) (lf 1062942981286101034) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567661961254) (lf 9150539910550412492830) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 2023641) (lf 134154580099188) (lf 2023641) (lf 2023641)) (node (lf 16712130791) (lf 97867541135396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1135012667535679552) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695604) (lf 7527136367765052981292) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2089183) (lf 792721504743063564) (lf 2089183) (lf 2089183)) (node (lf 1148553160883421374) (lf 1071960076816597034) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15101075617) (lf 774706000279355420) (lf 15101075617) (lf 15101075617)) (node (lf 125908377247941) (lf 927847081589669952) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 1071960074937548814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 130854501072952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 756691603649003550) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 1004392886252634124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260479536) (lf 1310776) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758472331) (lf 878307491996762156) (lf 13758472331) (lf 13758472331)) (node (lf 12953460905) (lf 9150359772062875484200) (lf 12953460905) (lf 12953460905)) (node (lf 1843417) (lf 846753704886501384) (lf 1843417) (lf 1843417)) (node (lf 1121531563521933528) (lf 8560145024297365651492) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136283269) (lf 954875282128011340) (lf 117110136283269) (lf 117110136283269)) (node (lf 138551150149804) (lf 9298077842039919706156) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 846774598292095024) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 927833887449874460) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 9371873836529263165504) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425576) (lf 846770198366470164) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457353) (lf 1044949475376562256) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617319431) (lf 105564055535644) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 810734799177547806) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 116011094540324) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867061) (lf 1099005863165591656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 878307492533633076) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 9298023796645367906344) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 90169080578056) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 96768163708966) (lf 17114816755) (lf 17114816755))) (node (node (lf 253979) (lf 1117005970372755534) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 7527136372163099492404) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1062926485121597452) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 8560145030894435418160) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 864790088797028380) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1008919572671742024) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9932570644) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 9003056047545201262654) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11342520455) (lf 136352529055772) (lf 11342520455) (lf 11342520455)) (node (lf 8707709976289488486540) (lf 927828389891997726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 950367285326413872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205941) (lf 846770199440212004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11879424137) (lf 918839888039215168) (lf 11879424137) (lf 11879424137)) (node (lf 1098981675319574676) (lf 8265096200508301541416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369933) (lf 1044938476770623496) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 7010555475006696325162) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960982613777367054) (lf 1135030259721961507) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304800) (lf 7822347327737772490804) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676901) (lf 765699907113009166) (lf 15906676901) (lf 15906676901)) (node (lf 3522863) (lf 1062947375842525234) (lf 3522863) (lf 3522863))) (node (node (lf 57727112224777) (lf 1144019866924613660) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 9150593979034708475980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 11007164452) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3539297) (lf 8781713156148537688168) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 1044931881915941000) (lf 1117009263874179100) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465414) (lf 9372081013107238862932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 882802294725836848) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 42333143932939) (lf 878307491728326696) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288703017) (lf 9298167906335885885470) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568621060294) (lf 1044957721847988286) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114783975) (lf 1062939679261130788) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 112163272884296) (lf 1220629) (lf 1220629)) (node (lf 1414197357364789290) (lf 9150449846254446313516) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 104465013653546) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 918821190502694940) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 1135012667535720512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 129751902421006) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 12751192120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 9297915704756752678942) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 1098994316951322636) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657384043480219696) (lf 129754989854828) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13758734477) (lf 1008900885470511148) (lf 13758734477) (lf 13758734477)) (node (lf 12148170899) (lf 810740296735686696) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 765699906710355976) (lf 761883) (lf 761883)) (node (lf 136905708339416) (lf 127554355527716) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805747849) (lf 1008918479804039244) (lf 10805747849) (lf 10805747849)) (node (lf 4362592287) (lf 9298086849239174463532) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 846770197829599244) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 936845484885475376) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 1134999473395925020) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 9371900858127027437632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 792714902036152340) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 1062977068025610344) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 13086818332) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 9150395795362336374814) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 1062965521542905892) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 15973220462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394254614662) (lf 1008905283517022260) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995749) (lf 954855485617012776) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056395) (lf 8781397851398063046664) (lf 2056395) (lf 2056395)) (node (lf 1711436586065756268) (lf 1071947978161717286) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15944730714125) (lf 1008922871206674467) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047669808) (lf 9150449850652492824628) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1044938477039058956) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 8560226095687728234544) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 954862082686615580) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1144030862041055304) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 107762072190996) (lf 8389501005) (lf 8389501005)) (node (lf 3490133) (lf 114362363281476) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384585) (lf 139651063988252) (lf 1384585) (lf 1384585)) (node (lf 3288686607) (lf 1134993975838048286) (lf 3288686607) (lf 3288686607)) (node (lf 729159) (lf 14966718512) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 6567833613938326896676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14027202701) (lf 927847081589628992) (lf 14027202701) (lf 14027202701)) (node (lf 16577454259) (lf 9371954888128416448552) (lf 16577454259) (lf 16577454259)) (node (lf 15101305037) (lf 104462731952136) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 9002803834970951778346) (lf 2089087) (lf 2089087))) (node (node (lf 999887088878043278) (lf 1144037459110920227) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 565315) (lf 9371873829932193398836) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 846767998940528654) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309875) (lf 1071960077353467954) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999369) (lf 123151745351708) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 9372062994310682837068) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 103365234393126) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391845) (lf 130857722298476) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 954875276826345500) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 801734202898137130) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 7449485327) (lf 9298077834343338311710) (lf 7449485327) (lf 7449485327)) (node (lf 778263) (lf 129757338239032) (lf 778263) (lf 778263)) (node (lf 9150688575524852891828) (lf 8707655926492527198244) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 792721504878035080) (lf 1008913531800387648) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16510337190) (lf 810742495758942252) (lf 16510337190) (lf 16510337190)) (node (lf 1135030266232471756) (lf 6272559594774731063308) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 115457101795695841518534718) (lf 1062942977796014122) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953329823) (lf 1144050653250650147) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 9150593965840568942644) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 96766553096206) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 127555295051826) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 129204227498123) (lf 1144037459110920220) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967755) (lf 1004392885984198664) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449944113) (lf 11946688562) (lf 7449944113) (lf 7449944113))) (node (node (lf 9887652997285959254020) (lf 1008913530189774888) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 532529) (lf 6641602578033813061672) (lf 532529) (lf 532529)) (node (lf 6510288969) (lf 14966980688) (lf 6510288969) (lf 6510288969)) (node (lf 66528305946681) (lf 882808892064038948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981059645083369476) (lf 123158389325896) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557138605) (lf 954857684640268332) (lf 106115557138605) (lf 106115557138605)) (node (lf 8302034753247350751392) (lf 738667308461096972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326211) (lf 9003056036550084984874) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1134993975837704220) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 9150503900445091135552) (lf 6912811079) (lf 6912811079)) (node (lf 66527500509225) (lf 6493992585651732906004) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 1071961177536184382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 12617777247) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 1062957274937262148) (lf 16846315699) (lf 16846315699))) (node (node (lf 43432789794827) (lf 1135001672419401772) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 9371756729744811786280) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 6493992579054663139336) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 846770199574429734) (lf 1024123) (lf 1024123))) (node (node (lf 118757994430600) (lf 1144026466477916236) (lf 118757994430600) (lf 118757994430600)) (node (lf 516127) (lf 9150593961442522431532) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 846773496364531724) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 882808892869345328) (lf 3326229) (lf 3326229))) (node (node (lf 8412526040113556504708) (lf 918828887084204060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9372062987713613070400) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 846774596413046804) (lf 15906726059) (lf 15906726059)) (node (lf 3490125) (lf 15973449838) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188972292462395396) (lf 116559171977244) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 7600923336363444011038) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 14966636582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320629) (lf 7674593222366639472676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805698697) (lf 1135014320561684532) (lf 10805698697) (lf 10805698697)) (node (lf 134702322573461) (lf 8265060171711282511912) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 8560081958509419560968) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245757) (lf 12617826342) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1279072873654468620) (lf 1135023665269669972) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926222979120) (lf 1135006070465953844) (lf 175926222979120) (lf 175926222979120)) (node (lf 107598678076773038304034852) (lf 8560226075896518934540) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309861) (lf 8781695110963702595632) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999399) (lf 105557948629020) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1144050653250650184) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 747687708834709540) (lf 139104127639757) (lf 139104127639757)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 1144026463994478620) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 9298276019115222040654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 882798996190953514) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403045515) (lf 1008913529518686238) (lf 10403045515) (lf 10403045515)) (node (lf 4228210703) (lf 9150512888952648220702) (lf 4228210703) (lf 4228210703)) (node (lf 1777875) (lf 116011631607876) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 846774597486788644) (lf 8523817079) (lf 8523817079))) (node (node (lf 936845490254889096) (lf 1116999922857476160) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 66524279119913) (lf 9297969755648862617644) (lf 66524279119913) (lf 66524279119913)) (node (lf 778271) (lf 738678309214519308) (lf 778271) (lf 778271)) (node (lf 1148555360443678942) (lf 936852087995236394) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123708011454623) (lf 1144052854756982908) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 9372062981116543303732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 882808890587643918) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 107764756545592) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 6346436652957855711262) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1044957718224109576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315529777) (lf 127554087092280) (lf 7315529777) (lf 7315529777))) (node (node (lf 81000834017453136196747268) (lf 864785690750451747) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106114751766697) (lf 7600833269868454576168) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711885013) (lf 16376291444) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 1071960076413943844) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12147925125) (lf 138551552344136) (lf 12147925125) (lf 12147925125)) (node (lf 105565801316524) (lf 1144008871808401452) (lf 105565801316524) (lf 105565801316524)) (node (lf 843877) (lf 8707601870102859120652) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 130853293113386) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044227608610) (lf 864783491727163420) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 8265069192104676802624) (lf 13893165191) (lf 13893165191)) (node (lf 136355080093924) (lf 9002749779680795328532) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375433) (lf 1044942878306795588) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221798021) (lf 98966985670684) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9297933719155262193694) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329415253) (lf 13959954512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671480971) (lf 864790088797028387) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412501) (lf 7822284270745919422504) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 7231862342004387381256) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 846773498109362214) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 1008919572671741987) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 9372062976718496792620) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 8707664920497642422284) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 1071960077219250224) (lf 3473693) (lf 3473693))) (node (node (lf 15503532199) (lf 1116987273641295900) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 1008918473160097864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 103364025581588) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 107764890763326) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188989886728839172) (lf 123151745310748) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 6936768500368374268044) (lf 9298023791147809767454) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470204565) (lf 1004400585250062384) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 6494019616045590200356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14027071631) (lf 105564055601216) (lf 14027071631) (lf 14027071631)) (node (lf 134702322458773) (lf 7822347321140702724136) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 9127264264) (lf 6241820749) (lf 6241820749)) (node (lf 139104664395965) (lf 6567833617236861780010) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960965571011592206) (lf 1117015863829921888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557105825) (lf 9150503893848021368884) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 129751768203276) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 129754184122416) (lf 3457325) (lf 3457325))) (node (node (lf 57727649128485) (lf 1008911876090232860) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 9150539935839179931724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 103365100175396) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 9003074071839315427408) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 8560081976655523119240) (lf 1135020364117164060) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898083468) (lf 9371954912317672259668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877774) (lf 1098971778305130538) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7453250302387237781643) (lf 774711499381112872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567661961230) (lf 9298113863140357341214) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1728711) (lf 1540179) (lf 1728711) (lf 1728711)) (node (lf 2040055) (lf 103365099323428) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262892584) (lf 7600923344060025405484) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1826975) (lf 103364831576076) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 1098981674580869162) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075617) (lf 810734797835190300) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 954868679756546112) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1098981672701820942) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 134153036005432) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 7822176178857304195102) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 950357387305697292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577299093589848621104) (lf 104466222415934) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 112711552835723) (lf 94568939323436) (lf 112711552835723) (lf 112711552835723)) (node (lf 105564995944616) (lf 9297933724652820332584) (lf 105564995944616) (lf 105564995944616)) (node (lf 2040025) (lf 7231754255613330292744) (lf 2040025) (lf 2040025)) (node (lf 136905708437736) (lf 104464611000356) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898681516) (lf 9371864818334892130348) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8707664940288851722288) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 954855485616750620) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093864) (lf 8707628896098669903892) (lf 136355080093864) (lf 136355080093864)) (node (lf 3490121) (lf 1062963873886077008) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9597689991) (lf 105557613084700) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7527082316872943042590) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329751244) (lf 122608164306980) (lf 123159329751244) (lf 123159329751244)) (node (lf 66528306045013) (lf 15570567272) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892837519) (lf 927848737702264884) (lf 13892837519) (lf 13892837519)) (node (lf 64324987297813) (lf 9371810772940340330536) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 6494001586253917896712) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 103365233541158) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 1135020366734786638) (lf 10671579283) (lf 10671579283)) (node (lf 139650863194270) (lf 7600923348458071916596) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258181) (lf 9395699724) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 8781505959779352690736) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 98960878764060) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 1008922871206674504) (lf 15772278987) (lf 15772278987)) (node (lf 8389501035) (lf 855787293226024980) (lf 8389501035) (lf 8389501035)) (node (lf 3391829) (lf 130854635290686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122437) (lf 138549404860444) (lf 1122437) (lf 1122437)) (node (lf 8707709974640019669132) (lf 954849988058873886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1004410480854859824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641074869) (lf 8707628904894762926116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14026907785) (lf 918841539252813888) (lf 14026907785) (lf 14026907785)) (node (lf 1098977826827436180) (lf 9298113868637915480104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755165) (lf 1071960074534895624) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 7231916403891613597738) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572064459407374) (lf 1135030262339436640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624206496) (lf 8265069185507607035956) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 1044923084010487822) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 1098976173398360114) (lf 3162419) (lf 3162419))) (node (node (lf 31339370061833) (lf 112155286896668) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 765703206855852070) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162467) (lf 129757942218856) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1135023662652096540) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9298276029010826690656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976937) (lf 1044931881311469616) (lf 7449976937) (lf 7449976937))) (node (node (lf 24740957888517) (lf 107213658587176) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477613) (lf 9371954882630858309662) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 14966833214) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 1071946878650089508) (lf 2089207) (lf 2089207))) (node (node (lf 46731190509587) (lf 113262784528456) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414197357364789274) (lf 9298023798844391161900) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1585320401457348696) (lf 10738565132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 8560226092389193351210) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 927828389891653660) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 1144019866924679232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032805) (lf 765699907515662356) (lf 8121032805) (lf 8121032805)) (node (lf 3506497) (lf 13153894456) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 9371702681051725103134) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465229) (lf 14161117196) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 130854501482606) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 7822230227550390878248) (lf 16308936883) (lf 16308936883)) (node (lf 1007691) (lf 103364831543304) (lf 1007691) (lf 1007691)) (node (lf 136905574121688) (lf 9003074047650059616292) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14563942549) (lf 1117004870861127756) (lf 14563942549) (lf 14563942549)) (node (lf 8523358271) (lf 8265096202707324796972) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 8707628891700623392780) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1044931877552980016) (lf 3326221) (lf 3326221))) (node (node (lf 6641602578041397330052) (lf 1144006672784883740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 9150593972437638709312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 846773496901402644) (lf 7315742763) (lf 7315742763)) (node (lf 3375437) (lf 1071984267280367720) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 112161125400604) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 9297969747952281223198) (lf 97318390243469) (lf 97318390243469)) (node (lf 1990867) (lf 1062972118612672548) (lf 1990867) (lf 1990867)) (node (lf 112434528969722038816768052) (lf 16375873652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9597722761) (lf 1008905279020490804) (lf 9597722761) (lf 9597722761)) (node (lf 103915996995733) (lf 1008898681950765096) (lf 103915996995733) (lf 103915996995733)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756252) (lf 11140530214) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129237020685) (lf 1008922875703066708) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669808) (lf 9298023803242437673012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 1062952875548573708) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8707800048277673082928) (lf 3522847) (lf 3522847))) (node (node (lf 31339370061863) (lf 1008905279020367900) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921869) (lf 1117015860944044104) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 8707800032884510294036) (lf 8389500973) (lf 8389500973)) (node (lf 3539285) (lf 127556503011396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 7449485355) (lf 1144001175227007006) (lf 7449485355) (lf 7449485355)) (node (lf 974937) (lf 1062972119552196658) (lf 974937) (lf 974937)) (node (lf 134705544077493) (lf 792723698129174564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11879587977) (lf 927848738507571264) (lf 11879587977) (lf 11879587977)) (node (lf 16577355943) (lf 9298275998224501112872) (lf 16577355943) (lf 16577355943)) (node (lf 16980386013) (lf 127552476479496) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 96768432144426) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619609754) (lf 1144037461594194016) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 614467) (lf 8265096207105371308084) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 91268994875406) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 1098981675117740082) (lf 3326259) (lf 3326259))) (node (node (lf 97318121824421) (lf 136347495497756) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1044926383753330726) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3211625) (lf 134156257230956) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 1008918473160097820) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 9150593980134220103758) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040495) (lf 93469226237994) (lf 1040495) (lf 1040495))) (node (node (lf 10403029131) (lf 1008893184392323102) (lf 10403029131) (lf 10403029131)) (node (lf 4228210727) (lf 9371864810638310735902) (lf 4228210727) (lf 4228210727)) (node (lf 974919) (lf 1728568) (lf 974919) (lf 974919)) (node (lf 9298262528114529304756) (lf 9002803831672416895012) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 936836692953890952) (lf 1116998268757737507) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 135252682358950) (lf 7822230229749414133804) (lf 135252682358950) (lf 135252682358950)) (node (lf 794719) (lf 6493920523659648335884) (lf 794719) (lf 794719)) (node (lf 140204578889967) (lf 11408965674) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15100813471) (lf 1144050655733727352) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 9298167918430513791028) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 846774596010393614) (lf 15638257831) (lf 15638257831)) (node (lf 3309881) (lf 129754318340146) (lf 3309881) (lf 3309881)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 1135043453861691420) (lf 94569476931722) (lf 94569476931722)) (node (lf 131405666967751) (lf 1004399483054063624) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449747505) (lf 12617777208) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887797112474035109892) (lf 1116999921246863400) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3288703017) (lf 7084324435803647606824) (lf 3288703017) (lf 3288703017)) (node (lf 8120967257) (lf 15571083368) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 936852087592583204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147925139) (lf 136350381572168) (lf 12147925139) (lf 12147925139)) (node (lf 139101174472885) (lf 1008900880974020652) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714764448) (lf 846766899294666764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 127554758180906) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 1144001175226662940) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528711) (lf 9298077853035035983936) (lf 4899528711) (lf 4899528711)) (node (lf 108807751456828358694338600) (lf 6567779561946705330196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 1098982775300456510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 136352529055779) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292748) (lf 7822194193255813709854) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448841) (lf 1310803) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 13154648132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080497671) (lf 1135014320024813612) (lf 2080497671) (lf 2080497671)) (node (lf 64325255864371) (lf 864783492264230952) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 738665109437841416) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 8560054953404329705510) (lf 1040507) (lf 1040507))) (node (node (lf 14496825492) (lf 1144026463994478659) (lf 14496825492) (lf 14496825492)) (node (lf 1040447) (lf 9298167914032467279916) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 8560081960708442816524) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 936852088397889584) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 927836086473162780) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 8707664924895688933396) (lf 16846282987) (lf 16846282987)) (node (lf 3359055) (lf 16376103028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205152082650513412) (lf 116561319460892) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 7822284265248361283614) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 122608164356138) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 8560036937906308562980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879440521) (lf 1144013272338382900) (lf 11879440521) (lf 11879440521)) (node (lf 103915996881045) (lf 9150503887250951602216) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 96766150443016) (lf 6510321741) (lf 6510321741)) (node (lf 139105067180221) (lf 8781587019075087368230) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164980977407000588) (lf 1135023667417153620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 1144013269854912564) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 114358605185036) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 127555160834096) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 918839882200645660) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 1144052852273938504) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 765702107344224292) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375457) (lf 8781695128555888640080) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 954876376337989660) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 9372081009808703979598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452495) (lf 936842191719497770) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476787339) (lf 1144021518340046878) (lf 11476787339) (lf 11476787339)) (node (lf 7449436175) (lf 9371873817837565493278) (lf 7449436175) (lf 7449436175)) (node (lf 1827033) (lf 127557510332520) (lf 1827033) (lf 1827033)) (node (lf 16712130803) (lf 8707664933691781955620) (lf 16712130803) (lf 16712130803))) (node (node (lf 936845490254872712) (lf 1135012667535654947) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 66524816023593) (lf 9371756731943835041836) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 747685508469276684) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 1044938479052324906) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1581217) (lf 1144052856904466556) (lf 1581217) (lf 1581217)) (node (lf 97926681115941660810297348) (lf 9372080995515052818484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1044938477173276686) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 114361826410552) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 128654337392778) (lf 6641584558137745408030) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191291231262545068174) (lf 950340894631034892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 129753110380600) (lf 7047094321) (lf 7047094321))) (node (node (lf 9887797121271134789636) (lf 864785697394393132) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686313) (lf 7822194198753371848744) (lf 11879686313) (lf 11879686313)) (node (lf 1777877) (lf 16376389748) (lf 1777877) (lf 1777877)) (node (lf 13872496542763149099064) (lf 1098981674178215972) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14295408773) (lf 139651063988296) (lf 14295408773) (lf 14295408773)) (node (lf 138551351550132) (lf 8265060173910305767468) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 90169349013516) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 134151828045866) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 92363808899100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777927) (lf 9150512907644345892928) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129425576) (lf 90169885884436) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408201) (lf 1071964476071067716) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 107214463729692) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 9371720695450234617886) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448525) (lf 1004399484933111844) (lf 14027448525) (lf 14027448525)) (node (lf 64329148440629) (lf 1062977066146562152) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 13892706443) (lf 864790095440904244) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 8265006128515753967656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 7674638259462424887334) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080612379) (lf 1008919572671742019) (lf 2080612379) (lf 2080612379)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 97865930522636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1098981674983522352) (lf 3490077) (lf 3490077))) (node (node (lf 15503515783) (lf 1135001672419213340) (lf 15503515783) (lf 15503515783)) (node (lf 13893214411) (lf 1144026463994478664) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 1062930883168108564) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 8781587032269226901566) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122439) (lf 123158389325852) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 9371810767442782191646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 122607358115888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 6567806592340562624548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14027202703) (lf 105557948653632) (lf 14027202703) (lf 14027202703)) (node (lf 846776247694688404) (lf 9298086847040151207976) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 882808890184990728) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 792726996664057898) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399830) (lf 1117015860944044099) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 9298077846437966217268) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443613413) (lf 130851279847436) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 130853695766576) (lf 3359023) (lf 3359023))) (node (node (lf 31338833158153) (lf 1116998268757737500) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 9298113888429124780108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1044925284241702948) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490145) (lf 129756331606096) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 1144027563506122780) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 9298276022413756923988) (lf 1695823) (lf 1695823)) (node (lf 139654017663182) (lf 11409817642) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1155085) (lf 878296496611885096) (lf 1155085) (lf 1155085)) (node (lf 11142328850567661928462) (lf 9371900839435329765406) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 2023635) (lf 1728700) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 936838887815708708) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013756563) (lf 1144019869408149568) (lf 12013756563) (lf 12013756563)) (node (lf 4228276267) (lf 7822284272944942678060) (lf 4228276267) (lf 4228276267)) (node (lf 1843297) (lf 882793497290637324) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 12617859114) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 864777994168942620) (lf 303139) (lf 303139)) (node (lf 1026937276964839618) (lf 1008911876090298432) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032807) (lf 12617629710) (lf 8121032807) (lf 8121032807)) (node (lf 3408193) (lf 1540152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 8264898036627138740254) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 116011094343692) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 114361827065936) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11610988677) (lf 107213927022636) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 9371720700947792756776) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 8559919828922833928200) (lf 761931) (lf 761931)) (node (lf 136905708437720) (lf 114360215797796) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080563219) (lf 1008918473160097827) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 8265069181109560524844) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 97868346441776) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 1008898681950502940) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077480) (lf 93468420816916) (lf 136355080077480) (lf 136355080077480)) (node (lf 3539273) (lf 1071971073140834384) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208302727) (lf 107215269134364) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059277) (lf 7822230222052832739358) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 1004407181514620964) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 1099008062188847212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124955787) (lf 954870335466537012) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716797751741530132) (lf 918826688061177896) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2056403) (lf 747672308692598792) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 936839987327336486) (lf 2072701) (lf 2072701))) (node (node (lf 10671579275) (lf 1135020368882270286) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 882808890453426188) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 104465416306736) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 918833285130780700) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 1117009263874179144) (lf 13893197963) (lf 13893197963)) (node (lf 7315742797) (lf 1098981673104474132) (lf 7315742797) (lf 7315742797)) (node (lf 3424597) (lf 8560226106682844512324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342520453) (lf 138551552344092) (lf 11342520453) (lf 11342520453)) (node (lf 8707709976289488437388) (lf 1008893184392626206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1044951123838697520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 9002776810074652622884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879587981) (lf 927847081589604387) (lf 11879587981) (lf 11879587981)) (node (lf 1098981675319459988) (lf 9150593959243499175976) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 12617580552) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 8560081977201117233194) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282383) (lf 1135030259721961539) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115489988768) (lf 9150512901047276126260) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547813) (lf 846766899428884494) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 11945836594) (lf 3227955) (lf 3227955))) (node (node (lf 57728186064937) (lf 113254932742172) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 801732003874881574) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3309923) (lf 130857453863016) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 368683) (lf 1144030862041055260) (lf 368683) (lf 368683)) (node (lf 100949364644900102929465358) (lf 9372063005305799114848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976913) (lf 1062946279820984368) (lf 7449976913) (lf 7449976913))) (node (node (lf 42333143932933) (lf 1008898681950502947) (lf 42333143932933) (lf 42333143932933)) (node (lf 401453) (lf 9298275992726942973982) (lf 401453) (lf 401453)) (node (lf 6510288981) (lf 13154017348) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 1098968476816965668) (lf 2023655) (lf 2023655))) (node (node (lf 29139004465157) (lf 116561319460936) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414197357364723738) (lf 9371810775139363586092) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1585320401457348688) (lf 6272631652368769122316) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 8781587021274110623786) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 954849988058529820) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 7600977398250670227520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032777) (lf 87970862792724) (lf 8121032777) (lf 8121032777)) (node (lf 3522881) (lf 15570108472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 14966439950) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 134153036365940) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 1116999921515298860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089970077883973778) (lf 8264952085320225423400) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 614427) (lf 1044923083607834632) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 14563844233) (lf 1135019267223158860) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 9150539918246993887276) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1062946276330897456) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113757855906) (lf 810742494416699420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527523827993837576) (lf 9298167925027583557696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960235) (lf 8707655917696434176020) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 15570796648) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 112163272884252) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 9371756724247253647390) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 14966620196) (lf 1728659) (lf 1728659)) (node (lf 112434676543674628493180980) (lf 6494001601647080685604) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805698701) (lf 1008913530995081268) (lf 10805698701) (lf 10805698701)) (node (lf 134702859460787) (lf 1134999473396187176) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056347) (lf 6494019600652427411464) (lf 2056347) (lf 2056347)) (node (lf 1711436586065690716) (lf 855787294433984550) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279038238836817932) (lf 1008922871206674499) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028280) (lf 9371810779537410097204) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 12617613324) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8781587024572645507120) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663433) (lf 1116991671687872540) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1135030259721961544) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 127553281785876) (lf 7315497005) (lf 7315497005)) (node (lf 3359067) (lf 129755526299716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 3288653839) (lf 7822338308443889827870) (lf 3288653839) (lf 3288653839)) (node (lf 729111) (lf 14966734898) (lf 729111) (lf 729111)) (node (lf 9298276040563618513108) (lf 846773497975144484) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14027071625) (lf 954868685058244672) (lf 14027071625) (lf 14027071625)) (node (lf 12752142502) (lf 9372062974519473537064) (lf 12752142502) (lf 12752142502)) (node (lf 14832804045) (lf 129751499767816) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 846774597889441834) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581619609742) (lf 1144037459110920259) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1614019) (lf 9150539922645040398388) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 846770197963816974) (lf 7449927751) (lf 7449927751)) (node (lf 3522869) (lf 12617924658) (lf 3522869) (lf 3522869))) (node (node (lf 92919941079177) (lf 138546787188764) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960662733) (lf 8265096221399022469198) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1062940782262845478) (lf 1957999) (lf 1957999)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p38621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c89351118fe21d3c0b1510f82ae03340bd51019352436c55290e702464404516818522070d341b95101935213c422b8649221e2ac424f910108d1436e4d486c70a1619243378675156a2abc2779137154e440c516910f21b62ac2881c4ef2206445422b87db222144de33a8aaf08ae19bc55a84ef0ce612d40a886c721ce1924449833d217643dc415883508fa20ec3f887890fb60c7423482b702360524177803f038144d67ff913386be44c63f787f10f3943ce87987d4a25f1f9c896c83b107144ae09190fca2531f9c7ff50ef868643ba893c163222a1d3a873d0e7155e19b433a8332a24b12b427c8526a2471bfc41c883b0f2a0d7a890c6070e01435e34a8663095a0d3c35d870f0e26160426f90d6a23f143c874511d854a0d8288dc82f10594466286833b02a605ba889c8310fae11a287fc7e91ffd439e32490fb21fe439c55884b1221e28b40c690e92225445e3ed91158fe220d436e5113828e0bac199510f9352443c2788457029e4384888c46909422aa2887c4b1023644360c98146a2170f0c884c7d5220f20bc3d750e7935213c422b8649093e439c2348123154a19bc55a86c50dba441680f8ffea1cf127c8738ab7135213c43ea882f0fd2142c28e51038236438e25a90e2a2031f5441787e9093e142c278851ca1ff26a427884570c9214542878a2d1562053c24f90ff21c91f5e41087d6a1ff1454516848f21f6439c55b811b028e0da41a48c9ca1e30d0c87850fd89e243e622b90f8a1f70cc4337832ca1f3127c234902d1ffd43de28586c121761bfc87ac82d21e720bc41e50f18a1613c422b8649029e43bc55a866f154a048c0b187490e9620bc41087550fae05bc23f8468a1df142c36090eda17620b44178755107a43ae0b7848b0dfd439e348851321ce2ad433786e5065a0d3c38750e98962432a873c9a90c921b5c362833106660bac33990dca1cb11a4870c7d710421d2c0b150dd8d2212d435d90e11562437451690e3830a051a870c5130326149c26585b121bf160438650dd8a1a13c486dc49f21b31b7428e901fa03e20b286bc4590ce217242a750d58cc219ac2a7475b8fe21d6a869c33702dd434634a86b6a19f40840b150cd905e1d22865c4fd0a4d432625a8146a18f1fbc3f88824a18b0d7c861c753218320ec3ca50bf8d3a0c0285ec5130d221c3a85dc6c10db942e617a86b9007e15b40e050b78ea642d641d87468bfb143c2fe50b38d2219d425686b6a163055c0be41af807206ba857c0892099163e2c8858f093542b62e58612a1571a7438750878936164484350a98a8a152408b82bea14f152429e805703a1429602180bea147159c2d750a18ad216ba84fc5670bed08b60d1808904ae08b284ec5c501120964116509b8dd615bc2fd50998b1a184a84bc09109c142562e28228a117069484550938aea1a02848c5bf04e9423e2c3820520d142362c08612a11704541729050a11313e4239508780be07422f1c08f045516e62dc85e28f530dec1f4839088131f943d443f987f2102427045bd8b7a178a842c24d0459420e04080aca1030dec231838ea05f01fc05248178ad216c2393c04b205d1af639388168d6b1ad424986bca0ff16fc2fa473790521cda83ec34f0c2541ee2a28612a0f31c5c00247198e32001283bc5730be90e7e1bf8407073d41d61bd855f08c60e42839c19f00920b9c0e2481588060fd42704775904e1dd2391c4db08211be639188148de31bc426586f8a0e30dfc1cf506f80be126a836c5810b6141ae2c085ae90271e9c40288128e3f04443d3871f0e820492834c05b03a1413e0cf904e90071c9c4014769904e1da2833c19f009a15e40e147f98a621c9c3fc442b87020174215858b076141962df8612a0c7190c340441583fa067c83181c10a6614d420a5063800e00240e8853d045541862e2822a8ef31c7c3bc505f8eea209c3c0505d86fe01342bc839aa0b70dfc026857907391d0e09287238e461d0a20ac1d1002208aa207c4150992103a82cc3d308211cee3f2873aa0af1ce43d2c8190f4941560cf804d0af207023b1c8190ec5414e2e780930459414632182bea09f15dc32182bf00160712826c5cb045517f627c84ab0a4917e62fc85350bf9412e41d8752a09315ac2d650478ae21bba822c64305c61a12821c4470b3e3f92820cab30b462ca281fc09309c140f604785c5045d40ee34686ad14730d8c40f88210f3116de2db8a330b4229e23d9c80f0f6516de2d1859f147116d62db85330b6940e628784590956126a81bc1e103aa333a81ac50f0962149a819c50f089a0f3c2174c758b961852639cc7518e6126a818c5cd0455401e803818102ae008a817c37f08da15d41cf45c98b92171c270502d8fd240ae41787d4a053055c04a502782c240963eb88210e95408e27581610a3640863a4901f905e1fa280ec3c707d91f3e1eb84348e531ca43e7501b8326265a80cc1310291121624584850dfd405e27c84fd1529405632282be8c33172c11746178c3214f430b5013896a052a808c50d02a61b1c0b8900f8dfe40363ad87f11085402e0a8831ca0130244116500782aa0602802c5690b59400e185835e8bcb17942f5854e8bcf179c2f6854ea003188c30f8fba9fff141c24f84e50a3934a6043808b09c133360cb81ae996b3334018802b1969333669480271999) (ReplayFast.packedGroup 6 0x141c4d484eb220244728cac3370c822acc55885070d1a1b1c556c6ff107220ec3f3919913512aa628384e90d824652085d1db156a2aa44d48e41096613dc1998aad0216224c44b91b1028e28b408d82dd216a42fc55b51db9c8226a40a88aa90a1e042c3208ab321960c9c24e84ab154a2abc8e4c12309e2195c86b4aad82a22aa4085864115660cdc1a7834d156e28b434690eb202220ec0658747155a11442fe8aaf09e212cc8e48146a3b320bc40e51d78e9e1fc441a51d58d8a474e32986dca397461c353500fa01e05ba8dec69d23952aa64d4810b1562190455984a70a0e13ac28e87e70fd220ec4178749105a05445548a2d21d62adc34e834f239646f2239c64115661a741a791cb156a1b1436e8651155e11640a8816302361924289847323a3132c38751cf8b6a38e28e6c4af028d472e289919ea1d71b1c8754aa982a2042c3208ab3094e141c275851d0fd220bc41687490fce20ec3ef87c71126225c28a834d21e205fc8be84d90182472c55a86c50dbe1b740b181650c92194408d8aaf08e611dc24983051552016c8c08395155611141f084c301aa120420e8aaca39705443208ab3094e141c275851d0fd220bc3a4810b069a0dcc1938163154a046c0918147095e2aba8e4c11b02c5471e22b865108d1464e346833d2245430e0b78895a1860d8a3eac50f1121042e085850f0faa224625985268e6b43041b0471786720d7a085c9a91562464c516814f0c822acc2838aa723321fac41087b10fde1fc43ce87e9105e1d243f3883b0ea613ac2538891112a471c0b18165012e00bc0a1814700c612bc5548aaf023a0cec88c817106c2122409c80c100fe0a64002810b0e2e10dc41383bd0e6a0e1c05451c78c822acc8e2c50723321fa4417874909d6470608d9144a327190455989a90a0e46643f4882f0e921f9c41d883909d614548a2811b232605f40bf90b102aa47028e1c4af22ad4706449889701a2008c8d6c0750285464e3208ab3066e0d4c55b868d23251f562718641156626a43ea91ad09f213f45168aaf156a053c251865121ae46fe08d84b3028d45f626684c502f91f563208ab313522ac42838aa723321fa4417882d0e92138c8be8a2d029e1f548decab502c6046c0a384af155e46ee32891149c570cfc1af47d58c822acc283919922fa28b40a787eb10421ec43f4882f0faa129c27188970a0614045558aaf08ae46ec08d814300c601d45548399088a0e1c71583c30d4611928ddc641156646e628390cf233145f626684c502fa0d4c55b815122f946de815881ca36b01d40378022a3670c2c32b86aaa363145425990cb0296051c199812d230546be0a58147007a460a8d6c5150c822acc26684e309f213f40be8aaf156a0cdc1a98651156e46ae34690f6a1b3141c25384e921b11e2e417878aa353115c1c38464a34f1a5c34d854ea34b12bc23951a38f421e7a8d0c8410f9b203c3e6519f8d9a1c3a8cec67b0a021bca8cdc6530d55466625384eb0a39465e2ed859f1fe9465637f912f0a39464e36386fea32304c4239518f8952167c356518d8a160d2c89050eb8692054c8754519894a112c28c518b8b0e16c28c4cd290045461e24383c0a30b15b40df50b5829e1b041a48163216a43aa8c1c515069a460402a817ea30314541a690f1216205540114641896a1904868517f8a0211ca8bec6c722ed45ee15b8300a2031e543ce883b0fe21d4c3f7910102dd45e61a1850b0c0e0a941b0879510761d4c41c816f09161c0a844c459211145de19e850b22ed1d763d0875ca2ef1f9c3f7883b0fe21e2441c879d063e1c048bac27d06c145ce7138e3f05a237b28b8c4fb08a614928b7c4df0de545b62ed8ffca2d71a4c347854ea18b43140b75169905e20b436f51678f2a1e7441d87f10ea61fbc0b784bb0a3943068608838a2cb0b2c6f951638d22458625a86b6a2bf144c1a8817d09be1c3a87ed0fd0ea545762148614a2b71b54369854ea2b311743698646a2af116427f8472a2ab11642395153866e44728a8c44f079e10328a7c4e90a0e1e543f3882b06c2147c31686dea29b159c2fa514b878a104a237c45908dd45263f887eea13f16fc84f514789e245160a88162a28715ac7ef514189fa1bca89fc753107644f63ca8360a277160489cc5670b6144de2ff8638a20311fc28e50e79cfe0b3c79c50e59efe3ac486dc2c31f2d190632090e721b543762b486baa1b72a9c15a82a51ea1421e33286730a9d19068808641030a28b2320c9a9096a421c55786750cda190455a5087a10e2adc86d8153220219240c98ab1093e435c08d8123154a19bc3398ab50d8a437286bc45721c919068438ab70dae1a442898893112e0d3c38784cb0c82435c35d85690d0d449e3f4882f105a445636286dca203439c72050ed8a1643b287ec83b0fcd43ae28590eaa1e314541a6817ca1db14743f3883b21d71d4c41c90eaa1b713c427b8aaf0cda2ad2843c9a90c9212d486d8aa521da2a9c19e9087155e115c278812321e243f45168ab10a2a061c8658ab5217643dc41a847d0fe21f6c2345087867a12d40a886c70c92224c22c866d156a13dc85d90f710561a2c41d878920160adc18190ef145a145484350ef89ee43ba876c9a902a21b1c285864922022abc3368ab509ee4454516834921d944962879124a22b13dc25a8185028e)) (q (ReplayFast.packedGroup 6 0x435c08590fb05563d4241cc79f0a26435c08588391ea60c3c9298b449ea7435c0a8879f1072144c9298f52a24316849124f5382160aac5a285a106720d943ca883b0ea62d148908f53149144868bf91189ea72d1408585a10b6a0d4c15a8f529073042c28384eb10720c3c1848b0b0556480c875c7ef0fe21e7485cc33906c120e62758507054220e41b2879d0fe21fbc28c8b289073141c8f491988f3f435c085879f107212d4259925090731e7c86b810b21d620e4184912102a2042c5a488bb16120aac363833d0d2a19bc8918b3d09e20d843ca8797107620bc3c48749063a451415b811b2172052241cc79f107244845a44839821620e486b51218322492a41cc33d0d8e142c155835d0f2a20ec41c9120a1d7435c0859177061e0c2492a8b4d16160cf41559123167e13c41b087950f2e20ec41790eb0e92292c8a2818724c3046c0a35177a1ae05443cf9176a4430cec558917f88fe48928bbc10b0b6a49448bb8b4d165a0aac2d084a906ca1e543cc883b10421d4c40f86ad0916446452781871c5945de2da86c7067a464c320848b1562292c0c392208f3f435c0859177096a1e7c8f68b4ca2ef13ac86b8517021645fc187830924aa45dc891879f16860aac9308ffe8f3f141c3cf51778a0e2c3c3cfc2ab0d8e0cf48bb836108fa1e7c37f87a1108949863f487ef105e1fc43a4879d228a0d8408d833b2192060c52752598da21b3c2a751df889e102a8bfc4eb21ae145c08591df24aa496415583650f2e1e7441787f10e921fbc8a28fff023645fa92fc8210f6143ee87d86b6a2ff45fc5a1525d905e046c3a49144a4b30cf492c525b865a3e2a92cc6c722ee11f432052578fe645143a8c7a10ea149469288b26a4ab2d145a686c7067a45dc23e849f0c822cfc18491231615494e0c890caa327142c3639192a4a32d145a485a509520c3c34686c7067a493e356881b249b20ec28588390dfd492e28790caa4931fbc3f8879d0e2d45de0a884eb0a0e1b1c8bb851c8eef20643bb52478fce48fe41d8839247b1b1c92352398d2a474633786b6a1af47440a884b5247a1a448b086490cde19b45818b17247213c486b84a1162148f68e88b1f247a474491f810aa48f0d1c922c50b224148fe9218a4109d61b1c0c18347247e2c42921c4eb0d8e49060a8834921db43b444bc47f08fa225a91fc50b094a112c2d185190fce1fac41d882110721ec437f84870782018c809523d963243a6287819121d148ee34a86baa473046c091917f162d48de33786b4954b142c363868d0d5a2a9440d52098c62106c2e9914aa3a3474458d810b24122c6491ac50f09fa12cc0c88526a4132904286815109d6129c9198b1f0a261b342d0851d0fde1fc4408869d0e1a17fc15192090c7148ce25386c7069243b28e8d1d1163e48c636690aaa45f1fa4417874902c948b62579122a15714541a990aaa4571f1c3d651dd8d8e142c8ee52298172008a233c45708cd47468fb8b191636129c275868d0d8e142c8e852278542042a861c50d2185489628683630f2a1e6441d88210ea6207c0b7848b0d59488e8668796a443042c1559041056a387290fc5a31ecd48761c38fdca4370e8c1e05219895a45fa90bc4f121ad485635d85850935484e09190d6a4231a4435b520f870e0eea906c12302c5482e281850116260e1c58b520988962c42903c2cd02c548163bd8721800a1f9439052038a3a3ffc24e8b3f224719ec891504d834641328d2c4590a024692869c50d0d16122c8698300a4030a8c31c51ff83f6334a8fec457023611a28fdc09702c14766356860523b2208a3edc7f10fb547e62da8e548f8f20ec3e351f58a161a348fa5061834641828fbc4fd1123143c0c38890a3eb181c31c870323e744b440351f1823647be26084b902c545fe22c917ea3db0c3c8ef51eb88ae128c091865709e211a28f4c7f323cf468c1b251e58a0e46648f1d1312005477e28391990fde1fc43ce8ab6a3b318e4406c80f1019464628186eea2ff19b48bf512388b214048c8500f8a2a060c0bd814b028e033480750c58a061bd2807c12723691dce3d08772956f0a841b24ab5861e2ace15083628ee3203c3b84ab18a1a4312557c459232104ce8ec882c821704cc0c8810a9557400c8ea8a2da2361e5a4d4c349112f142c8074893a36e1aaa320c50b224504ce08586411566224c44b8ab10a0e129c516813306d2477c55b85130d3a46f4389870f156a132c26b86bf09d2436428e86490ca21fa4557882f0e9220b44d486df02a2058c182811b0b1a11dc8ad83930bb62aaa8e8c51d0fce2a9641d883923b911ce36091e0826726a4516864115662ac48ef8ab7069e46f455a84e9094e141c28e87e9105e20b48ea8aa50d8a1d2434e851302a211cc0b1848d21b2046c324865105ee2abc82a91d108ed04ae099812b0045478632990d8a3bf2ac43208ab3094e141c4d484eb0a3a1f9c41d88390d1a1b1c8eec3470dfd476e2cf83c0a36312641804aa7879e1382516caa7145a0cc28cfc339232b1fbc3f8879d22392ab60948022954f19045598ab10a0e26a427591990fd220bc3a4882d228a046c5168ab523aa44543288aa50c922abc22c84af05ee415423a4a2d954e1a742898a2d233d2a9e3208ab315622a9c2838ab70d1a1b1c19e8aac945b465455b8353145a054c19b8ab1154e) (q (ReplayFast.packedGroup 6 0x499e276838724ce119a965c41b0c621ca63948810a20f0eec88383eaa5931a34963c6c10dfd4b168f786dca00f182480352c380c60ef2960c2bb02314afe2ba839aa57b0f3c21652bb87461082344c60908411a0e34485370d054ae6258852aa56f0f1c20e52b589ca1944959c51b205a11a2958c6cd0e214abe39087dea55b1d6c42192ab8c0e1c0a954c69d0e1d4a9e2b5839aa54b072c18252a3811202fa94cd2990d4d4a8627c84ab0a454a7e2cf83c2a53b1f8439f529b809a15e40e25299890e0eea94bc6cd0e194a561e3841aa5270b841008302a5231f1c20d528f8d720e142ca83baa51b0fac25e86dea517012c1cd5289a46602a2943c3cf085d4a162e98410a50713ec29152818c0a106a93ac6c1231948ce38d8738a4271d9439d80aea4131a5435c51998e321cb28b3c4f90a4d440608d9156a1f3192436c50b58bfe10ca84ac03d008211c2842c059093541e60678022a06f0e4c2375023823611d280dc04908e9406621e85db20230fac20d87c70f79401e2849208935312bc93a483b89e2484a417c4f7216920a62839166904f141c880471f858e1c7a410c515200d207e28390229033054c919480f89ca43e2402c349202106be2b181ae900313dc85d47fb8a0e46623fbc1a121291fd60d190948fe3068c84247a98ab61ea20efc1df206d1f9625790188f43061c80d41718a1a05c2290c5070a410ae60ce82b8871b0dec1c6438f86f60e3a1c8c37b072106b60cb81ac883b142420e446988ae11a2232c45708c9147e283851e8dff142c37f41758a1a05d20b6c50d02d905ce28681728e03142c38046fd8a161bf2382c50b0e09108e284842288431424210441b8a12106a20fc509083d06c60cb81b08357065c0d547918f421e423bfc7a10efd130e3f884c28e9f1fc43a747b58fe21ed238dc8190e351cbe40c872e8e3320a438c47a390521e8a3b0c8290ec11f8e41488008f87203c3e1476d901e1db23dfc821103d159641785648f7320bc3dc47bb905e1efa3b5c82f0ed51e4e41d87ba8f1320ec3c4476f90761dba392c7930e491eae3c987aa879b1f941e647318fca1cc23c2c8050f091d0640287408a63209c29847e1904e41e22b2c7fb0ac914c63fa85308fbf1fdc29844c38fc6130a3ddc7df09851ee63f084c2879b1ee41e647258f760f32002c72500091c7638e80048e371c6c00241c98d1a1b1c0a989a8833306640e445198a0e14620b7c50d02dd146e283851aa4ff08a42a2822724fb006415f47038a161c0a34dc5130d3545c62879170a47712d491d50b18a2a42c2865c513219541d601b90748bc7068c2f15069834241a2857c1a3215d40f60d1903ca08b15dc8225051834a4142827c2e3209d46f62c68c74a063068c81847cf8a221f3a80ac1a5202918660d18618838b067c0e241c3833e070a1cbc37f072d0e761bf839c8c8f117432350098346402208cc45f023106fe0cf81be8383067c0e041bd833e06f2113c1a3044d14a628785288a4f143c29345258a1e1492291c50f0a4507460d081d088ef116423b447188b211c223ac45908e90f661c183d887330dfc1cc439b86fe0e6a217c511085d14ae287852a87630e041d8422f834608ba114c1a3045108ae0d1822a88631444218442d8a2210b2219c511086510d628884348e2b144c38a470d8a261c32388c5130e210afe0d282be82ff14540bf417b8a2a05ea0bec51502f91c3e289870e8e27144c38950bd8d9a42f28acc34f23791a5e34b9158a13b068c84e508f8342423a829c1a320a510561248414830314540c0527b8bf2176c72c5279878e0faa93bc3cf0821437e1a9917c8d371a6c86f52558c921ae274ac0630d7216541e1451d8a3a2c623d8c2d305aa3a5228ecb11094a141c92a9143095a11643a98b1d09ee14743f588210f6249dc581867502621ad48ab84750b2a2c4c1c28149088a018c1e15277a4aa450c25684590ea60b0419a8c990d2a48ec35b849b0b0a19c42d85275828e052c09491b4a21f145488751138cb6444a939c7e9105b20bc416926f89ee44523a4c4f70a0e1d2428e5143a4aa12d48a147498fd220bc3a4926d89ee45128a1cb1724da06448a152538cb6494a8a1cb1702161d4c92a926d22862c442d1926e8f8b1fc43e25143963a19242878b110a4e49a435a84fb0d262c4c2fc85b10bb60e1c8a1511388ae13dc88952718fb620d2937c50f16222c5c58e88b30a4e13ec58985f90bb60e1c7278e571c8a15a41cb5107a20e1efa936cb19162212843a98b1d09ee042c2d1925108961fa43f5882f10421d2441687b10662054436281630dbe1b7408d812308c6176c3248b0307762c4c1d182f7162a41542278faaa4d715b42d851138dba048c88952698c921ada933d109077549962ed8fc2a4c703340688022a4ab2c6c3a9810b162216942da83311f7d494e27b9212a4a3141c28e52038ca2461636290d8a2ff0d1c5545177830e051a891c68d0d8213dc32986ab103a435e417882d0db920e640e86a68fdf04c48e6479f887e486a3a9c79f21ae042c41c8493093a12d425985b50fde2d1418785a105560d943ca8799107620843a9881f0d5a122c88c8e2d030629223f7c6cd0a26042c28384eb055614743f787f10f3a20441b08365066e0c3c38a8b29208217fc87dc44b0c713d4e0cf918490731e7c41c8691056a) (ReplayFast.packedGroup 6 0x111c88553bfa36e11a29decfc727773dfc1658eb0a74b4e9428d53b98ae609ac0e253b781aa05ea9dac38708cd4ece93890ba9f9717841c38fcaa763431c28d53af801208aa9d6c2ad04ed4eae1db8e46a753054427b8164a69713ac9a5539789d64e5c3fd53a782a205929d2d24d0fcd4e8e3a7878ea05b40b48f550ffa19a43fa9d0c4f124ae3ffa16bc4690fba1dfc16b539fa65a10829cec68d1ffe4e6e3f3912d23b94e662788fff272f1fa4866934aa72b12c486852d189424b429c9d2471ffd16e62dc8638a72348f4527538f8d82444a83bc5c520ed4e360e38218a7170e0c27052bb8f8e4aea9c4c4e50a354e1e3468804a70b196c88a53838d2a48441a786bb0e1e1c4c33993818b02456a9bfc70f0e26484435d86d50da616042b4854ea6fb054c1a28170a6f7054c1a486c721d94de602281c4a6ef1a3435547df8fbe10241c65375a25a49d29b9c5db13894dc60f58f40a6df1eac3b34f599eb2118c6e053618c1e18342a7535fa2aa11bc377812f22cf15c41cd51438246499a19ac70d0e1e17fc19b93610841031606284b326be459c19a4b1d82ae035c0bd4b178b3e12a41e383a30c0a106c98687ca9627176c2fc8e3a9623053c0b74b038762126a19ad35f018a12cc58b8527249613ec58e8b1322864dbc58183350cb63f1c3938fb1070e2c429b7d143018a4d7c259852709f62c4c9258b1d162e04b42fc8b110732176c9b6c3871fbd450e9af9142a6d720ac36c5369a36e1a9a9b3c6c50f254d963e5883f25f94c3692f930ca6c7122c35353618fa21d740b8535f832203129aec46307854d6e29f8680a6b315d41cb5355863a1e463c88836963720c49374b1987a6104a520d34b1383408492848afa292494228ec4af26a5031658c80c5138213ac25788af1636129c92887eb0f7e497c28e864914822c44225859f0d4e121c986d30d078129069aa89c1163213ac4578b1b094e49443f490cd02362902986c063029529060c1934b1481147606284af0a3a1404237838526aa270458c84eb115e2c6c25392510fd6497c3f490cd02362c44225859f0786018c9a58a410306052a457c0c526aa270428e8753025e1404257866d08de22bc98692089167443c4d448af818a12bc28e85010cda11bc45788b307261adc34786930bca4b1692c86ee8a3b031458c8b1d09d24d5408d8131025e270458183350a3a4d6458d8b110a321fa4866911b26b61924962535b9f2e1ad47e385ab05a20714758535989d2129c32992510fd24d5e866911b25894d5606284af138214749a9c07b02914d4627f915708e219241c29298a69f12f41f8534d8f7e497c94c534b829e058a9a4c835268f452428f5345878e1e4a9a1c04707314d0626e8410a67f0e8c94a533d89ca127c222838725994cee0698022a5a74b4c2345339873a15c42085143938249a48a14e2f8d4638ba2ddc5bb0f254cde34886baa66b037c21745d781861f82062cb19162e139458880c50236270492b8518818b2c6458b8b110bae2c6c27285190fd6497c3df859f018a112c24f814300c60f0c1e084870d4e118c6d15285a1fa146a934c07b0285482e36691cb8d221c3258fc07b26612c568e588b1823622b60318142903f046c93645d796322c440628b1709ca14643f4902b093e12d434a90c9023649a423443a580f6052a062cb1916222c5c4e0914303a60e9408d85d716364cd424f844b09ca146c3f4902b08ce482c1c38b13070a060c520814f018a207c58a809722a1175e58b8b111632127c22584e50a361fa481583a5023611a4324813d1382175c0c18a408baf48449218b1e874b27048a1807b266e27048a18b1916222c5c0e9844b093e139428d87eb24be1fa481587bb116222b49988b1b074a2c4c94283c9892205221d2c59f070e0f0c2338465077600a408e86550c960e9c1d280650e561f84298809b0792175c1f852858b3e060c520844b093e139428d87ed101a0f6c28180c5162a113c1e7842d085e17fc06f92850c6103162cf814f0896127c272851b0fd6497c3f387c7116222b41d183bb07821a241c58051018a0194395872d0fc21cdc08e80a9103d4cde4e0914300f64cda392c72500094cde998933596322c7458b920316354cce2d5854ea26f44dc21a51cba4be1efc8e55331896a0522344c3a30d114cbe2bc9070a65b1f343f6532b88764a52994c5bf0bed4c9e2559166a64b0e14324846ea64713ec81a532186a605f298fc5810c29442e1c384ed2216119a98ec04707354c6e93886d8a633497c1e053178d3a0d4c180531589b6104a989c09708254c4634e83530e294c3e3e1874ca61b16ac1cd530b8d824c0e3469302a6131f343ac5307a4b213828fec64923f94c1624586aaa607181437e530189fa148a449d1eb0cae224a97fc699057a191a97ec41b25f712f437e52f989821bfa416c82d10794bde36092f58d1a1bf2979c569200a4bc629f867ea5df1f1c21052ed811e4132975c4630d4d4ba636392e78d1a1bfa972c60b0e054b761c392dc95531a3455452e380820e628e5c6510b3e472a042c085017d4b862588522a5bf124429152dd89ca19447ff92dba05a119296cc4eb24a2053c3f3904b02d94b5e8979250a5ab119c969d02b0fd24942968c38708ce0fac3e187d8a567139432b92b2a59f10848d08700a59b119c81587e90a35)))) (q (q (ReplayFast.packedGroup 6 0x5c23aec75d108a4b92a79c39d081531c663894f318cd0e7e0238571073d53ee003800901b553e65e2860b175d53be1138229001253baa7bc29d0215534e1ab85130a2a0d54a6954f5834608ac2a38022a9e708cc62a54f1801a02faa2ec04528b953be29a81c0a9db022411354eb8ada53a602281c0a9cf31bc1218c84a9cb004411554e3914a22848da4c518ada3142960c737015131461068c29807e0702612cc2518523142641c2f905e1318e3b2873100c930a661481f319053186398876498b314f42fb4c4b8a261454a634c2d824e4b02612cc2503f607bc62c4c25985a07c46124c2798f2312c6308c6f03ae07bc6134c4b98f2074c6278c5103ba07d462594df184931860e981d503d207ac63194df1851309e0e98c7918c2537c61354e180ae0742a6fc05729bb161c0e84af18a22144c3048af0a9b70d1c51e54d98ec652daa6bc4a517295356274937aa9a70ce464e4af18c0e2bc2a68d3e10149533e92189aca99b3ffc3f3904b019605c2876c33b0d8e13a487654cb86aa0c02920c4f70d8a4902a64c05100c9531e19c8345068e29baa62c2032987015ca60c58d03a106660298198987f31ac1478c3ea97f144c28a8354a97b14442898616a97717a42a7461b8a22144c2e5861a82c3053c2758160a8f719d4a3d5389893e4e2230dc58d0c3552e62c69068a96f00c40d54c7998f2320c63781ed18a13ace25a86ba99f30b3c7574c7999f231e40f88c4e99f307a40fb8c589997332c0f881ef19f1332e75981fb1995415e019838d20ae029aa5ac02b199952ce02f805b085d52c62e2824f0bc545762df858d22b952be0188ccca8db16341bf81a3209a49640048091012651b427054ad8f561ccaa55c52b02020ddaa54c4b3294f06448b854a58c161c02a51c3a3087e1072a50c6090886107a886c4b32219198e2b485810b964014331854ea93f0b3c1628e7a9ee73dcc16782c51d1d3dce74d82c91ee52f26224844308962f22a4ec5bf0be5526e6d18df3059e38caa4cc4ad0a0219b42375497870e111c7ec40d781ae40a2983c503260d52562b58041073951ee25a813122ae51ec23a54938ace15bc3595491894a10fc28d408d82260234011548f850a0a44767541d894a5072a46c4a50a41522e23d84890a3643f40b75489869a06240bf548588861814a4286fd08fa121c28d9487a65a106aa42c84110861f348a4841b290711ec28d5481895e01d40978144a26713ac8999250a8ff129422593a4a8fb351473f82451e954fde9fb8228a8f71a5435c814928f3010495354778b8a15cc12a85f6a8eb16842cf8adca8e7094c02280bea8e3167c42d4ce9845e09b2667cce91d32399c0f18cce99d333a40eb81ef19b133a667481d91db151be40687eca8db14042819070a8d715c42ba86f099ab16844d74cc5998a07b40f081f91985331666281f303b633527bad46b1ea133167ba8cc4a8d73ac411f8d5ea8d33c3c75482331e91519e7548d5b047e3d2265fccbf1bfa07646f75041821616848205455a8aa3ac2a32cea704723562a26d465289a34ec11d8d26a89b08f4a2654659aba3aac11c8f10a8c73564786823d1f69518600e800f017d517e4b8859f124951762b981c0a8b7516c22584491235516e492844112a151660c2817ca8af113429154559abe08e478b54538326492aa28c577037d513e7538d59047e3d1aa26c2451ce5512e02281bca8933cdc7a082c7058a0b0c7b88dc127a23a22823c5010cee411c23750cf82a220ea75ec19f034639e2743d0cf24a139de73b8ebd046e3a1aa23ce891a5e090c75f5445862e385aa21c2c31be5510678382c31cf150fe82985cb20121382779c29f1de54ec69d886aca87b172c1144f7583ce397a748c2b306e93a2e10481bc9b87370c7458f3504663a3a745c237047639ea737c0190269370e7808eed048239ba6d3cdc31d163a441698da69d170b441678dc89b873dd46e182d51d153e167bb8f890d463e12a1dc4a3239150e606a8614a86f15cc0df5435808604d2a19c4f50146059a0b4d3e11999057e0af84bb02d150c62539250a85f087c78b542d883e12dc28d542b89ce146aa14c35124c5509e27384490a3550960248476a84701240268470a84315042a38614a83f14d430a541d89d2146a97ec60507464bf2a0dc4bd0835506636684e0a82f0f5c01154158a7a16b2a09c043008e11c2931d40924c605fa03bc07700e2008a9dcc0452771504636393a4a81f023c30c540d875a034c217540b8a8a1a12a04c15502f9501e32d880ea5a71394969536fa6de0e32a02c1550231500e28194018be21bd23ffc0670e621ffa9ffc15509c14ff621d93fb878e107a9fcc26f27ef09dc044822e9127128c4495281888e0f1c1d19280a7df13ec9f753f588a214a29f9c6091809149e9f985270926457a9f9c4cd06a205f29f8c7bf0d594fbe2298528a7db176c36286dea7d715142fb53e98ca646129f3c4c310694f962778651222f445c23453e3844e4f529f0c7630e714f7e3eb883122294f762f086dea7b7194c3288b7ca7ab4f549ee93db1de14f76119823f1a754f6e11c8d44a7ab39fc9ea8e72a7b308cc1208f10a7af08ec7a553d5846a349a9e9c53f0d094f4602493cf8aee07129e6c59f23e94f2e25c9250a7931c0c9e3d12f0a354f162c2858309354f0e2728468a783) (q (ReplayFast.packedGroup 6 0x57e2b09c7370e594c963e595fc8d5f1efc92f86af264a0eea8e9d1d31039584634e870ca6d70f1c9b5560f870a1924a9b560d88a217f2b05c5670b59572e0d982af2b9558261e39290a7bb13cc9ee56078ca21b72038c071004558161a592c8ab2b1b142799594ac070abc08456018cee4552affc59f088e18e2afec43d019655ea038c1cb00e2034e06983ad00c157ee21e80cb02ea4c24abd55f98dea1bcc33385e6abef0f1c3e387932beb120494a55f386760d245e055f186762ed2af7c10f08520412af6c22f04e157ae02295a2a6b714cc9ad5355a6aa4452af4c4d5086956f629995bcabcf14e42a085acabcb19445c155298a820e042a383832a51578ea70814aa9d30824a7455e1860a0bfc34c82beabbf0ab41bb55dd8b423952997c04d265d48762cf921cabb71694927c68d0d8e0d2492755d98092070a0cec5df0c75066e0cd819d0645575e02495a8aa0f087c2ef9506abab06cc17b55d3822a0afaae8c53b0a9217daae7c093045d4fae29b93eaab9b414c2704af195e232aaae5c071039608421f9c19f034609b21f7c3ef096e0fcaae4c3d509c1571e10d82110b0e4012ae2c5a115b5570e0d993acab83128c8e3531b8d8a4c6a2e1c5710b8617caadfc573038556f629e85f2ab77171411755b989260c02acec4930606559cace55b78f120c72a9cc6c12a7156d61a792a8ab5f14d42a2867ea9d315dc12e94e8ab4356bcad04dc78586371a17dc2fb093556ce34e8712a6d71b149b3936aaa7354e496455b1891e1382ad7c5370a8a17ca9b3c50d26cd56b625184a917a956ae21d942aab5315cc0e2533b819e4ceaad3c5d304e556962f086daab4715dc0e155a18ade19faacfc6cd0de956760e58022ab37129c273865725b55636ac6882aab2b4f7410f9594ab330d1c9d253dd8d8a4f72acbc493060956563c8831eab270d2497455918d824e92190c789043e0c8296dc445070e4b6c28d558f8aee1a02ac6d12d2591562e2d283c2a81714d4a055589833e0bbaac3c21f063d561632a864b255d50461a49410ab07018c08d910a828b42540a2413382661aa2ac0c2a5067218241ae8639101a1e6aabfc59f2619474e88d91d2aafb1824abd87290c6d55ee30493faaaf313cc9f694f7945a0d8281dc343218611fc81d522182a648827f6c2ab29ed37767f68ddd08c63f629a7c6df09724d3a861c68d06860d8c861879509824932abbc6532aeb176c36d557382a60ceca0b5571aae2194c3288b56aae32d7432b8bb8aadf06cc108556d845614d40e2556b8702116c24d4f6b89ce1462794c0b1016e008a77dc4af0252051273bce771df609041198f289df73dac11d8efaaad3124c0a341bfa86e06fc2bb86eeaacf06940d08302aacb125c22e82bf06052396472814aaac712440a250718ad641c2948c45709da1ee28ecc86510ce008a66ac59f19a901ae302806b0c7211ec948880680db4fec394863880d71a348ec400180d6000403646a98d5211f4357510b888e167c88555619036557e8969552a6cf054c9b3531b89464c6a3e0c3c70bb6167c3e0534d8bb6167c22383c707464b2a3e0c4a909e619441c3934d0f820faaaaec4510a4a124421784dd02f5556e27693b4aab313cc9f653c189424f0296ec4a525b94ace25392b2a217128488552678942499aa85c5c52a1533e61698cf8a7af08cc9eb43cd86fa0f32877c14f21dd55062899540aa7f0c9ca9f431b8aea0c6aa2bc4fb28ad035e1eb80d6a8e70224a394e8b807e3a2aaabc08f044d06be2589210832f065c0d747f7849e1fdaaaac24f0fe91ea601987a8a59b127c27292cca6ff12ac9bf54538966514a293c18d0a4d4f4617693d0a5c313f497055538d8e0cf497355518946551a9ccc1232731549e18e878f0f161d6c41e9526a82f44fc0b84433886610c41d69416aa9f146422587ed101a18eaaa6c193264d552e21f83a308355526825850d0d8a44640a984830f2540461e39010a0330f1c2799018aa8f494c2609112aa8b060c0a5910f2369550e1e394a2aa83116c1c084b50d22126aa42c6c7290954fe33786f091cb124c18148d7aa7e235c32888e4aa7f195c3298966aa7b01ec2d851178cb6445aa9dd27108d14f9624f93e4aa7320f488d86d8aa6f12ac27c846eaa5b0e0c2a383810a821144a9655358ca23fe2a99c2b1064a0ddaa98c6911d6554be1bf854b0a7212bc238846f02621a0298dc65126353f967f28f5b0c423f9aa96c613085954ae6d38dd1058636b2a94c6130869339610481c099b3137c37a4cc588960a7c8fa41df998a33940ef8e6703d63362a32d4651e19549e0a995258692548e37f9521891605baa8fc3292a3b0ac41bb551b85865466a8b8f0504823bbaa8bc23304763cfaa8ac51308b60e04a89c69d09355446a88843b088a2472a88c931087e246a69ccd431aa608dc69c4ce5998a339474181d91da148be272922f271148e625a9238aa1f082ca75550d896a116c1c086950935542e12785f6aa130d3c85f4f7b8cde458a756cf7b1f260b0c7565507853e3be2a82c8f5070e2402a81c949125e0e1c4b447f181121fc2a80c0cf07ae10baa7fd49d0be61704386531b89de4c6c234537f89f211c218dc46d07390c6618d84c106314cce2d493328dc312c4348937e8db71b6c25c86e0a9fb12cc86552b5894e4ad2972c51f21fa) (ReplayFast.packedGroup 6 0x14ac259843708a244245cf43f1a6365a3c98d84a9163612cc1d2961b0d4a2b34ae283f12ae22d5cabb962287e3111c2ed88ff120212cc279814b028e018c03a806f024e1b1401186df106a0fc43da8bab078211441d09500a6372c6cb5784b30bb64c6c0a356afac361a945ca5577903a446cabb5123861a448ab56c3a308720ef2b23c3550609586e9938b1aa5bb0f1cb0d4b1bac8e1a9496e8bb517461a945cb84a30ca25a7c27b838708ca1f5c58d53df8236050a96ed6470d4a4b749018ba0a5bb1a949ef92dcac8f1fbcb2356ab82364d2ab54c4412d4f0e8cb26c0cb2c994c963579324ad4b15c42fa56a383660abc13b56a189ee17849a791d70dbd5a7e35289eca50f113c9435445a88a38929efc4a72cc6311c3f490cd029e143436293df27514b764f592dd13c95a7615780c4ad371a842da859f1ca95a6629e85f497a3112c2218bd08f23054c3628790ad2f20fc3df86a6acf30c34b3c5695a59243ccb3d4791868a087c2ee831f0f221b7a2a4c5490be95a4e2e98d39047a090c777405d80ba126ab48c83522921462b47c65125315a361b0922302c95a2e01581b0acff28744ff838714154ce69e592e695db4ce420646a59c660c3c19d815315da1a94b2484b30fde051c0a5811b054a01ec57a89bb2cb713c40b1922306c1588603c812d028557c622985fca69f13d4051816495db1a94576964902a60cec719830f15f21fbc6098a2309e249a408d8163253b4334b3f4aed86ae05ac576921786760d547214aed95da1fec3f991a306764472899c721063e0c64718c77b1c531b2415c4d9f889e5402576d6490d3a559c3f784a70d4a38cc187815306762bb408d812d024e21dc50e89bb09ca3ffc3f387e913fe412c81593b502e2282c06080cb142a01c403d844f0166041a576c6a51c660c3c93489ba945b0cec89946a58d4a1bec1a18e4306ae05ac1aa495b82a6549a352d65b0d4a59243f7895b182a38cc2518651061e2bec512814f242e257e08d926892b75924b2d86a5145a2bb44ad830f269e5a2a4adc4f7029e1fbc16083571b3e389c714833715620d7c09b81390f2a1e5c3cc904b219a1efc0b88165260a01fc0178651024a257c4ad929c9c531fbc85f8e2905be38c4af84a2dac921fbcb2d86a52c42046c50c84ef0ca228b2b10d65b0d4a58841879269136d5a2e3f7926915e55886b2487ef2cb61a9450c84ef0ca25882b44d58716791d0e0888742ad0f0b7ca654e318ca238c21c9c39308ed596688d96590f715a161e2954aaccb445441b91a32239596e2539651aca2598ab27c33b2cdd57061e7844f08214f7e3f387e92236596a352c4b30d4a19442779115106a1f6c93095c0945b4f7cae046a58d4a59243f784b329520e9450289b509e60c3c5164aed82362b6eb3290cd0f2e1d1c3c4904b029e593a352c14f09661a94251865124c2485a3a5d1a306c11a9625996490fde052c0a3811b2cca1d2c3a8925f106e14ac937843700c612cc35083a508a204042da95c51c3a38b415586a515b6486c5765683861e38aa3a1c7430ef5598627791baac9b1824b30560f8bba1b6a36cc3eb2c1e1b629f6c2a52af14d3e328814f06761b14937882b106e412c3c491a32c9944fe89f816e8f871d343a887c3106e4d3a99fc439267d28b67158a2d27d95a0619f80cb054a505ab3fc797223959f62539662accb053cb32567b89de5702af2c6832bca3972b3cc5a50d51442627783a30952051c0a5811b00c6570488483c0acef110431c4a3994721aa2b3ac4ef222959ce2d0859f15ad59b6274966d2cc559c608d9396acdf209c88e566d8fce209c82587892c9959aeb258170acd31b14a7b86dca26344c4b315667957612bc1d2566589ee058ab31c4e924a1521e25e83a3087e521ab30c6390e521082982c47f2609597e213849aaca31f9c3f9904b0f12468cb28565d8fce1fa4866911b02ca596e27987932cb30f8436f53f189164fc2849c47121264552b2bc797067e0d82b2ac33f02e14a36279928caca70cfc8f246af8b3e12a43df86af090e463ab28c1532c9f0cec362964d82e20d84b25c27b063d59261ab9647865e3902b22c33f02dd4a662239298a55f026c957483b8946195c0a7883aac870cec80152b788764ada561c30f06162b0ab20c4a92c7f167c9275623861a588ab1ec3c7055601aaae2c59f2b8958ee5af830d15a958e65a8830d158d58de2d0859f158d58be1c3962e8d570d0c355531b82364c6a94cc4ed070e167c94c562f894613b423250c3891205ba355c68d218611fc35553dbac5e4f6c5c35635982a48b45c45633a12a0522910c2ab0b420c3c9104fd79fae58c62b88396a53312a494c562f85824f6c32b8c12ac5b12a4276838708ca1a8c1dd561f8616054c19d961f08fe2ac2b0fc33b02a60c2c8018ab12c3e1e62927c68d02a60d24363924f25ce20f441f878b0f7e1a9c163831cac57032c19a56298616464ab13c447241d225644a8170ac4b177c7ef529988ca1f6481587b3103a4a62b11c5a10d511aae51c86aaac430cec88a8a2d06bd0f662e783d8ac3f1efc9825579867655e2b0ec21d063d586e1d19106ac33122c88c43f187460f1c223882b106a20cc3e387c50f6a203420e83f1243618ec060809700c60a6408256178a661852844c4ab2111579632995e4ac2b046c9bf55f9a4b2))) (q (ReplayFast.packedGroup 6 0x1aaacdc4af245a2d645a994fd0bfa2d7c5a8843708a22c5c5aa48adad86145cb5c91cf0b7222b4acd8ba113ce40b68168ffeab3716e428b91cf2d725b0c45684a707161114273959b0a361fa43f590cd0f7e27ac0a796a717761a34b62c59f2d6d5a9e0a784a709ce111428d87ed101a1fac3df87e9219a1f9c82586cd0d3a167cb5b848b02de05b419b96a70e291ab62d2830d0d5922b62538b5316ae1114273933d070e146c08d87eb24d2497c4568ab8ad87145cb5c84af074a5a6ab60d24313c95ae62dc8b97239e16e4b5c807b2c7238cab5cd6b90b72129c0a1811b2d814efe25384e50cae4efcb1156c193ce29062758a40ad735ae48e781430236139c25384490a361fa4866934b0892050c08d85b92d824acc4e956c18b7227aab5ec30d1c655ae6257814aa39f473c2dc96b917460e2c9168bb5070e5a6cb1083991c8d5ae68e796b900f65a6ab5cd1cf071648b42dc96bd2d72050ab5fc493029522b62d288ad07855af627584a924a21fa486696ab02855ae608d89e7267a27aa8e7c5b9172e2e441c596b9245a2e547ff87e9219a1a84b5e8ac70b42473ab5ed6ab24d1473e2248b951ffe1fb44068ac7033a031419591cead7718144f456b98b722792b53c5ff2d4d5ade35686a705a6058ab53c2830c715a262f880bb06565a8ab21c0cb1759577619595d488ef417423b5501853e5a9a9dac3cf2819451e2258449172138663c5831e9577113c724419d854e06722dcd3b50b722aec2cf8e192c8612a41c594fd029e0e9493484af02364e5c19f82a515620d84185879716fa43348a353b59c32590c2dc814f074a49a424984b3095e046c9cb93b52bb91906320916506bd4ed61a1816b06aa0c0415b86c72a4d23964728211242f045402481349c33386490b5179867e44fa70cc38b0b72590c934811b272e53f4934811b245a053c1a28e1905320abc1b087950f2e1e2486691ef02c613c4b444e19854a38826cfc14f22f1218e03183c08baf1a6cb0590050ddd16e6b218abb071616e443185d70616367c512868d0686463c40d912d2555175eb218d9f15760e2cb2185b910c605ac4ee922d143238ccb109269024e0e9424885d702362894435886f0b3e12a4aa9883d108240ac406955b140e1f8c50886050c720a6470c4d9f89660e92431d4fd0b3e218c4ee830b074a12bc50c833f054a195c51c4863a9fa48b49349621024e286408d859f10d621bc25483a50922175c15296a7142201c43f180cf140e1f3c27693b50bfe1f6440695fe8fc7367c03845d790d621bc21b84411422540403845b987162aecb2184a91c6a1fb440687f323461fac92f87bf0fce412c225859f24d2046c0e986d7074a12bc0a9833b22325acc0b88489091604e409b83c107761a9c016837b0abe0194395872d0fc6175c99e84e5054a16e4aa745d790c6175ab5ac04b06355ace1548360ad63091470f56af8f3a4524a46564588965912b4fc82706c138d622585209c335a7c70c83551c695a7e1d2849324d20b74a65533990364ce441256678af20e72aafd55f0fcd59163f3948ca42f05ac90b5643ad362aea87dc59f21f54afe23892bf22a958f6222962cac370e8ca4687e70f8e4caa558cab106bd4fc62d28e54915f22bc3ce4ab195624fc43cc50c38a0602ec2f895c095b3412cb224ad78bca1bda55dcabb09660e9455d838b09fa12cc2928451086e53f4a54961b029e2b5c18794a929fa13f42598525086e1144b0d814f15ae13f4259963d0a492b5e5708ad915ae1a341a186050e06210442187cd0eb6430c94a563d8966052c08082a11e81586e50089af19aa27d44fb830f2c7957765c4883b1829533625387950f3a4ce6896914926710c1e0d281a1060d45963cb90cd23dd44de413835ea1fb43f43fd503b8556168481d4b618f3a12ec4574abba26e4594185830f16c62aec934966702362d842728fff0fd243348a289d4a2cb44dc0a9833b22ca27ec5b1883b20062ac45ea879908fe122c25787bf074a51d435651658676054c2538a2d13aa587cb2186490cae1e5441389f90f12138c25c84af08de0c741d2906722c944de1c5922d1c660c3c89b833b13f62f5456e84f124d24a7608d929d228944de19d8153071648b489b84eb2cdd44de253830f10b621644fc89af299a13947ff92692c420e9415287e90fda046c09384912056203423480710d4654041eb80cf086e44daa66c9f9299a27daac1d46f0c7142263249088a5270aac2d08a389c330d6470c474b8e961fca3c1d3610e290fc6825911887170fc4352961b17720e2ca5484b3174e2e6c0a59583028d0e2e35283f12c362ee42518bbf09ca27c47ff87e9205647ac5ae8b9b2d36167c7198e5503a649a41d283110236124c3c1846908ce4a4c3b08655071606c46f952b5820a046c04b8160a38f132c3874b158c2e396a1f8c3f129521a9495a96af0ca22c545cb84a309de49bc41a87db238e046c934969aa56b5abc25184ef0d4a3ffc3f4902b238e046c93495dc962b0fc4a5496af094613bc352969f13ca112c28c92b5162a1faa86bc6c509de435ab57c3f10d4a52a4b0d8bb513d6129cb3187e9219a2e54b4d881f24d1586e25786a5074a5776b4d95778d4216d4aee8ac6a6370e8c1dd8385200d44261a5817096371fa4866934a87e31a9458d961b07e22e845c8859f0966) (q (ReplayFast.packedGroup 6 0x13a472446718ce212b481b557b887a55eaaaec18b2ab94f0e24f93c2aab7129cad645c387ea170aa71c4a12ab5173e2e795cea61b12a4986535189524d4258bc43d162d4d7e280935ea8db01eca71461b8c3651b2331c1a30cc551261609448a9570654a5551438942450ab26d6a50819449e27491272cc558e62569638ac8f0b8cb1dc6430d0d58e633690d0aa4b054c896904b0d8e5492aedc58d215956fea4a8041073a15d435c524da49a1e52a90c7e72797412c89687010e061304a90482986861e543ce8829225a45249e58484ab37168caa7558984e656fc1364d278486349aabfc6930d7555de32d960eaa0315b402481c487274f3c1c981c4a85b0e0c1bf8412a7171b0436f53698c9242ea9b2c60d0c1e435299cc3ab085d2b2e0658aca8623112c188532589d2139460b531b895a455a97ec34b29494b3625393389f3b3e741db8f9ea53f0e1c94f526789d247525b9c44316e548061e98094a3f717ac9b051f588b64e2a4e0c9c1108547a62cf8630a39f39e475f823d1a5d46de29c854b0d09466e27490baa0f30694ac45007889e3e0e1e784309df71b1427496631d73407c36f47a7861647a23a0c7410f4d39263628e1d8bba1b7a58dc5dd1f852a9e185919a93834524290480b8a222a9a3ecc39508e11e163d187fc8b73087c14f8efc8717195cb17431b8d3a0d3c38941758eb2412c3e687e72859043632b91eb236e1aa2035c80b00d503260d38eba80d727042dc806b295204343c28b5902ea2ed432b80c90b3e12a41c5850324d2046c4f6814f09e247ac3ab87d30fb21f7481584870f8e20343a8881d0d5247ec58d804b073a04d418d856b0af2045475c82c31f052c6e58d915117592c6e2209006938316e403594a9021a1e145ac8175176a195c56789c12c4505d625783a50d4204340a1812f0b721e1403594a9159e03242da8903120a3bec2cf8b59163605d45d6844f079e041ca06907882eb16e403594a90f0a03242cf8acf074611040ba4b1b817603140de81a7054e0ad474149c1903a40ac8f589ec8fc713ac58d851a8f0b1e1408680c909520e2c03585030b721a841d29269092212bc08d8e1d0fc6025c2cf844b1382113c1e792bd1c9210442c0960a9383112c2cf84eb095249443f6880d0fd6497c3f387c70fc6025c28189c1205a4b345aa83850746401a70ec9d313d6112c959410d821a202e03d8785ad360322086c38b019201aca5485b90f0a167c0868437089e2eb470e96891015387606483a300d652a42dc859f159e05d6151964c821b52a40a1812d245a140c086810f15da0a641e796a917590436a548905028604b409396bf2ace052c248848f091a05ac05d80b3018a008c70e817500c204340e582b49c3b140c0b586cd02b213841e78bad1c331104a8047858f0a050c08d80c9095229026bac59f2a9d270625485031756167c98d48ad9c3220f23f1c4eb138205823c2c143025a049c08d96bf029612441c5806b245a03242548503295216e435089ed13d613942cf844b0a321f9c3f487ed0f8e40ac4068467070a1f8c3c2844f13d20e8c803844f13d252a44f6844b0176202ea8080c48fc7215cab396890fc60314a8089e88f0b27b422585b51fd11d5e9b4846882eb5afc02d9646819316e40ba8b9500d652a45cb80c90ead0c462218b92819316e40ba8b9500d652a45cb838b0a061a844f2831102360474090926902862b1c2da80750b4203240a384910f09032647788eb07b6113c074810101ea2e4c6ba8e1d1a3201fc06482a725111e16724844317260f3c57680dd085d0c465cb8fff0fd240ac86682c109ca129c1ed846708d205842af8033071a1e9c3c295771c66074c188475796a240b44f24175895e0e942dc957680d716e41c588ad02ea12a40358ba309fa12cca7e8525175210dc228868d173e0e8c302957f26c901ae0ba806b0b720e2c3ab84fd096653f429283a5086e1144405859f162e2eac0a5814700c6046c9e0480b97762b545d981470b4a0e8c08d92668eaf05d403588ad0b72473c5ac8bb5033b195c94c417580d616e41c5850d2d7213f425994fd0a4a2e745c88b9508a22e4c4f2814f09da0e9456385a1074a2b1c302843702ea201c90041758d8e57da035c38b0b7222b4acd84af0a020e94035817517462b24a7e85fd061a2ea421b84510d1a1abc5cf87cb107e4bf20bac38b095e01ac1d285b9115a566c0ba819d0bfa10dc228875710361f1c405859f162e2b2c1a58ec7854647d2405d5fd17651d5e1c585b9115a566c25783a500d605d40ce85fd08a210dc25487570d1a1ab458b8aca8eaf12bc035838b0a0205d42dc88ad2b360e940ce85fd086e1144916963b264a2eca0cec4a9033917461d5849a833b2b3c5e0830d2bb505d61c58501095e01ac2549481074a16e4456959b245a116435085130d9a53f434e951512062b3c4f6849b0b3e0c340a783a10b6a111c35787cb101657f40ce8bad018a0eb41d5817510461ecc1e083bb00c60e1477d846f0046199c33b83d70bce153c9b082250ba105d62238acf061a12bc357880b033a03143ab890309521164b3c86ad0c92122c237915520ce0e6c094857100463ca41eb84e1012209c414c95ff068a07440ba8291051e3b1a035c4af074a0e2c2dc922d2d7253f42fe8b9d172210dc2288b93078e2b1cb1c85a10546) (ReplayFast.packedGroup 6 0xc62bd2c33706b95e8e23f9662af4315ac35956cb8852185aa6dc34529b50bb62bb82eca38f1a448e390349fc306940d082fe9e3f1554b654ee99e1e3b841448d8e9dcf3c7c1448ee69a0334047fb83b71fc1366677482911b3132d60168cb4af3f159c2f9579d9f8a3c5cbcdc28b1dc9417e163905eaf3313bc32891aaac771a5425a923b0d6e15a4b1d57978546182414b5795824e4322bc9d3d504da0312bc8d54112315e3e99e811b21915e3619c96b2aa771284277953b2c1d5e26bc6978888bb117415f51178236445a1f5c3eb0c3a0eeabc5d78d14b55e26bc58a5c91af235cbc4578daf1a2a7c32d8a92af1b194c32b8a948f07456c3c1578b8ca2295aa89c5132a2539b611e8e6cad3314ccb4c5571aae22f0c5db865b16b5016602c83b0ad171584b45578992c6238c32d8982af0f12cc0c883a4af0b53341b057838b9a50f43865781a78a0e7425685b4a7b315c41fd8455264e0e5a800d3d920023ecc30e8fb4a7b33edc7de86291f814f5e07b80e102f53aae75593d927ae3bc2755ce7f1d5608dc739577f895a14042c1577d81aa5222bbdc65124de49c4b3d57799f2e3ac40eb8ee4aeef055c0bd4f958d1a5a5cac94dcd9f8e1a8c7df47b19b9a1ec47ca577584163d4abb9c34f0d3a42fc80a870eaee33acc2b4916287e3053c929920d08fe0fc43a3520d89e24832bb7c1870a55417e18a905f03611e163c285a6aedb096c745576b8aba0914a5746fd8f8e44b494a84870df95da634a83009c3b13dc70e57678892147abb2d0c9202600f409a57638a66161c34386b8aec348f487a9558aebf0c9c72056fb8f125d5aa15c351030a5164b7d817ea03f407ca15517f894e1a348bf56f9adf205faa93c6c702a60d24a93575d896a1a54287939503264434b878eb32026422c2638569278a0c0c10385b0ab6b56d4badc4cb2e1d5d660a89586ad935b241bb57578d8a561abaac6c520155d4e7cd83671e81491636092449553129c55448af915e0d8217ad26f02360adc32482f4ac97412c3c4964b2b9d40ee187903aaea30a949e6574584e60b9c13856d1830e12ccba296d0ae9f48f4ba6c8452e97468cba0574980be0742ba3c4b1266d5d16046817cae8719240d75741854a42e29aac32f1f2d2ade1848ab6a5f31b149aa50a7a026432425a86910d9a48448e5923b0cc219ac84585810a9e0c0c10390a6883f107c3f352d7894e4b5caa948298f2a20a4413912d08fa4be22c1c6f30d6a1adc2c192588fbf1f7cb9fd5250fcd44f61a193cb22795cf68a487faae7712340a45095a12a4afab9cc6730ace1ad205ec0b5017a008ab9bc43b28565b5c3f357358d221c4ab99c58720d15cc66d08e3f05a6389ab97c56b07395cb61f183b5071914ae259852a9efb08c42fb481388c64204409865c9d5f08c41134e8d8a7a16c26e2cdc51b563abc1668e8c9b8b3df46e282cb1bad3df616a82c91ef95cae0888124836318f415c40358ac20b5401a81b0ae0700b4b818066ae53155c0d8572783ae06c2b92ce411c860d9c71057238e225c8626f8180ae3f15ac2d9571d83221f52b8dc04b08195c6608d910cae2f052caa2971581d25c4e0aa817aae2314fc15f52818bb613dc360928122d21f22b87c1930fa951160c180d102f51d060a9913e8df3511472145bd847616f232fc11108c618f409286f90cbd0e4609287410721372e6e582cf05923dda6e5cdd30586372ab86ceb11bb20b247bf570b99ee0edc7d857098c4a18ac7fd55bd82260562851d5bd21455c1e27284e709d62812b82c19f03420842b81cc61032d5c0627a84f717e94ec625393b08fc7129c3f152e5829e4b923bac18f2a3d14be3b48775033214bc15c56ff8aaa0edc00094ada95a0e32863c4a70b3e146486386a6adfb20d48a49388a2bf0614348915eadf7457c249808cadf312d4046c14b028e015401e808cadef00fcb7ac56d03855bce934807b20e60842b78c45f08b204d2b77d6ef1ece188c7b056ef8c4e18947f456ed86ea0acc0e8547f8d1a1b1c1a3947eabb3152c00782bf026a55a41804145895e04bc0a242ed85da5762b75c0512dd3009c033547d811e08ba693d47d1a4d0f0623f848907812abe2578aaeaabf557cb73517b8fce1e248bd831ca49b1b041a1814f227e0d84245924cadcf129c290441f8f8e44b420f50898e8e20ac936926f02364222939d2731ffd5b9600881d0adc70b6c12896cf057e0064ab656e184a2089ab6fc1ed295d5b7603f80a8adb739f474c81e11cc136a66d482cd1d3d51f6b6d947d047e3572b6dc24504823512693ceab1a4e51f2b6cc58f1605450636691408b9b173411456d78a12139c9a256d58e6a554a6f1cde31f460b3c76156d388b2117434352fb86ae01aa20fc421083e121c97d555d8d3a08bc2e6870ca2eb1c048ba831ea3430354aae818b097f13340bd417382e605c4244848b097e130421191a10e095b460c3817ead9f002c00482510456151415f56cd804e154c1f496cb876e0e32b64c4b52026432434a923b21a2422c10794df06055b1e0a7913ea01f403c0aa9544ad87176c71d56b98942444ab53c47d21ed5a962e285e2ad37063c1d2405782960dbc02b820303a159562759250ab9f054cb2a48978d2a559a3efc1530d8e225c290464f8abe193c3ef41758eb205d43e6847b084156b6274851ea06f))))) (q (q (q (ReplayFast.packedGroup 6 0x37fe27d970e9bfb1144bdc4df58b7e585c9944de7a8464f3a6ced06f2db135ce0c992b92a625c3c26591cb0d361a44bb8954d28a611442d88615056649a42a2837705d61a1a68cc14f269642dc0b74d1188be4ffa65dc0b92e5d32c61818ad9840e537a409d08b06051ff66fe81f11bc91ea617494508e8b1d1479d8ed703aa3a5a3a2c7451d020774732474583ae07a4767471f8a7e1a7c15f83008d7b06241ba465fabf610f424483348cbb00b478f463d869e0c122d9c4ad0d75169e76c81ed1d9515f6348973527021c3a2acc04b0731154e00e802102b247d22a8c5690cfe14fc2d9452fa86e51443784393832a4fd2034d451284a06f201bc56b263900a610f8cb11bce00dc65d83930c7a074c0fe8df500d2383402682310af20714014839d20ba0e3e27f8aae80530b040268579073a1184b5a82e31b3a381401481112e5614bc39f4069872632c46f3863d041638440fe8df50afa00dc2a981d30ba6382465d83b7005a0e1470382310ab201a470a81430d4601242a885a71a221ff43d1838e8ab30b9c1748d9d1c2a1564840463d9962379c118863d009206f41738e088c7b00dc0a1455985d2385423182db1c0a1c7c7034393806e32c46f385d30462387c56c80451c120e4c0de82e702850e4e1188cb11bce380c704839320e615b43158e10871f00b41db838f1e3e11841ed8135003242921c9c1d3046232c46f385d31c3e2b640228e09226638542ac803719763674014865f1c1a4174b33840508c20e4c16082db1c0a381c088863d024a1cfc3a2852f0d7a37d432e82012fcd197e01481d3046232c46f385d31c3e2b640228e0922663854231865f0f561ccc703871f000238141db82db1c2215b49bc465f805208c46588de70ba6387c56c80451c1244cc70a8559210241d41db85e11c2215b40e282c105b6197c70240379962379c2e9823118a238442a987a91c3e380c56c8e09006e07fc6fa827f01ba35ca01bc231007e44cc70a8e1f15b231447089055037a383416082db05ce38146ce8e070c7a00dc3518813076603d470747a99962379c11885d31d1633942bb85791c2a383407997eb1a220b6c17387a8998308148c54cb18476385a034c23128a215dc9e7937903a60094026803f1962387c660977503fa3464bf48e4f1bfe15f402980690e561da40cc4d19847a38347088df5076e5b3468bc0531a1f1eac39980689963074c1188ad91a36345c658977503fa156c68c8d0f076e014c034872d0f46177c1c657ebafd63452bf6c4631c8d1ea66ce8e051c0e118c019871f0f513306660823d1975339601f8ce49c5f01048b347ff9c2e08e46f947859c1208e46f6455184624f4483982e70aa215cc1189775004e012471781bd03a607f43c2823d1c9e5fa46ff857d00a61ffc2d347859c2638447068df52d9a0edc2be8784afd3393c1db8e449caf12bc2374e2f8462012472b8e2f2fd615cc0e0820b1c4e38e43518e3e9c5f41cc2b685731c5d395e118823d2fd23854839856d1c221a8c7034e2f9cae38bc72757eb9c765fa611e8e08afcf1a8c70857df9a3a488e71082351c2d405616d9014a2670ba49e74e1f9c3e090c11e8e029c3f384c11a8e1e95b3344c68d82371a21251e9119740928b01ec8094943941a2514543814f1286251c56c8bf109e220ecbef8bf70ff61f9c3f487f320961e2486691a3272e059408e81212fce2cd404c814f067644641b08139046a44cabf3c945150e250c4a382312b9e446403f813925112b6656c97df86ae25145439653832201aa56cc945150e2b645fe922d16e2594c5fb4945941a5f7c5fb87fb0fd243342758949128a5f9c5b897e523da2baabf3c1832fbe2fdc3fd87e920562b645fe8949128a47948f5833717e2498c2808144afcb060c887962124d2046c093816300460534a2257df95b247dc5fe4ad9941a2b645b8830b0ca65f7a56ccad92fca2fdc3f7920317e15f9656c84b30fde051c5f8811b2ef55f8e0a784eb2d3d5f8639d80a8a4934924b3e57dfa4de20dc8d1871695b3064456c8183150d2b66bef8ad917ed5f7e36b847f2fbe5f845168bf6afc31b5c0c886a4afbf1a940c8830f15d60c2c5b8848b17fa13dc5fb807b0fca2f3c5f88651218d2b660a787fb15b21f9abeec3432795121641e87550d8e121488c517b82a245eabedc3a3259d5f3ebe794e2a84b0134a1257d9a642137c98857d78d2a12d440bd23b102e1adabeac69d06095f4e159807b02094b3e30592cea9471b1c380441f883e4e229d2c4a7087e4e94a5187c70f9a1f9c420851b09724b9a9d2c4a70d1a12f425b93a4afa31dcc3e856afad5e0d8a898d13106c14bfe36792fea7374e6ca1852d38ca24b4abe7c7d30f8e4cfabe6c67526355f2e0a88792af9304ac8aa57c78a021382be2c1832c914b160c89326a3af475c40052a79ffe048c92b4523896613f4291866d2932486409791610d6a1a4c953856b07f64b12be1c1632f831d1c866912d0fd21bfcbdfc47d24a15ef63379160af7712d480757b9832214aabdbc07902915ed633a8aaeaf6700fc0a157b18d8e4774bd7c3472f5b20f43c59758af5715a49e285b0ae2b060c887971523695ea610f8e08af4f053c3fd87e7209605c40618b11027204dc24487eb24be1fa481590cd09d6209c9cb835f06c20594090963d053a4a22714c31f1c52) (ReplayFast.packedGroup 6 0x52644b0486186a642f2247c91d12a206448db8959091e23f48018883068624744a884b30a1e54344a98861161a23543f781471296046cb4a924b12ad2c3624788fd236e25648018883068624744a8837f10762c34b0a894aa007218448e89510a1e12ccab5869512a6400c4a591b712b2123c47e81872aa620f486684f12382051a801d1b712b224744a8850f096655ac34a8953091e23f40c39553108a468c19e87ef200623528dbc91d12a228b62599514923b24744a9848f11fa24c6a69950c923b123c47e886108b60e043fd84a70fce1fa43f5904b225a40ac92f955312b2144ca8984af1296247490189570d9a48c44418553223228b428184892c7a24c28b8c4af08e1445e25392d2a20713e4a974e9f8d9a154a6e4c68d27351a0619295c2891f37244a8868111aa3a7c4ab922d22b2252c4ac848f273a254a74fcdc912a21a0446a848f12a60dfc90191851296192438ac4af0e29372634088d5091e254c0c99453221a21843f7895702365dec4a546819b92252c340954d12a11a062a5848f0a720b0474f86810a02254c1bf84af08e2471443050b782a213ac8dc4e9f86fe3a7c2808e569d3f123c4a9837f2a6e25449f489569b93123c4a984a30042152c16082bf1b92255c27786c5222e2184247895302464f9488689509ba3369ca9582c505923a7a6e4c48f058211848db89530cae003c010853910c204d40918dc91ba2375c1618329038a36b2247d50d091e434432490b712961a548b88951093e440c46a90cf10c145c628784b12ad544a610696f6a207440c441912912ae45c44a891ed8a1e54328b8d4d52a822562894d1031106218485b894b09e219bc8ac939512b24dec4a851038312150400b8695069a5bb418250818d2a420285bd54d12a20dfca4c8957095a116c1c086952102220ca6a951312b1420628a956aa0df135c268849a8f3f12943cf4cd9899a336280cc60917651ea612d87a89fdb14042374f99814648ba79dc24b05693c7e02482e703793b66168968a9daf12c43594ecf87460e1c80c4ecb8aee591a74bc25105b655b2745c24919c93a1e02481c09d0313a4b7e9384883b0e8c1c383c72d5a48ac20e4e65a29256b2416d2c90ca220b2728c6c725ce44bca184e47acc611f49634dcf9ee6373a70fc2b306dd3856281880a9c1f274455d8e0f018a272c303923d1082210c3e6914929125df406089c70886528421084b72905383e1a08abb0aa2272c152923d108621148a491a31c1e26fc1ae830b061227344a2810a9c1f48b44e484e51c1b14644e1441f8886181420f4ccb854a1cd25a7c8410f9a4cfa5a5c66d0de52d1e0c894fc8baf1b342eb4b41832214aa59dc59f2b012cce1d184410c0a506c97a4b2d83ae3cf2334c66925fd2cae363895a9653167c7284b21aa4a1d1c8a24b0d8d1a0c2c3204abba46a15424e7c607139d29363038a4c956f0c9c8814a4d8682273e3638734918f0d04ba848c380120712460c30b1f2d1c5609884748aa32adc5a38b210e2a293459584a50aa22d048e689cf023629022a8c8c10c922adc5a38b2b1642118446187e920564f0c08d90c924d22d2c2a893f10215230e55b8fff168d230655b8b471656129438a8a4d1642054c4608b41239a273c08d84eb1d0d230655b8b471656129459088c1166611141c3933d2f1e4e2408d8b4b0fd6050c934925f00c6562c08548c19182031455b8b471656129438a8a4d1642273cb2a92430fd62d3c92f834f22c642fc5a5902d0b3e112c58688c300c601ec90d85b515762cea461cb4b1656167c46080c50e2a2934590814305ba0b841bb82b3021616d41a28ccb1f311c565958b21118203145948b4f06a205fc06a8b3b156e2d1c4e784eb118e230ca14948116820304a2c84df22be2d2c21f83a329221f9c3f487c7205610848f585ff161a1c54096956896532304062977d156e2d1c4e784eb068e1b1c59d94a510864524a488b2a964b5f748944b21831e23040624ab7832214aca548b211665230646089ce8e530e8c21c82a50c1257fc394929491830d5c19888c7118623045a58b2d168e12cc0c894a90a56594c5998a4d088e5c5c71b48c1964a38345a38b0d09d623047078a4d0fd21fcc0c190cd2346451455b811b1651383e5928b4724a212945954e0d918e230cbdd8a4d164a23045a34e0782625f32596cb4b165a060c4608a4c965b1fec3f490cd09d6451408d91ed165349a408548c1939e054c19d84eb1182209c7f68360918323045a084af16520e943a390cd0306412c3f48a4d118b494423f91189183231446388c111863ffc3f487f3219a468c59484b516962cac19c9003161a273cbd397e514992ca603d8149023645144e74b25832212c48b88b330a562c869938b4116270e1c2ac8e46960b10f42ed86c12716181437e882a916f4f9caac48b590565562295c8b5165a14ac0628e07165222dcbc38fec916f0cf4b6a48b5916a52a459048b5a9fa2cac295833107b62c4a295d4531656270c7038b29116a22dc2958a430a4e2cb4582882b225a4b24591c3372da12c1627b926f23aa55643248651160a2c8459284fb155d14ae4e19453165613dc7038b29264e14ac3ea8b2509f6115c3288b210bb611449b58b229c0f447c595903509f649ec5904d73896635cc90847358e6a1c02702c3532b6515662ac92e30285)) (q (ReplayFast.packedGroup 6 0x497c3f4911b219a05440b188b51c9249bc3cf832511ad22d649689670746167c1dd84631ca522ae90189348c23123c0d6888f09d6129c221851b0fce44b44539159125e223c24784eb094e110c28d859f0746204caf387e70fda20343e385470a8218442a3801d045e182431c842104f63c8a453c6c72605223e44781ad1026123c45394532206219c4b3815109ee514c4b381932e1e13ec62388b71269229e0d69453114e13c42778876914f06b4a298457091e1424453887702a228b44c78959260620f43dc83c71619229e230854b102614e40d694530cfe19440c98e5c911f123c304886f111e25e427b86c502a2204c2478509114e25848e0893b087a57dc45a48a7911e25e4409854b0a721184328867f2bce517c7fc489d8ca22582447c1ad091e0dfc8ac8981111e1b1c9818961107e12bc91685010f7e11bc46f86492c465a6c452488f90de151c0d68813091e150430889810d8e1814981883d205647ac46f83272bce517c7de4885a1ea1b7a440d11b219a13ac0a886c527525cdc36f83e9193d211e0c783748f83063c1a683748f3f154490188b88ebf0d44a2c46598b3e168444e464d92d219444c745d589de128c36285318ca220e222dc4f724da0fae3a88837222906b6409888f035a0fac280845b12e224a4252837f095e21cc23884eb0236495c71a445b891e1f040d683eb0a020dfc257922d08de192422d84a7088614c42ea859f1136557c49745d58d521a9c185868d113623a2298c81b104a44b48a495530ff6226c43d445b87d6204c44795e728be226c3af43eb911e0fac3e08531091e116c304881328b61154af385d50b3e50847f345d5a8b61154492891f12364e243f387c7091e151c2a08615067257f47e783531101116ea2d8455091e0dfc2a385410c223fc47ed86052a050fae3e0888f0a62204caf3848f0a8e15041f5891f0b3e116c308865912d1116e3e0888f035a14c428183eb12c22f4422d8515123e167c1bf800f0706008400e80170d9a47d48ec814d0ff613ac3f490cd02ca1e7c989445b92c2221419d87df12d2144c74f43eb8f82223c247845b07d6249222dc88f0f8206b4298955b091e175432684e5087e146c3f3845b225a554c281837f0706167c3cf8413081621ec07c91b68f3f174c152954e88b71f0444781ad0a62123c326843f2ab6146c3f3912d2aa6140c1c1845b0042007443d815929a65062326c88f10dd17560d687c1111e204caf385d528be19343afc5470a82123c4c086110cb318147fb464da9a6140c36692850aa517562988599a33e1fea298c813091e25c44b183eb8886467c9c4437988864e243f5925f0fd21eec27284a507460f1c1c383eb2c3506b644788132bce123c1bc88fd0f3e25c44238929264a260c4b18443283a1b1474087e911c6433488d91150dbe392432c864d0baa22fc45585a30b321874453853103661d7c0d694211d8122ae1bf8fdd08c649b4439479f8a9614e4447881311fa19fcaf3879f28be25e4a9a89608f3f152c29c888f091e204c3e088fd0cfe579c1bf8443165224b44b3859f27123f747fc87eb08c6235c92f8ddf0f3e3efc031837f05ce3e7418788ab04360abc1984b29891e1f0444788fd0886556c274919f0a35254e32890d70fd123f6409848f11fa25c449489830886507436284e90fd2446caac86df1c9224f42e988bf09fe02eca1648fd902623f48e081511026579c247845528b6328c7f4945f0b3e24b448d86c512a523f640995e711fa13fc43794712a2211547f448fd902654ba447ca2d111d22de3628509078e22da447c7c11026123c447898b2e9a23f2447c5470a82184440995e7091e4eac44786050322594c5948880911f594c44753ab8a8e150430888132bce123c1bf93ab125e167c7ee818b27de4c9ca8153ab8c0a062c72d539d9d7e35b411c8f2aa7370cf4bcc539583164fba9c0d0f5271545ee19c917aa5ff060c3f752e3830649a296dcf171ea208dc7e152d38672561a8e0c4ff2a5d226e22d8381095e544a3e0c813113624143e0848e9137204c247889b088647044868919252b1a34917c6c7094e566244dc813245e123c44d9285830646de2a385410c2a5f6244dc90d113616842218513094e116c1c085210fd623c492f83a30776544c25789012a0a480c48a86cd236d49ee065937ca45f4a1424788130f822414221927b245e2452942c48f1026151c03d837f0a82246430886052bce3404478527b921a129c03d84e90a361fa488d91d5206e234c06282af0366579c10d522faa2a124ca1092968f832434a5488f509660644bdc9327249610dc47889010f822452915d37f27a254da8e2c3532e4520e636e911b107147062758856a3730d4cb9090aaa36f140c2a94dd188c63ec26d4c49f25b5369e6e88da7058e0b2c6d4494ba50a2c42498c5b10d71204e8f6848f1262252c0c78541200612d434a90c92bc6204c8685003896a5a6a4a4c4431292263c4ac887b02a25b5caac8479203d252e482837f20062454a4c890109ca252c43f937b2f21400e48288f1094a10fc42b900309d2146c3f490cd103e4322801c18310fe4904bc84b0da95225024acc6c70d8a263a4abc183128923f619e88fc92a710ecb6b87e72b5925460c1814692971454a86491da756395247ec6c7294923561bf89692932263a441c37f12f2) (q (ReplayFast.packedGroup 6 0x118432d8d92903f3c2419c81b50d9a0d5c19786d309963e5c184881f143626e434e87d52ba60c0c1ac90e503fa3d4240fcf970d9a1afc27b8d8b0dba20d43a7881f1b271a0c7e3481f8da61b34265881f0fa9362e16982c71b0f49b49d197549b07144c44b950d270935ee2c583b095df0cec4cf47b18d7244a43d84ac38da61a7444a84d70a2612d418281490b1e01eca704895aba60c023eac4af21251c260c3817c8dab0124b7a45b389961f520dac5b30e1606d22d9c6cd06720d5c1978f9706b2225436986d51e8616cc3838305217e07f4ae98ea3059e37522d9cf431f4a362c76f81fd1d460b3c1618dd52ba63de20dac6cd06ae0cbc7cb8359112a1b4c36a8709158651f40da80eb1c7a38241458dfb03fa0be457741b59e9a3bc41458ecd05f23ccc16382c505863d3c6de8e7f27a2563c0da82010b652b0e366832f0da61b545618f4d1b060a3c1488ef11d9a068caae822905f2073400e8f330a9e0b0c0da8e7e95df37b41618e2295871b341978aef1b262b0c7898ee303fa0be47564aef8d9a0cbc36986d515de3bfc6bd828b1afe5574114824924fa361a77fc1fd05f2361e6bb82c31b0d2bbe147829115863b140fe82f91ce60b0c77f4ac38daa0abc11443598daa0d645618fc504fa0a149b78f1695871c2c7d44895a6aa4eac3668357065e1afc44a8a3b02a20ce418482a11f161c2c7c98f390672389c1ad80eb0f2a4f9c6c44895829e0a9419d86cd112a0c24561941709ae12d4a8986cd01962bbc1d597d6912b0cec35f8f8b112a0d6c38587951f264f9e3c4828f063d3b8e144828f1dc52b0e1848ac315f94f96b2685f8a78f1e243ca53ab8d9a3c2451386cd10ea21dc9c2c6d30daa135c28984b524764ccc9e297d6a6ab1b3419c835306ae0cbc7d44f0986161b341ab93549b170a441458d8b28fa3c229b7c22f011e365a22ec45f08b94d7e19d9668892f125c18053258ad60e5a989c58d03a2004430c5303892e0c0a97bc2130b4e042a972c1ff29c14b46263848d01f603dc2924b0b96161944583529f8b7e1852949c48d01e603dc0a5529180a2019a560c6a315813d2e10194de8087010cb78456f8dd615ba782c4d508b2131c57683989ceb1234ad84c6383b200ac1678c632e4d341611882371a7641cc6824d459e96351411e8ef09a735a4c69c82351e0934f6b498f3e9a5b34b411f8243046a39d2696cd1f1a5a08cc69e4d1f846e090468f4c5b847e090c62d494392862ea22b7c56f2da54a1629985350c2546a625091a8a4af046ca714dab829e505a4a1c94317f533e6b0883548f631ec467c8dab05a2375a922cb9b070e2ee2848c613215a42428fac3b3129146de29084e91d7144261cb93592f41435e9b0920aa0ef13a425393c725ed3f9e89792f69fbb1944b174d63870e358a414c34310513f6e01696fe9ba3111c6e847df86761f7a4a4c03912913e7601394c89eb3063cbe94f238d3a5e0a76cc55b2e5916f634897708abb15742de4ed7847e5b7a6d4c4e71b513b4622f95649d6f095483b4e9f83de3b6274bce671d2d3a663488ed69d0716fc8a64cb580c632d2733c2db2d9d398627597008d4b1b5c3524e5faa5206b271cd52d035938d612e950e87b309aca2e409381260f62338c4ff0ce13746251929e8eaf128c3ab4d67861e4a4a692c5092bed343621e957c80db10f40364ca3895e4d7a356c4a90d59327e25894aa988f13b49684b3389de4e12596c4a51c692ca631c946f27112c3634985871d6516ce2d98686929713ac4a54a2d82a613a4b4f4969a902498a4acc32706520d9c587829f1c4125262b1936f032d25062ae8ccc925f24bc9f0976a925f00c41f380a8925b0b7c08b9050925342a42e449259d32079c730491f8482090c68647d989fe1f6248dcf591ee123f674d82431a49169e2d388fd2db607740f28e828b4f246c2d381e903e23b4248dce611cbe07dc73348fd83aa076c59648e999da076475048e38aba52d246bcd671fde091475b48bf9cb6393430f8e58917329b4533865114d522d6af884fb29e522ae27592e4914f0d04922489d896a06140a5488f935204d2440c7472419204e257969a8f9722744bc479f89264a5a32cc5a1054e18e21f6c7cb107e2cca0add33f0f921eec27a83c70a120e1cbe7929102b60fb2326c14f02e1184627d818b2069123e065910888f30dfc1c1845309f610320d6c8130c2219344b881ad08f245644c5848f10e613ac91e884322925244494464d88f2514c0d64479902618444c1887309ee0544247864d220647044b8893d2ab222dc41a84792292509a326c8130c22123c4c1887302a213dc4b18457116e24f40d6864d1bfe25c2326c98309ee258c362849f0886444c28d88e30fd2433488d8e4924de22fc192837f1ba249b2308c1ad1026123c007854b0042007429c8017111e129c30884430c9a21dc274851b0fce44b4453887b1136476433f86512bce51c40c78e528c9b110c32687e72dcd193689688a722b221ea308c48f111e13ac25384430a361f9c89688a70fd2446c40986110cb2263c4a4926f2382193232cc813035a1e7c0c795e71102196471c488185660d3c1b7479f8c22223c24781ad10261e7c44d84eb094e110c28d87e906fe22d444088aa916b25044b3837912591e7e0c791c12bce152c29c867f09d6129c221851b0fd6) (ReplayFast.packedGroup 6 0x352611982371d7d34d6119823f1a7d3486a188e88990b16fc8464c6d9a9231b41228e6c98db348411d8d3498bb546473882371d3530ce62e8c6d186531f61208f731b8e373a3f1cdcb0fc636ba637c2411a9a0b0c6a94c6d98da090463e82c3190931b663782c318d93176a738dbb18ba090c6274dbb8586091463e4db9896a19248684da58b1e4f142d342c99b4a36e46dd82c91e6136e616782c31b71369673e949f1b4950c677e82391a9550b67b69429848a352a737c0091cdd429604490a49bc734bc74482351cf124b622e892c9ba7378c6e982d105a636ba6e9cdd305aa3a8293ed27d04553bce10f83471de550962bb9378a843425c113541ba8923c1c1198237046a3a847d093b91aa93d4e1008f52a83300fc0de5401896a43429ffc53504513bbea8b8eee925b24b427053f5878e311a727c299288e090411f8d6c9c8b393c72283b31c954bc629992f0a7e339641b68f6ca2e715b42d74e2d8b0e53848b94def869e5f523fecdef0ffa37e26f7d3f11c5a075c6f753f183b607946f5479f8f3e492a9f3c11b105d4eae27d8528a35b1a2c4025173a02616d2872c69d060a41eebec94b902fd3a8e09881429c7f163ca704e278b3e2b7a6cccd991fe1388e6d08e2322e6422c7bc4e239d4636867138e2305860b1c1628e3f1bda0bb46d04fa789be1334a004f8b8a7e41ea7bcce271bda0b3c6d04ea39d465cc4828800b21c93a8e02495d30a6e070a6eacf8b1d463de416882cf1f4e422c6ea4f799f163a8c1618f789acb054497c4d61a81205fcaf0871f20d1354634884190e1d351e0c791ac9a5713fc256846e996f32dc6a881ef03ea34ac6a3905b020635841da8d64a7474cc407890c8a70b0614b7c817ca6df467c7ff534989d255642249348a3e7063ca994b1989fe2c628efc18f00f60accb7982110ada086277cc4dd099a02e422780d5081a01040834e85879e477a361c077028516ee36185bb0dbd37468f98630916322c46e84d499a5a3a1477c82391a91391e1b087950f3a44b48a48e46a6af36741814ec385860b1c7615009a0125732497c245125d4d562f58412a6331404b00513782a60cec89b51e18cae203a559c3091565472627b9356a377061c86450e585c6568a86ec55b00660e32849c55703e6333262cc53318b141ce3308646a03f140c2084fa5895a0e727c9c0291a36384c11c8df0901713fc4054f81895a126a7a7c4ff24ed3cce2b6820b0b613c4e281840c9e1315cc13490729dff16342d84ef1af4605ba18bc31728813ad6ba98eb505863e0276fcf511d5b365c73fc27f1dc90b5e09182d69c7b02ec2084e09868a361a6fdc151287504ce099926e8fc73a841628e928fab063c6fd46d38892407caac45b39c925bec4154419836a063c20c81b50d9a2dfa20cc34f03690fae2da8fbe836b360c35f86cd036a10643f185b31c121b4c26587d5095e574c1f54e09aae238245ad918516b1382670490cf093e128c5de4e09976a47845db43eb89961b3436981b508321f8c19785b32a2a1a740a884f709ae144c3ea811b02c643343f48e3d1cfe24241f586491c1211ba1f5c4190fc61b3427b815109961b4c3ea811b07d6058a73fc4f702a2132c36686d30faa046c0b190cd0fd238f43a8883723a93826704858f277a15e48ad4e3d96b659f45ac4e098faa2256ae983028fc722543f18dfb869e2cee6fd831a95873ae428d4895831e1f8e0da89d3099610643f189ef27d25c744f647e3836a215c42993848e0f437486844198d9a10640da89f1069e106436681b513e20c6c0da86cd083227c46fd86cd083206d40c789f08907121c98c87ea883310643838e0488331b3420c81b50e0e0c6c2d98bbe883306d4366841914da0d3c59d84190e0e1b34b9a8a9f094e054436984cb0d3a0c04ae987d523922a5220cc7070da61b342658419069e5cd434e8301056e574c3ea86cd112a59543f387890d7e382220cc14f09d6141c3838b3b036a1b4c36684db0d7e132c488891515860cdc9c28bc3094e47245dc87d502364d2c3f18d190e8e10dc241904b0f26193420c80c108622ec2561c6cd036a2cec36984cb27322ee45618bc32ce21f52704c34520151c1e3858707031e37eebea9773217e0dd408a8dd7a98a050a44ac4a7093e305a383cb3b036a1b346eb8bbf0e162b0c36686d30e16054438384cb1786129c8e48bb9112a1f526ebc7070e162cec0da86d30d9a132cbad8ac3112a1f545dc81230d060cbcab88dd696771b340da8b5d031e2cec5bfc37306ea0ac41994b3b8d9a06d41a78b5c86b3063c1bb41b58d9a0d5c19781b506b227840a885b3170e13ac36e964f14b92c2e2208b3a8e8753dc36f46dd830639021acd3551b0606d41ab83390dba277c4ca83590f3a4524b3e965313b90d663668357065e0d6236ec3391b0606d43668357065e1d0c52d86dd0eaa1fa488c847f2cc62e142d9c1910b651b7627b90cd228a046c35f81510f160c7c9d4911b0a1a1b4c36684cb0faa2dfc22b87b9043a025c26d86bf09961b7c36e85d3047a0f845858b6d04ea36f682d84128e8713dc19c81b50d7e36f4866878b22365d548dd86dd228a4ea4088c111005e1d0c0d84dbd86721b341ab832f0f2e0d661af835906c1364e1488ee4836b360c0da4d8b8d2212c486e81ae903f0b146ec41b5836a1b341ab832f103e)))) (q (q (ReplayFast.packedGroup 6 0x12d491c90d10cc25102a2cc4b5112e545452b54418d2a48ec25a818f2d36432471688949a27087c6895431afc21dea4e7c2a5139d50ae3fd93cf868a4ebe3f387e9268f1e24866930da2360442967c6c70d8a306a956d23d152d38ae19c834717752086715879d22922cb44fc407986a61a7495281811042136403c812d0792544a0bec18302fa137c387522f81961a2252bc34f096a4e0c6a847a79526295c15287a6a4530a941a083610f2a1e7489691492f7e4aaa723cc191c8e305a8c6c30b06c91e9e3d387faa2f747943038c18a2bf2cfc8f28b069c8f0d047235123a68e1e72813c56d0aee1ae2732c14f1622122c6b9d6b70b3e2e525f8cf75213a50ba5f7c43503592fb622593cc97d7433488d81650dbe025cad34be99cca20d25d0c4df21552b8e3f4965494ff0cfc15297e2940b4ab45884933816648a239ac9c92186283a2bec57d12662e849d7818314fd15f64998ba10afa2fc419e873517d61b1c502970702a25f040b192d7023643245f64935825a351a499cae314fe15f45f8893317da1a3439a8beb2e0e5df45e4922e92672b8c53f893512662f2e1a6938496474634897851895c71cd45f5857d17e2490c502457d95c629fc9d78ba116462fb4a988935126616f41a7857c96472b8c53f8b2317de1cd45f5967d0fce1fa488d90cd0f1228141a2811096472b8c53f93af22b22e82571cae324622fba571c73517d62c8c5d08ae317da28143fd87e9223643343f3878916d30ce40884b23926a24cca154ae395c6457c5d04ae3940a0d4c85e8bef0d8a1cd45f5869122f62cb45e5473595c61cd453f4ae396462e8457195b517e12b8e5028d7317da2c8c5d0819309664f3c5f7814b221a0e945718bcb0952448cb398b69261a2fa42288525023601d427b814f0d8224d44998127236a4cec1a492e9107a43343c58167063e025c10e90269ae72c8c5d08193279e2fbc95c8d73086e11445f88bcb259e2fa29e7d1f728a629fc9d78ba0a27b181c152913ca75f2c8c5f5833f054a5f8c50251c786ae594a591c19109664ebc39a8a7f238e2c8c5f851c78e6a29fc3528bed238e06bc81a83370c92138cb324735926a24cc9268ba123ee2fbc86f873517e14ebe9258beea49b061c259814b230600f488650df830e437c448411182a25d5427b926f24da4ea4903811096470a949268a048e6b181c5918beb0e6a12cc0c582a1074a2b8a39ac6c116462fac49a89330e692c8e360893512660cf43808aa9108a2fb48d189572f760d7c571830916d11cd65918734a61b11041f6c3a3261a0fb2713ce2715f94dc62ee85df15d1356e7dd8ea9048a356a66bc1db19ad4d361a69262a59f0e8c360834b01964b3a37ed23f10551b6630286c109e6176c1e386fd0f7a20ac36c51df8c124d327c4ccf71d6207cc7df4f779abe3f0c11e8f169e6350341e7908c9d872c3ca1a4e8f9e623a9a73dcec31eee3a4c1688f889a47348c73d82431d1d3e8e0c79268903f207c7bf4ec39d863a841658fa2a35356a49e786f0a11b001c00880bea04f13242668094a04b3d4469dcd3b1e2d400e1448e6a9ee73dcc77e8d8505123b4a7b9cd971eab09ec78b4ce799ce3a8474481f519a5339e7aa8ced03d2339a7aac1ef26e13cc678682331e8d3c461c08383085a06b2779c9a101962842777c089213a40c437a4eeda75e070214dc327053626fa74dc4ed2351382e3fa85cd0de937c628086cf0cce1bca00dc01b29e135761a283471539351628496089a7708d46af4c5d9a8a317469d82351ab934ee7888c5d848608dc69d4b0f8032002c05f48e188b25f1a3c6cb09161e26fc9218a3e8ee339e46a48e888e0b003400f81348d7b048c8f5902528650bee62e8df0852b382c19386bd11c20a6ca2986c706523bb452c8349043e5d6414f8e9b0c0e1e343c58771107a0a4c14a870525ea071c065868b170a3b448ef8b75060612d4beb851107560bea776c29b02a2238436386bd031e0c9c27592431c420a9c517926906ea046c19b97c29c1723841a38367031e390a09fc13f2de2126a6f3c2270452004400c853d0a8a074415f82fe8537238436386bd064e26540a98349053608746f3831e8537238435e8327132a0d240a986c7031e087c18f878b107a382c701829b1356400cac989de9c17063c1b38e0a91c3456447049598026001c09a48e18d7a063c193895911c2390a75fc12309e2409c8f54e9b868e3bcc14f8607287a3d5273ecfe12efa384e0d692629be33bbc73e4de9abc20c1408a95689bcf1e3c3c5875b107a548a696ce6f2b79346e0de8f1f1a8d0fbe223838707dd344e0148e12923f53b4689891f1be208fc68d4d139bd25ac468948e1868a0d1c52f46bd831e23841a686bc98db34b463646bd913a05fc07386bc91c30d344704dcb82a239c2473c2272aae02440bd48e1a2b2063c193817d02fe05346f38dcb11ce2384738c68d1cdb1b1c10f8347115a47726f3c0d50359373e253851a9b97063c0be814d28a64564193821f1b962e245c286c7068e22b49734dcb843e063c8588329044e05f426e817f28120c9c931896901aa351ca1a804b108e03bc7898bc91e41371e20984549b7f12bc6ddc5012536379c7f64d3d84863bb2684c2d31aa9341e6838235047a36fa683cd07046e3422461c229044e14d44614d399a7234f26a9cde708dd) (q (ReplayFast.packedGroup 6 0xa6415995c50c6545ee91e8a1ea1db05449a75081a65e3ec22c1c3270a0619bca9f85eb0b053be62c086ba9bff53b46af4cb1ab26549441e874710561e2c08843219bfe0f6c3af8cb106422cf41928ef90d2a063c86490132eca045483bc30315b248ea77cc3db0ebe28646588321167a0ca460984f7064a2df460891d5105644b477c923d18293be619287d486430f6c3af832116e63042738c2eb28010c861ed875f1432054473883db0ebe28640a883209ce339c460a4cb19bfe32c2759c34d1fc24932715cf5106d63ea2658ccb107b61d7c59e8a1916e638ac6084e4782a213dc2d94e2b82a2372c60a83218d3a0d3c8ac830118260adc3628e1d064220aa6d0c6c72f5e48f2658c18f2a392f461a38ec696e7063c4104aef943e564c50d4ac39f2e376440f82d314af41447e3486389d21b145614821896a404c34a90c91d661adc8458cb08ebf15f41c88a5713d62dcc4cf8aef02a61d7c50d84a72442218c4da8a1d10420c2c4ed968913922316b59964f0f2a12e43c495868ebf295c4f58b7315de267c3af8867054a28b450e945d11892dce0be875e94af1d7c432886722b228742748a57031e286c4fc844b283a1fa488d8e4924ce2724a9989da8ebf1d7c50f8b7313d60cf491e884523462f4450d89f90896231a5e8cb3f12ae276c55989b496e71d7c50f86c729125df40608a0f068e110cbed89f88ebf287c4cf815306921d7c4f590ed2a4a1f7c50e879508865acc39a475f93f2112c3af89f90692434450d92e910821f349e6922f053e1cd2431c99f02a62bbc362966c8f4f592c3f3475fa9aa28721c8c57d0ebe0e440be88630f4e060c720832f167e5d04152879d2e7a391a59fc515112e5434bdd486390c60d4c34e830709d6060c887817f281203540d691b517a2147c3f490cd27be4512583c5f10d9a4c441a985030176060c887932102fe186426e908090c71e9c27588630306443c1138b071c2e087c59f4b078306443c1138515096a225ca8697bb12ae4324aa2832d160e04546d0486389d6060c86186172436390472d832b067245ec5b947a789d623fc48090770f4e03147158353118a1b345db9311094e17fc0c1886324c64c840bf851b1df203043f38b9525762eaa715cbbb0d8e38acbd6923ca0ef05f483b5347896a1ae40a48ad906092e865d09320a0ef2ee42758bbb10c6181c91e9077107a2edc88d869526d245823d3c7a706a642f45db87fb0fce1f1c36693110bfe0d4c0c190c310c605fc5d580c108420e8c5ca5081a03e104c07790808f4f2eec92384eb0f4d2cfe5a192d7167d05f61a9869d02f94cde3ca93470f2d457e23e91dc960f0cb4bd48b0696e72dcc891d1232e81399632490c690c7112c5ca43918ebe0e444318e65152a0ce427593af0a3229d2732c75f072229fc431cbb914ce0d1427593af0f4f14645ca43918afa1d7c431851302a213ac28186cd0aa61e9c46283912c9e516a1c8ce65058205442758a67018a2edc3fd87e9219a05940b1809d172a167c22583450ff61fac92f87bf0fce412c25384eb1622522c245813707761a9c2af83909ccb05442758e6528b60cec41396b322bd39965ab8e65176d231628184b5112e3dec905933724220cb42c086610bca567a3d3c57d0ebe218c28986cd0a06154c2f8948328ba1e9c19588c50b322a4a462c15109d60cec462882702ca0d8404b829904ee09cc82d85cf08251e9e53f87a6a8bb225ca2e548390c6144c36685030aa623fc533945d176e1fec3f3904b26fa032c8618baa9ccb1fec3f587bf0fd243343f3904b094e299c27583451cc951762f88503096a482c90893370b0219ac86a80bb2a7a0f4420996b50291516e5498a470ff651063f991a32f1946de26584db081923163a390cd20961fa44625021a81e0422431c863204246dc54b8a47269b0aa452651b7867605442759243104e5acc5a1486389d640840a88863236e4b5cb278a9690c713ac81086952436218c8b08649222a20ac41a904b2292494423f84a5223229d290dc0bb0be2430c34a84b509d62f4428f87e9219a451408d90c9029203fcadf840ea36f30649218a92a043299c9218bba90c7306c9218a948ebf218c8108351830a0d443af869d217e18f4bec907b039a46da361c11b0d8546de0c2817f1cfa50e4b1090a8a043218c1a790bf22b2516415b815109d6063c90d9021236e1fec3f490cd02c6046c7d185b52b8a39528dbcc1717ae1b142ee84a5089646da810ca47167e154481087faa437218c0c7834f217e4564a2c82b70d3a18f40a884eb05620dbc19284190e22163490d87fb0fd243340b1811b1f4648e6a708142a43713ac5498c1717ae1464810c7e70f12375e1a2975497070b746eb48638afa40844318185069a486ca4480ef06e9218e91c8c190ff61fac92f87bf0fd2446c86684a709d6063c5ed859f0896218c5c1934d183654cc7248b42a69b063cbaf486382a24514b5b811b090e218c0a1523989d6490c6e48a92a437063c1a690f11cfa45f426e8d4701725c6a840d05b04e1408686884b5031e4084871889d007a225c8405021831e4b3c25a84eb0d2a5a6c80990c92b7e018c08d921b2486306c5ed926d20421462840d0812699486e0a884eb152a29d451a84a50a32168c22587e90fd6433488d925f02ce1b7c90d80970ba62a24227840ea1a3) (ReplayFast.packedGroup 6 0x13640bd419b84420d5c0cd8d51066e06d425a84f12476500434d866b2a7a4a740a4422183360d5c19781b523961a4423082a51ea248eca00963b0ad20c0c1028efe833712d434897bd02fa1adc332867303362a6c4ba897902a25a0460493611b061c320cdc6912f7a0a940cd822086fb0404207419b829e143427884570ffa0474090833f2d0236ac1b080c3018e1e543cb911b0b761e240a784f108ae1b14abc936703360df439247fd829e058c86696568eef2a2406180c7026e04849444221858213c43fe8a9b2172054419c85b30d8a59a43ca87972d1a1d0c3c490cd2eaa0c7c8a28221023a048405487390eee06c23fec4b512ae060caa0900f0a76150c0d0819f114216c43fe4c118246501a602d0eb24a1300e2a28614980317c48c84bd981aa401a5e8c0d5250d2f2e2d1863895df4f1cbaa4abd928e4512552c49f233e4942526c747219a1d443c48797106e5d541af8361149a4452544c33b029e058c22d8d870e8e4334825879722320d7c1b08137149b0aac82f4a39abde036a32fc0cb0cbd258615284490c7118de22486368e870a942ed87428ebf417cadb47099122133438440d9963a036401142f5aeaa0bd493643c186420f04394cbb70e520a943af8961149a306251ac3c7087a13d4303850b02a248f4363932092c3061c25990cb182e1b1427b8151295246842be8bcb18011d7e5db8a930ebe44f460c475f854a12cca5481910afa432cabc8c168e530f0460884eb06422edc3af84838892448a1e0c3c115de0c84b2984b303225e1c241924b0e524684ae285b50c2e4da47fb448389665e1c24195150d3a0c2c1879567157a403c51a4483854a120c8f3883689070644a7e94a90afa55642418a948e532a5ca54857d09ea2a54bdc8b0508a22a222ccc14f06765a321e0c3c115de1664548818312c215f45ea93cd0e52231c5ff8c1501aa0d4c0bf496186720a944b08af3061e0d743ca912d247a05f460a496183060ce4152895d12c20c841d2849d17aa167c5858b7d06162a9451c8c1527b60d4c583925a9617060c1d2849124d201ec8879621024e498cace802305f2034403043c195de0c840358599029e25844ae833b2e8248841e082a5227a5a0489f94170f2a1e5c3cc8af3182630545ff847f091603043c490cd0f7e01ec5e8857d09ea43b459e8b0b16fa5b145ea4bd1889e0f3c861842f167a0f248f8975895df0c845778bd917762f4427e84b3295206442be8525172a114458b8baa97a30c845ec8bbb176a2f443af4bd995de2d1c5778321176a1d7c5ec875f094e509c3f387c70d9a0c840c18353262205fc2ff80c101aa4ff45d54bd994ce01ac25394270fce1f1cafe8bab2096053c3f6880d0fd6497c3df87e9219a112427586cd21da4df41a280c50182522c4a5848b17b22b342d082a32d6e1a9c31d863916ae19242e985ff06561bdc2648b950b6a10c41dd80ff01f20fa465b4bd9920223fc03d8b0b1ae62d5a585c2af065655bc33481b3039a179c137827727f2173c07c860d08612bbe57783211616299c5dc86c502a213dca5491a10afa2eac5e5c43d1a4a5562585c3212ca62bbe1908bb9176a2e0c3af4867a19a1e2c9864865aab25d2c41b4483a342300c5858bd887830d1499b974086430f0443388650906267c5e583c114360c842be8aef143a514c8ac8a19143e2f46273844925292bbe1e083210afa13cc241899f10ce3acc50c93f313f1120e57790d109052bbe1e0848328a62864190857d0892139c50d84a70a361f9c896915915dd120e0c783c117a212d4190857d143a13ccbae901328b25a6c50c89f9279a018c50f89b5094a3daca0885a309052f6e159837697a30f0450e83c1031e1b1450d83210afa176c27986df105620cc896880d24362bba5bfc69906012bd60c78af4968716847634af5896a54fc8e89533246e3164b9c953d2d7d29d62ef8550915754349c243c19156514c53a83c1064215f457a84490df60d34bbe93690c2e11541a38fce95eb514c3638185068e48f441e878b2eb2547c59e4a75864215f445594530782456460a90d11832129ca1387e70f8e5224bbe8bdb0182550c60248ab87821a060c2834d1cfa351c0968b7e878322aca2983c10df60c842be868115224ab442191491ed629d2340c8ab07820c842be90d128a6490c303896112ba0d24363818f1822564c41e88410f162034bac8b3d17aa4f34aad859f23d23b1c92785d315e62df493495cb0d02049c79448ab87820c842be84f50d8e22ac54a85db0dfa1b7a455c18f064215f45a1975d168612cc4558447110a305c2cf8bd1074a2bd2442c6c709ea22125ebd37510552d0e92186c709ea304c442d2750bb62212455c4f50d8e2f645eb85db0dbe43d4ac943c1a59e0f048ac8a9687834b3ca2983210afa516c60a834521a211240c784f51832147c45584a70fd21fac060894b17b6433492f859f078243b40318b4302860ac495a545ba2b24b3e0c78151064215f459d8a9718364b3c9a48c1517b6111c1a285db2ab220ac41987890f8e203418f95fd180a114495c8c1923d2167c13e863a9707129c3694b3b831e18f634e834f0c7a42fcad98b3b06ea2e0c1b953f3ad2255629e6c449088e2f529b4c60727e54c8641e88410f721f34afa4d259056182469252bb8d224936a4994fea4370c6c1a783750bfe))) (q (ReplayFast.packedGroup 6 0x30466088ca28e0b1c1428a922e967f0e141df4705967e1c125a7c60b169e5292917c183221e225ca8689a8a0474cb428f4119825204623ddc4490a3e1fa486687bb2236408a907c2891e2d47f61448ee4a04755d432485db20461b7a8b7c42f0359406e94d901aa0474a348f783852045351615286378bb618da674cabd170d332e0d1942e966712b4336921095ff17a46744abd89ee2af24c4c4f1199510760a886c71a890c5625084390839066e89692c681070c5425981910106051c08d8e3681070c54041819b13122a84259814f09e20d5ca5481911286051c08d8ccb17c92626041819b062a13c44c481230966061c8a28751106e2ccc9258c228a1314249a249898336020c5c6898713160c54259900e862b5d3c0418315033613c460f92a717192616266916e85df0bbc178478786560ad218ad74f0336020c60f8151093e066c0418989130a0b042788fff0fce1fa43f9904b219a468c0b281630242047457f8aa12b9e446489b833b00fe04e445787210f0e0c5257fc0830336261c4c58b0b15fe0a8485c51f18c9236a28e2c445241d2fae5908304963b417c18e49cf856e45d2382c183096a051c0a5870500ea04d401081548e83091468a41b582a21e2cb0e8bea81b3145458e80d9036a008a1eec6c12d710c5615083148107020c87489cf03365d3c15284f107ba127c60243dd87ba2e220aac515096a060caa2874102aa4eda4e7d36f0106066c27891c523e235744e751f18cde0d5c54e82a506aa0cfc1b086950f2e49749a351c583365d3c4be89812f7545d65908302a05304b4814515180de052a814c32b03720bda03bc10520525c4c03b50e18a0645420dac1b521090bbe8fe82ee988b113495e4b218936163cba4495bae9e3082041c19b09e2118404194a90322256cbc390c92026311408d806321c22c848404c458322143c8d0874092b7020c0c884f112b61b040a8833d2192046c8ba914492b7066c04191c5032252a427897872192404c08d8063151231123a0c4b50d2a2cfc864976508be04549ab40838336020c3a084b5238a0cf4a00864923e21a54363833d06ae256c90dc2b7299547c62788a9b093e22bc40782ab02364d4c51d51e78c0e2c923a0c75f0107066c25a84f1010630847ff91c50fd21fcc55190cd23460cec8a2836102360aac9a98b008107471404143f19b7249ca041c19b09e2479c1f8833b1512048408e8a4d274e020c4bf897b0e81020e24f8fff0da6020c3f451e7a6de2a728e2c183167e59226a2d4a51a8a20f28bac747219a1e24896879722e94596278865b2d4e4e3a875c5b10b4d43865fe8b01154a2f9a840ca8514762a9453d4e37854a0d043a7916506c1332e87094e2988b2a1c51e8aa514f9305e9d9846896ef07341094b6d8ace33023fecb0d29c11d7e30383410d82332a3a7c6070682332a0cdc19b07bb048c2788abc83371d7c0cd81510ffa13c422b8357295206445b694fd17160cbc3629559116e3114415883516ee1e4c3a78451274e0f7471b47fd982e1ff477fc12327411ff660b819b0ffa1d7c2788a5b196f0cfc65b4c1783361ff43af8b851532251e0a78947241930462818c01065a1bca3fed2310ff92d1e20c90aa8ffb1d7c0cd8b470ffa053c60b90cd241a29fc5c24b478ebe5f123feca5b1532304454f475f8ebe2d1c3fe4d7b8966144c0c8971d1bfa052c26384cb00de126c6bd870c8ffb42040cd875f21be12cc2788191054a051c08d87fd153e2a0c19c8efea10352a43af4aa58b464f0232fc70f066e197a3afc75f154a420419d84f121d6127c891c2a5115d43ae3af8aa521020cec0a7819b09e225bc4b58bf3182e4334ba082a5228a4e9c3cc9417227e0474090809b24be031c23f84890fc22f743958387088e43461dd8065877a168c0325081833641ec278846115062a6424f925102a21fa48669145269e046c525832b14f236a41c3864921020bda552c75f0d9a144c281907b0aa6066c334869d2ace13c4552814f0676305c86693a7012e59bc28182a52d02505c60380c1089e49dc8fd8f82954b41ec0cd84f1154a2a6283dc69d2ace0d4c601818302fe41ec06a81ad16151d7e0be90eb033613c4868814f0676448c4a3850d029e1b14278845702ca058c08e8c172cb21d7a875c17d07b643ac0a782c109e20cec60b91c5219a05940b1811d0242020a8e2c33b029e066c2789123acde3072041c6c5029e143427884570f16446c3dc9755063e445436f8083036208f4a1850eb83362a6454f849f233e598a3afc6c50676053c0cd84f117e6127c928913724e628b4150875f0fcd4346278845715322a7c5418507093e494436281512cb9432e19594029dff1b143a142f5a19a1e2c17a4ec78bde52ea709c38714f136ae24993529b0719e42f591909ae70cac36e4d47893e22ba3bbc12d2f6d0cd606583a308820cd23a0c33909e20a9472395790e8216643bb8daa9a4b11049174cb7854a053cb4f4c1981aa384a60bc7972e81300e34e835306092c0e09191448027004c581419b89b2066a4bac53f18051aee19b86648ce7360c8e546658c92599226cc691096a1aec6c581912e3a132c34d953d2025017e289805f06090bd688d82f480bf017c98891c509ae06062c7906880bf0d4c2c694b903a2060402f84d92a25088608d80632661066e9b7819a836b) (q (ReplayFast.packedGroup 6 0x232c85c8b0b244d16ce53f87e9219a13ac8a2811b030649a419c85b2980b19248e14a8980be13ac2538c048b67017c27584a7151216cc4574aab955648c460d42d789e2017c251830b05ad306e18a8b49183635cc5c44c1b80be0c2c60d4aab955641ec65b4c118012304265bc31500be25f44c083391842259455a8b0b15f52aae5a3831500be0ce45c48c2109ee2aaa60dc1831c65088e3658223063d305e27b91d4980f455c82e4bff8d82387216bc65705ad2e0605185df048d2de6a208a7e96d316941dd496580be1e543cb8789219a446cb308b6892ab13c427a857c927f109c30a492b861e448218ad235180e367c18a441d8946194460b43159836301c02f971d2f720c5421b88c714f50c562668c0706820644a5484b317fe4b148d0817b035a030420e814b201e018c495893f12aa0c544b2441d97022de420e8b6e9837017c60392c501b24e6c1e04c0780be471c2598c1b180e2ffca548191196e437cbc381470296046c0319080996f12cc551898d131e403c5c740838946167c97580828bab59842ca882b0baa412cb0c4c1b80be301c259819124c25dea608c3d315d93026341832f1f8d301e96280d9078128f61d28a3c97ff4b1402f80d91bf60f0225fc4bf11212fce1528f6692d3060c4b44a2d867628b2582c4f316092fbe44b90a692df25bcbc544339e2210ca586c35321c92bbe281935495b7090c68f47078d2a1c1a497c07f125d095e12b90a485370ca414d4ac58056424a55ec3e921b91a3e3479072952f00b476c4a958aae3b5a544d1e500bd27ae19089ea836b12bc0da4a7f8ff6017a06cc6a101b1193e01095d886f70dec3274a4d8a7e5d8a4c5c5332f01261e336977e8f8713cc3e148b588a622d20adc43902b512161a4848492df1a84bc4496d8b42389a4b5cd9704fe3d42041c59f09520efa02fc08301b20f04962805e92bb24cc08446658956529a2e8c3b100220562215c27b23590576288869f0ba1017e02f815d085619943ddc4eb2451199627580d9196e2a82215c0d9183e44f454c415d81b2017c04183c102ba13ac21584af06ae060c1a083a5054a38841b088af1c820ad43ca879d08fa098c89691491cb21c0c30f851e885703644c3898b01060f04183c1831165057602f895c823f0e041c18bee80f31b34b0884af208e48b49b086671821017e04180d9078212bc22c95152a26017c03c815d023e13ac65b80d909d60ce415288af094a29e208fc50101b205441d0896f12d625b45c28a9906765d0415296810f2a1e5c3cc9417227e301c3c490cd24be030406380c308fe04dc1d58bdd060e046c08f931922aa11c438c8667070a1cb49b0854f07aa10c421b90d0860f058c8f784f52b0e2fcc8618b4482bb036403c841901060f0402f81510d3a12bc387833702ba13ac183811b2c9e13ac06c87bb153e19948ab430781b22b8c55e8a9e82bb036454c8c1d15b6046c526407981b2020c1e0805f02a21a7428984af08b248b409887ef02924d4c07e80f1054a2c842da8dc11a960c147b3815d066e16dc1b088271499017e7028b470d3a0d4c1838459095e544ca8a805f085601e2526c0d9183a13dc36282a50e8659a48118bf28f77036454f87bb1505257606c974f183d229e38f94e09107072c18146bb89ee359206cc0d9258a1aea370c1912c191aee06c90e901061c1406c86bb0d2a0cfc3708d7b06ae306c3afd21b16551b8604180d90e0a1aec19f82a509ee020cb638361026e1e543cb8a4d0f124c3235dca9509ee1d7c287950d112e1b8435d81ae8ebf1d7c54b448380f6086206cc0d90e0a020cb1c8883072213ac24148839522053c4418c151b3e2a42441c95d0dae220c905968128024d945ff47d98c9244022d9c2a11589057e833847481b31c1406c815f14fe16cc1ab88a70d2a12b43ec8816914f48ec34a84ad08b22c349e28581060a134467c47d9a802192403d814902361f6471b8aa28fb347243f4883d165a229c53e47bb89d61eea2d9c4eb0b660ce415288af094a29ea2d9c6910a2612b422c85b3054a2c841828303066e0adc57783608b6712b403d814902365004324908b239242fc3cb9152836b04bc3ec415f8e0a057c0da85b31b3e30822d9c15f0e0a06d4a0086490d2a0364877814f095a116419f9681054a302c1b085110f2e48548e48a89102d06d654d875f1539057e38280d92376053c34884ad08b2544c0da833b2d025d041528c090f2a1e5ca0b83ab0f124334060881700f62c7c08d914502be47bc73080972eb2113cb018550836b1c1406c8d1923760d5c1978691095a06d456d811b21922c7c0a482a500ea03f43d895a321cd06d627b8357065e053c674833b0d8a5d042d9811b0f2e2c24864814901fa06d28ddca9b09ee1b141528339157a59a43a1811b0c924c6c54051698c1259da81cc6312596202425e91689a3351ec06c4bd582362b8e9a58d19219a11fc5714a8982362c7a06cc0830e0a03642758391196e4d2454a40d981061c1434a8a91182613dc54484b502362c7c0a490c927462bcc5ea80ff01ca56fc15585a32af24d7cb54857d0c922ffc20786b922763e0a02cc18709f205148dd84590962145434a91ed112e43248099039025203646ce80592e220c0a8ddc1312375496e324845b058a4be2917c4ad0cea5f22811c64922ad10ee21d902327f9) (ReplayFast.packedGroup 6 0x55c21b2c5b3221a046c300975d0e320d9454f868d0d8e0d1c37f883d205647ac80b970e86cb0d1c8b283648e332a8c5508641aef60d92300c193069a3acc8f691030c9d16ce259850f002a0cbc2d98a6d14de0d541a38c8b06b629acbb48695056e0c146ea86bb1642080492a45b3802a061c2cc80590b662f0c363834725ce20f481591eb264e2ee22d9c0590b3216cc30040598a1e543444b805902a918060c38015068e45949938bb68b67061c1ad833722fa22422ccc015178e1b142bf8bc500b22eec88984a1173915fe00a8bc7030e305c41a87db23d64c9c5dd43a78c2e3f121b2d54d06410d6e32982d6862b176c5d242d789ee46aa0d5c1931c8103663248651155e0f0204dc7211c6101e61e7844f281a257203bc07b04350056152801480bf046c28e4015951201dc6cf8315002a2234444805f00ee1a3406c809b03562a6c16b8a5902a239b403c8a4885af026c03b8315002a0d0402f868d0616224c54884af00be1a349a9811b0c8106ae04d8077062a00541a0805f0d1a13dcbcc90f71522194c52c810d80f61f9204dc315002a01dc1a0805f146e554c8608ab481070aac4954079855e020a03bc077013604341528078810701ecab781cd0366086c334832b0bce4fe429a85ac80f30b5c0e980d900f20f040a7833f2cb6046c1b286690d3a01ec1ad83c92ace053cb2d894709e201ec3668513002a0d84a0b913f2d1a1e5c3cc80c7018612242458097219a1efc92f80830a06154c1804083824204740e9831500be020c4908923179a1c843f0934f0eca1cac59381ab00020cac0d98cc88107128c2cf80832c4e3e7449c893723310d960a78315067e596c090811d128e13c402f88dd11b22d8cba08599282e44fc3cc807f018e122424587bf24be1c64041872d1f390d6e02f8315029e251c1ad833f09e2128c06c8365055e0cac0d9956f1e86571c6414365829e0c5402f968106c2505c89f968d129e25345e98b370f2a031c0618137013a167c10f87890e3a1d4c18c877903610d6eb408b7480f30a9434e9567113612bc9a9833f0236144c1ab83610f2a1e5c3c490cd23de01e419f845920160adc9ab42d7829e0c5402f80d9054a0b5c1e084a309e2251c1ad833f06ca0c3c44f88a32e821664a0b913f0f2e1e6403f80c70912122c09b90cd0f7e497c0b181210fc216cc56e4365862a0a9402f80d906ae16d4a3a878686b70a9455f833f12550b5e18a805f245a0b5c9108abe85af0c54152814f00be0c2c19f83610f2a1e6482587bf02de11fc245892b231e2b72086c077013604340e9831512fe25ec0a7805f067e0a9489f8361282e1224245813702721e5c3cc80c3219a1efc92f82d7182a13c4b46816302421f842d98be085af1184b1a830b231e2f82086c31515f6017c1878315029e0cfc150835b0f2a412c0b7847f244a16945f0409b80ee005418a8a9d062a005408682d714b20ce40a8922d152213c402f84a30cd20a9403d888d1112222c44390b92d1a1e5c3cc879b012e433492f880d02c6046c08e8121079229dc2cf916915160c045409627013657fc94c857f074e1804ac243018a06113c93b91fb25790b5e18a8015054a017c34e830b06ca2a4416b91eb056e1f7418091a32f490d9602f830b062a005408682a50d3a144c22c84af26a6046c1b287950f2e1e2486691ef06724514805975909ea0adc5248a810606430c6ce410d862a005402f80d906ae28dc18782a1021a16842da87879f221e1c79e410d8d3a144c08647bb888e1aba086c315002a017c51b830f14b216840868a91095e140419c8d670c92455408d8ab30f2e43343ca878902a211648f789cf063905e6433875480ef01dc15281788ea71e543cc904b0f7e4d8c0b744c3967e1c520bcc31500be05e419f84c324422be403d87e5182613c418a897712e6053c02f941706c244fcb4680c701861e5c3cc8489091604dc86687bf24be058c01787e117be16ce3958f9d010505e600a831515360ce40bc407780ee0a9418a805f06ae0cbc26188c1170d130e19f817992ca0d8203bc015062a2a6c03b82a1146e017c18a801514b2194caa88a91095e4d4c08d845a80ef017c18a801514b22a6c4b2918c802b16cc3dd85b3002a372c02f40158b661bec18a807711960d040c187ef0a16130c0c1910f119605e400a8b0a8a1706b406a8e5e8987017c1ab84c30ea6042c198830f1f2d130e02f83152ab6060c8878a7f061e2294450946d15e6554c0a184f12f3220f408d812d15f240ac2348023065619244c2944482f301ecb10802311760abcb824077862a0d0402f868d030601dc584830b1126554c59e8845095e468c1d28ab5021501de0c1910f062a0d04285851500be29fc185830f11b6237c5b18abf135205443639553095201ec15783a524d22df441e8843091a046c472845709e25e64866878b205607342618167170e0c7c18e846729c60f1404b821d056e0e145b5807715de56e40bc930694ff464c02f48cb824e0aeca0245b38b662de40be85b304620c544be89811196060c7208b0b06ae0cb2465c31506ae017c14e8231056a2bec1878f409193459c13b45b3955616cc53f87e9219a13ac8a2811b03064b8c58645b3955629fc3f991a30fd2433402f84eb01b216cc46491450236060c93487ef1c8238cc1e0832b061e480c58048c99192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c60f835b01920c8427881230d7a195c8f58bf70fba40ac3a8881d02ce588c04b8afb1eb201ec93482b31cde043c472844f0396036a064c05717120ca400a8bc1046212bc6dd84af2d36307c5f0859f15f616d4064436f80f60acc0874329983e2e2400a8bc100ae30841b7832906410dbe5c48c1f1842194c00a8bc100ae12bcb0788310f7e2f84b3c969b15f50d6e00a818f17810b660a7823105b2514c0c9835b224a4c8c190836f171e2dc42f08b670ab217e49b6436f83264ae421b912506424c8ca2981231bfa0dbc5fe8be7181e177c9fa436f82460dbc05194330bc21f0a1b7c65b2a762f3a1add4530c02514caa68321029e048c2d9835b0d7a50cc6118751106e56921adc35b29522ff21add4a917f60ca68f592712aed0b6629190e905b2148c00a8b5f029e2f1c27b86d91776048c0b38751106e55da16cc015014652a45d4413f80ae08c400a813f17122d7c52f945306660b6464f889c85b300545af94530c0104fe02b8015027e2a745e0864100ae04fc00a8bc1153a05440c2898112fa08c460f835b064213c4091865723d60d3419487dd02fe502438f95b917c21dfc3a89557056e0afc82882d902ce14dc11c859f0b5a3c921adc057027e00545e08a9d12fa26042578329830a46ba09fc13f2eba04fc194832128a61a0ca2985b304620ccc7e34329aa9a04fe00a8a6f030e04fc88f8598827f005453791f7002a15fc5e2405780ae2dcc1ad405786b604fc02b832916922c245a2868d2b2620f441f902b0f7e47ac19084af2d362c9c356810a86530d6c09f805706520c843838b8506de307a383c83b17120d244169593170e20f441f88412056497c3e6818f16c634945ba90c316d60f7645894e286530d6c09f8057095e053c1ee8b8911be236c5c286c70692564c41e878b063e08743838329031e0ac4b4d9481135202c4ac4470797120d245c29593107a1e2c88d90cd08c204445c343dd8e320f743938c1d06921c1a3a3d5e10e3e0742393c3dd0d1a12bc0c7969b239a046ca92882f10362f7c3568af887bb0f7438cc329095e063cb4d8e2287bb307c61086531842116c08d818f23990d6e09f805707ba0d6a1b7c14f06dd0f7600a8bc102d61a54af9875e86b7015c09f8015177a2f0434680c506b62d64af9880516560f7427a8ba32186590a383c82f2a4a2cac41582cd10010d6e00a8b59177e0d6c5de8bc10dff500432488010d875494415435b802a0d6c5e0413fa46a04fa1eed593107e1efc41e90cd029e07249039145058a4c121b7d525110104fe02b813f06de0f7402b954d0642064c259910d0296046c031882f0dfe1b0ca548b6f22162d9237fc4b30326052c031910d023652a4bc38bf917c62a9457e46c3a3d61f4c896959286df015c09f814f06de2e3c0c984f70c024494991832116e2115c6fe88b716f518065c68193171e5534af2436f80ae04fc1b783dd8962064caa68695029658ec83b436f80ae04fc02b814f2a9a0c8409185b32876116c611413f802a04fc5ae8b5f06de0f745ab94a903225e1c5a990c920262ae45a8811b0c010dbe00a965316b504fe00a813f0d860dbc36c8bb9024652a40c89787174e404c5698b9b0c03018c552436f829e0f74a5486c109ee0dbc2be85db03221b7c30090c88db3064489246c3827e1b0c00a965317851b0e00a83dd2ae23022300c8350236444209fc13f0a470054b298bc4827f005434a850f29520644bc38ba92192404c56a8075027e2e741d084470b46450c8928bba87bb5494844436f8cb6475c906435b86960d6a1b2c27b1b2d0556772827f04f20a046cb8f17028b503c7e2408d868e2d3a02cc43d0db1015e02c852300ae02340a286411491051625a8329192e3264320888914b2223434a963928021c1c90a8a9124b2048ca018dd915021c9c7d8838714ed023602b80590a4600544818a69120a05544828903096a0d9490c405780b2148c3008057153a2a643468a591aba1b1c8ee883d107e1e2c3df900b011a29da02bc18500ae0c84278814516922c245a28b270d1a0f720a2c34d06520dbc1568d6080af06142578501028a0d340a594091fc2460c38f95e1117a0ca402b460180b2148c00a8b59002a2f043638bbd0d1a0d1c8ee883d107e1e2c3df900b011a2e5a291c0150c02514c8fb8a5110fe29bc43e852314ce13c4091914528021d1c324912d22be433a300d453002a47dc5288a6f14d61a340a886c7068e477441e883f0f161efc18e808d14c10fb62cf83ec87bb048c32b859f0ead0236254918f0b3e0b1c3534059802a0164062855109ee0f745a48a49030a0d3432090f11ac250248be817f216202345a243dd80b2154400a80c5032655342958601147e293c1ee8a468c03005430080c48c9f169441c45b38cb6195c611405980b216cc3278a5915362a746ae84f70d820d6c54c84b50d2a1b0c809923d107a1e2c88d900b21760adc324830315b21ae2361c6950d865da47cd82b71b0e0b4c35d46c382a213dc1b4916124b63e5a327c185069a358415683748c830d347f08515115502367f086a1011a0c8432786c308390236257952f011916ce00a8bbf16b2240c534890517820d1c8b2835b176a2ef4256818321920d96094954480b30d9402c910d0c025d7408d8a5d0c82296a02cc01514a22d745af8347030e01645ad82d7264e) (ReplayFast.packedGroup 6 0x3dd47a88e2f1f6200de4e787650e7640bc6cb80e51c8100d60fa8cf7006a00dc1f18d5f014a0d92214d32f233a4a6a1f1c57304be4ca4a3983d91e2e03840fe8ee31b2d00de01a81f5006e0f8c7df403799ee02947dc80371abe00d40fa88b71d6225ec0428fb10ae22a421f1c5671982542c7728f1705163f1484f82af227500de01b80a5924200d2042c02b29a22b1201accf7006a02146af80a506cb3ee482e8fb107ca0ed44fa419783ea296c7a840a599ee3d440428d5f004e07d401a857320ba065c7df970b14ea1ce40529329035718947e240a58462095405280811e2d065e7a881f50356145ca3b84551e2e09f47e2913b0852080446c40859ea200d4a398f1703ea09ac022808506c900d601a8fb90356065c22581aa806f3ee467b80370356065e22489f4806b33dc7a88eb1005607d41f18d5f1eea00d47df8937152900d60fa83e31eea357c67b8f511d6207ac0158567126e065c7d891672516002c01a43e399ee3d4475881eb12ca038c7d88d9700a20f8c7df970b15fa08c4b8143e39ea22bcc12c8f5483eb3f0c1f18d5f03ea3ee41f381ab089627d2552cee503ca3e5a0fac92103e926160fd8f9683eb3f0c7a881f512bb18b47dc48db84fe365a0fac1f5130a33da0fac43707c63d444ae83e31abe3f0c0fa88da92bb357c0138fc31ea2090c75881eb2ed624de3b2873b205e365c495c0ed1c810f8e7e1892b01f603840798fb91b2e33dc49b947304ba38d478b8fbf07720a2477281fd20aa3ec41f189f4926f3ac454c823104763c5c044904d0c3e3f12495c9371ea224aca39895d1e2d24ae67b8f511f863ac401581eb0482238c3b2873112562a92584c2791dc92c16a37942695fb3ac467b80511ea207ac7d8970b2e0650bc31290af1f892bce2b385f72652171441f8fc495df5a946cb4ab383e23e5a555c6291f712a967dc80372522253a54cca991f624c742b586291f7d2a6e0708d9695333ac467b83b507c6291c4a44a9384f609e46cb8ee503fe52e2548ceb10472542c78b48e59e2e239413f827d1dca25fc7e24a8994b23c5a540c57304be339253fc7650e7640bc4724a7583f21cbc312806725223f140298d9722ba3b9252dca5928ee3c5a52cc2791dca09ec2c3820120d2365a52bc8a51b2d291e0f78f96947f0ecc1c649cf9d62065c0f48f96930b03fc720497f83fe530a4bec581041a49aa0b4cd5f004e3d447588f7503d6158c0b480ae83eb3ee401381ab0a2e090c1f480af0e721cbc3108fc508aa10a46cb8f9703ea3e7201acdd91d6252dc01a82c114ae5c324bdc3b307ca15562aa905692ef078c7cb48b7810201fc45b8f1692e724847dc49658ae24c7201bc3b9076a3efc01b8fb092bb09ec4a7cd97129b037c720494781fa390249fc2851f8924e61f383e51f8638bc7d8493781e23902495c0f91c81248e1478fc49243040c72048e581d2365a46ec2891b2d236e82e8fb091b347f46cb48cb8412082c44648c1a1ea581a45bd4b11b2d22c62148c7491570a941518ace914b03ac72048a397462ed41c38b9683571b740d5489f85023b9244ed6bb13e5224e77282911f891b0e19c86c2911b5c2c7df488b89fa567a444cfc50f0f181c3c348878c0e1824605488184fa3c5a433c21f018921160c78e40907f0a3c78b483b933626641c3899e903b054c8bc47dd9506384c54947c3851e365a3c3c609142d1d7611c8d5e8cbf531477244d98b8a173c84b822e835713640d5865f06aa3ea419d86c3868e27ca32fc9972e9e269a0d5c1ab0d9a197c25984fd26021bd464b96112a26162c40e465f83561b0c50389a102a621ac43786910d9a197ca008a110cc219ac86b46c389b226844f68a21244226dc1528f51055e272c791942e89b313640c796c889b3136436181ab28a6289451081530d1a1dd473689ca8d8745640d544d98356514c4d041ab835613644d081932a9a266c4d296c9133e1b0c4d141ab89b22cec26c81ab14461d7450346c38bb619447e195a11f8d136626c86c313425c7427c87dc8d8713644cb89a7067a1e1a26cc4d91446281c9f689ec89b35c7427c819100d61b0c26c8a0b0f86289a26cd71d09f2138c6fe819100d61b0c64a84d90f8620de5098153116d13660c8806b09b2282240ec5bf127d20164f7865113d520065828a128d871b0c19d87868f871a4425887c322123f0c7d885db2cfd1f962fc875f1f851f764cd89a5133e26642ed968f1f86268c3e1c69109624932361c99713ce27c436189f28f3713cc9c54799840a3b923c3c3551f511dfe4a18349067a298a3afc75f1576177c505475f8bba4dca3aec6c314491d5e7cb8eb12ef207bca628cf688ef11dc53a8bf48ea7176c5d144778bba176c59742e785d20b9c23b422da0a6102c2088047073a14d411645318d1a1b0429844f5802a13d427b8ba68ea32f0c0358a6c82cf13c4b3d87dd0fae1d4441881670982581a361c6c32ab11d062599176819338ec3a08dec80af015c6d080c88e4f1e2c41e923c8e3308c414a8332837b50640de804902851c1e2578eb128a2406c0de46d9984e2c8235ece2b1c811ab625783208c0312bc2d9d29b1aa516661a5875d091d15fe9388fdc8a470b0c6a0435b8962529a16cc115286904fe2ee85df174d032602b813f05b203241ad8820865302cc4d440c9971200545e0814f02d6)) (q (ReplayFast.packedGroup 6 0x55601a8037014a0554772872f1abe3f0c1ed82450062484cbb5472f832e155678b88a511b9065e2e587f082ab02942c08037192e326410285b1250a1a7459084b50b69029601b8fc5014a055477282911b2e52c4bce4155832e3efc01b80a502aa2a0412f803507b607f41ec905504d7357c7d8970b116e15520aac0a51f8a00dc01a8eb102aa065c7df826b1b2e52c478b82391abe100430dc6231f7109ae13588928073155c1ed8401080e3ee47d88039147d09ae7e28eb102aa00dc1358f170472357c1478a9a84d702943fb803684cb3efc01a83db19ee3e2403f83b92e160fec7dc4197814a00dc0cb979d006e02940cb8ee51f8a52c407141979f8a423c6cb87f7107d055675880a5006a0f6c0cb8fbf0aae099478b81551dca076c1358d5f03aa4f84a57426b87b61004203826b1f710556052852d19ee055401b82031566042a296c03507b62b143b2873b0812075432e852c84cb3ac40cb815504ca0292296cfb1080e357a132ceb11f7e155c01a83db213a41846af807d006202b439c8763156633320cbc1971e2e5e7401b81991f89065e01b80a51f8a52c46cb81971e96364a0cbc0a51d62055401b94b11b2e3f1467b819703b21fdc772419782160a443cc4155814a3f1401b803507b608c4132824f1abe3c5c0ea87390ec60a3cbce8d97211e065a052c0a504623f147e180370a5a055478b823d1abe38d40f54155806e10540aa452d9f860294758823b1e2e09141188dfe814b3f0c05281ed1f7d09360738d9683db18747e241d58062420a052cfc5006e02942b6820b03aa33dc7458f1729be5e6a0eac0371f8a0754105841504923b944bb810a814b00dc7e28fc3014a33dc7a58ee501ce038a052ceb11f8a02946af824d03da3b92126c0370522295a0f6ceb1005600dc8478d97205e1ce43b18a472ed502967e28037014a075678b979d0333423c3e140a5806e093405281559dca0a441f140a5806e09341028a47021500de7a880370c36066405281550ae600fc12a92ed0a5905565498f16806f06645f88eb11ea205547df81ed006e3ee40cc803507b6075230dc0371f8a3ee43138f5083ab07546af840704d747d47d840e38522365a01bc037014a3d4413580e28a5b07046cb81ff1cfd09ae0cc80370ae6029401f8f5104fa3c5c12a8936806f066401a84011eea357c1fd8fb10066029401b8f5083f303746cb41999f8606641b28f5081c73f144bf80e2833307e40cc80a5041a15b401f8035192e3264135840f131616c2135cf51014a0664106856d2316038a0fccf510332029462882531e2e0834a6f8b0883ab00c49098a9483333d440cc895d1f8505567a881f902a906667e18f511d6206646af81d51dca07e41b241d580623d4412080a503aa29fc4a041f995b202920ccc0f50149038e77280e911b502967a8803507b633dc05280e304d608c43978fb90332357c69d85c50a5a3efc0fc83b900fe178c6cb407f804e01fcb759613014d14b667b80351ea20294071826b04621cbc7dc81991a76186c772838d85023f1497688da83330f6c20383d91f62074c1da81991fb63efa0ccc02d03a60804772805300ce1cac39687690f460e3429681988e5f08c401a83db07f610047d88d5f1a7600b43978fc525da365c03f80a70e721e9432e8fbf127239fa397c6251f7e227c30dc58704025b94830426b81c6029467b8f51006a0f6c4728fb904d6357c01380af0e721cbc30d8fbf03f20ee4000461b814a3d4430d8a889273080489d461b81c602947a88cf711ca09ac49c825525da186a49ccf511f8a220412a96a5021109ae67b88e51f7200d4203826b1f620ed44e148e5806a0f6c1fd84011f62357c01680af0e721e9432e8fbf12723b941408fc511ca2a2249cc587040244e2071c0a519ee3d4401a83db1f86038c6af8027048602bc39c872f12923c5c49c895c929329641b249398c423f144728fbf03f2503c7ce8d9691cb1604458861b9b2e39fc2c0856d040216c21f1d5571b2d07ae30e8fbe81c73f0c0528f5101c607ac1b2c62b1f7d07ae7a88fc30c423f14a7582011dca42bc0b4c2791e2d038e05d8034814b33dc7a8803507b63ac401581eb014a038c6af8f7502d23ec4057837f0ae21ce43b18a95296a52dc7df85611f8e0f8c1b28fc50b7e3a0c2c0861b1e2e09e477281a121aa582a30dcc9725da186c756436584fa0d9478b43e386fe3d440718eb107e609b41b28fc50b023b1c32190db1efd0d96142903d1b2d038e7a88eb103d600ac1ed8401080e3ee47d88563076a25241c68231285e1eac399929115dd029667b8f511d6207ac015803507b63f0c12089410eca1cec05280af1abd02967a88fc312ba3d447e18cf70c423f1405280e31b2e09ec8578f1683eb2c2478b40a5806a0f6c7a88fc31d62090401581eb128218847e2876508120ff47d8865d1f7e1604398826f116253246cb4035814a251c01a41979f7e155c55994ae814b0d946af81f51f72065c7df80a5006a417449c8fb1076627d20fac035014a00fc0fa85731ea2239499481c107c63f12472c035014a07d47a8825511c924de0e083e383fe227a0cbc197014b3d4401a80a51f720d946af8f7507c63ec4a3c88d98c5e3efa1f1ceb100620f9405787390ec6273a1b2cf51006a03746cb81f5213a3d52052ceb1006a07d407a8d5f0062) (q (ReplayFast.packedGroup 6 0x7ac6cb90690a7a51f20f5c415028b0a147a840e382d2038c0a285cb27ed05160f5814501c63d447e281ed275a0a146cb80df2bbd07b607181691ea23f1414283e283d73ac47e180e31ea209040b48007002a031413b80890c32038c00380151d623f0c7a88241018a09dc7e28285129d05160718169004e4c4c7e18f510c423f12071ceb102d2009c07181450b1a07ac1568f23215907ae7e18169028a065c6af8245050d051601382051f7e07b47e140e3804e05a49898fc31f8a05140f5802702d2462c15880e2833309146af41459f8a009c0b48007002a3f0c0a2861d0c0e3efc56a94dd002255720b4cfc3004e05a40cc8f510c563efc10081f4833305a47e1802703fa07d41d38fbe82d33c5c00380151f863ac411d81691ea209bc3168621018a3ee47e2837104ca365c1a796ca82d305a41598198850f001c00a969c82d33c5c7e18eb1047606641438168828b3ac40a2802683333c5c7e18eb10476001c00a8027018a09d40cc8fc5298a02ec07d8a991f710a1e14387571f890a1e78b8fc3004e066630e81991f7d07d62b6918a82d30ac408541459f2e07bc0f88fbf29be33da071c5330a6a53940e840279dca009c7a88145004e07d47a840dd9dca0a6414386bc804f0374159802681bb001c00a8ee51f8610247a880dd1abe090c062814504e503762048f511dca037407184091ea23b94013821502d2094c1c6440981c63efc7e183a78c5225ca132cf551ea1038e00380151dca3f0c0718f5104ca357c12180c504e60a047e285810c5a0e9a132c0e31ea23b9413f894e82d305a47a840e3800e00547e1802704163ac40718d5f048a5a72126c4e101221862124c6cd2805009e0138249049a3efa0a2c27f050205146cb424d9f8618ac7a84249804e3b947a88fc3049a33dc124862112fa3f12124c24d19ee3f0c7a882650492042c06e8276849b3d442048281049a3f12204cfc31ea20994124810b1d6209bc471876508120a047e2858120da15ac7d88a97074f3ee445888da81bb037446d42658462090c1208d5f29d63ac2124c1dd1f2d013e01f95a2804f038c0038fc31dca357c391804f0cbe3ac401382b102164154132823d01463c5c2ab85dd15d22c042078607089e0e9a013cfc30cbe3ac40038015159e1cbc11882491e2e02041448d9701ce03bc67b8fb9004e19741f392c10e591cbe06282650bba2b4a32fc007002a0914018976b02161d941588731159e197467b80e70202365c4978fb88cbb014c033844b12e5013e39180e31abe3b947e1865d0cbe1cbc67b804f02022aac7df465f9abe3f0c158865f02151cbe0138007002a2b3c568872f0e761cb439b87a3157a3ec482a823104923c5c04082890152365c22480ef1f7119763918007002a038c6af8ee51f863ac4122976b02161d9439882b115a21cbc32e873b80a65ba2397c59f07d51c8e77289770cbb251c67b404f8ada013c32e465f847a53bc78b465d9d165e722abc69105625e0a2aac4bf0de914be256905a8a5b132c39144bf89964c52135c4cd26810996378866f0a5d038e13281971dca3f1407080e284cb038432f8ee4849b15b483641f9a50a41b20eac1d51f5a0ee467741d587660ed467940af815e3eea053c0a71f6905566c88d03048a35da057cea904763c3a055c4591f01029e786823b1d4d02962e5931e80ff050424d404f8ada41aa01cc515093500de622849128ad000e0558003015d00d60c384be805b324c64684631881001e01b80a500fe00e4540825f0ae633dc0aa8fbf005a074c0f381c11dca001ca60402d806e029403f803904be05547df8a8119ee00d41ed802d1abe22dc013804f1dca014c0ea83fb1f720ee4053961300cd075601a83db006e029403f8039150205547df802d04d505562c08f32805b2a0467b83db080e38d41ec8fb11f7e07f4465802d0cba345c7724039814a00dc3ab8eb100fe029401b803507b600e467b81551e2e07e46af80310472075439c8763199a155c7df820f2275055603f9555006d00e601b806300723b942aa807f014a00dc01a8c971932068c12794b1213a41848298d971abe007404882650ace16049838e8280733ac40158063014a01fc01b80350b1a4a7c1e78155296607441028fbf1f2e1fdc78b852d0472357c01c84090eca5ca474f82cf05863f1c6ec908b1efd055601b807f014a00d4200915d1abe365c5b6826480ff029401b81551f7e01fc12687988cbf483c6cb424d80fe05544c28fbe83b73c5c1468fa880ff076c01a8037014a3f0c0aa8fbf0e5e01fc67b94c51dca040420785791d163c5c144824c80ff3f0c0aa8fbf155601fc7728037014a076c32f8d9705123c5c124943c8cbf03bc01b407f806a00dc0528fc302aa3efc3978d5f03b60f6c0fe94b91b2e01fc1dc897283b705547df80a5006e3ac439d8f8903b6197a39dc035006e02947e181551f7e1cbc6af8031048a0f6cbb587650e7607540568f1700fa1862397c72f130a1e6667b94c515491cbe0cb8f170e5e33dc0fcd4c51dca0a240fc472f8f323ac412e83db0e5e013e031858d03fa074482a804f1f625c2c32e802d1a1d1e660cb8f1704761e6467b94c50e5f1cbc772479987b62b143b284090cba3ec431483fd1f71055605280370b023ccc0aa80370eae02920aac037014a16040aa8f331d611da612485cb1dd9) (ReplayFast.packedGroup 6 0x145c01381ab0eae009c28b805704ca52a401381ab2a9a25541908195028a0c940c6828316260c82141ce392a9a0c840ca8be5124e12ccbdc900f0505063622b8c2317c62aec6fe838702a21b1c051818d18190996a54814517f606ac013851700ae0c946d08b30835748d40138015028a52a45d28bc5178600546fe8baf25022e620c6c4390a121ef480e4145a46a145c0138057295205140c6832503565534391832083575534190819515762f9c5fe83870ab217e4b12418d828a009c00a94a912862f1c0c68bbb2d1e2e720c6c517004e015c00a94a925424c9c27c82e701fe040c67381ab15a9051628b802700ae52a40a28325032a553419089550946063436086510a62581c16b8833066e1db41ba8299056659cc82085dd0146087c123418d804e051428b8057064a372c55d4145804e52a40c6814503b7064499383c08357571c15641458d82005423081910dbe05120c6c027002a06349628bb8831b009c00a8911122a52a423081912f720514b8a8264804f52a401392351412289c32f8a28804f06aca2981ab2a9a06340d5802729520c841d3832108ca1f0c505418d835652a40c693270642076c1d3ca0d14565a3c50041db804e06ac0c6932706424684a54841d0f861f720d5d2352952009c0d5885d258a03741d381db2ca6269a0edc19100d6076a0d5c02723ee0cba013d4a903561d0419287f714122734aa684f30bc227f450d8387004e268c2bf81532b2a2732013d1a1142610e41d1802720211d060d594a91452282491a87990cbf37f440041aba95200d43a08327064a197caa6835713d6119450689d103562802232c35713d6194425180dd217620ac41a912d0fb61194b02883a8cbf065425997b91bfa197a3a0d2c5110200d4a5496530e81220601a923510bb594c3b14035aede00d40748264907f368cbf68e5c8fef0c9c513441dae1e138cb8c841c8fbb15f45058a030d820374460930a8f8b04ec84a46ab86161aaa0edc0151332265425481da8f8727fc0ce89e08f4b1a4419a47a3a8021a54b43479b8d2a0c0a3ccca27002a2f0a3c2ca15002a2ec23b1ca6d002a26923b0cd2526124df23abc32700ad037627780dc8ea31b1c18f46df805620d43ed86df2cf51d06396872f2d1e266a323c64714c51cde479801510b91cbe5338015133d1cb6530801513311c8eb8c977a8e17054c736428389e210dc228870b0bba2ffc41588350f8a54941418a828e1714ac59c928116611ba625491da8cbf10dc32f46df82361d0232fca27145627fc1f68a148cbb13cca718c470fae12f441886de8c8f2984535968f14cd186e403863281b31a8406c457f94520d244d1408d8d8e02322abc53528291096303901888131b1c456408f811e53d21d3d653132d0ab6a9b821b0422161c824428d97ae4e2a143c01510ca266a141ca8d0fba49e2140c5db0f3509960c380da828b01ac3a88a6114ce298c360814483b71b0434691d3154d06ae2bf93dc828b15fc01540dd89e615f206dc4b3029500ae2779606804f28a43058a12800f0374452800701ba016c15a8cf700563ee406d8fbf077203746cb8051000e009c118825f1d623e245628c610811036e06e800700b60ad401385671b2e093c78b918b23f9001e00388a501b9001e06e80db1dca08147df80071f8a186c015c92101b9001e06e80db1dca08147df81fd1d6233dc0158f971b2e01440e9802707c6051478b80071f720ee4033872d0ec25ca414682c31f520be47bf4145849e3c8a003c0dd000e03ec6af805b002a08e4b4e40db9b2e036c06ec0dd1ea205140d58ee529723f140ed86251f7d076e0a280dd03565ccc77241ab828a3d440d58fbf0c5e24ac7dc41ab81ba3d44013828122763f120a2c0dd1ea2365c76f81451f7e18947e293131ea9051606e80270ace462c76f40dd9ea205147dc88d901ba009c0d58201207a016c0038015129a5e4a0d5c02701ba3d4402d8007002a3b941408fc50aae031413c8f1704aa08420a2c92b01bb3d446cb893f1dbe03746cb802704ca576c7918255043503766cb8f51127e365c02d802712d63b9410080dd04ca427408440dd9f2e3ac40d08581004e16fc2b38f51000e005464b82652bb646f4791842505063ea417c824d1efe0ffc161949d0b5a1ba414382f111a5016e0a280dd004e06acaaa8f1703b6423c02d8eb11f1203841588d5f0472042a0edc027028a555478b8d97124606ac06e80270b7e4c4c1d381da83570acc0a2c0dd028a3efc7a8802703560ab41b841458c8e3f140a28f51004e40f444041459f8a05146cb4647804e0dc41a78c848813009cb7480671abe00ac1ec8eb081bb102432380272962037478b464788123b947a8802704f240f478b455784624bb4a1744099dca3b7c6cb80db804e5554907405b83fa41a429e857304be17d40fe825f286e41a42b981c100120f6482a805b18b203ac8708ab701b50ab62df83a683ab075415643e38b7e42621d3c58d20f90e366bf82391aed07d60fa8cb2850f45ac86a828683db07b44354365977a0054510424d8a261c2c12642ad9f6633c41db8faa850f496432385e683eb338411c8cc883db005448141eb87020e0c8b741dd808216c4782898a82d307740f08f9081c71e1468a4027804e3f0c0b480e3082a3d440f5820106c907ae01381692626009c07181691f8a)))) (q (q (ReplayFast.packedGroup 6 0x140d88331044a129c36981af166a10748c24225969a063c3f784f5064106c619289f3178a129c3698ba9230a480c06c84ff1775017e08d8748800b089400280270afe017a03cc4bb09724b4a002c3bd000a089402f8015004e0b044d08079136e0aaca3d8a1909de054c19d86c5103a505cb3483610e865a0409b80c30f2a1e24aa4831d04460f343bd81b080f3005401389a102a60cec25a886f10d61b14348947b163e286417582dd024e13bc15287432d021ae41819417140e28441028207018201e21dec005044a017c00a802710d621bcbdd4005844a017c00a80050543009c5104287a0da472a112c05f002a08941508005050e26940a9947b07790a1e261833909d20d5c1438e07054a351c39744c389d244dc516815306761b148a782ab20961e2488c831d08fe04dc82f912685eb0cfc891422585421a442cd82248543017c1ab800505421e62174c7a71ffd0a86274801513fa467c28c405f9676017a112c4b512a1017e013805f000a2ef483d869d06620894455859b004e2b3c25a869d0a264cc4864806f01fa2e5c2d182a129ba31dc59042a18d3a0c0c16f9160844b009c4f6947b176a29a40a984b5120a1a74ab38777163e046c17582dd024e1ae434b888306062e5c2d493331e52008c10282252e8a3b1c4c48ba280bf41ec02f8a6d000a2f0c34e82a12a620d14174811b0ba90ba65699331219201bc07e80ff17365374225830305b61d12150d07b00be29b40028bc3163e046c1a285d480bf017c83d953105421a742cd933100de53741828303066e0adc16d82f485431a742cd8b1e80bf0cc434e907b000a144c53589ef00be2b441a282a315c6046c2618bb705420ba412d905b1235017e53589ef03660d141508ae300be2eda31ec49f29ad0bd636282f502a60c743c791490eb63bc217ac99714c20bd422587e9283917564f88ae30ec5166e17591608a6313942ee8eb91ffd13d68829036899711642568b208947110c3048b2885cf054c173435d895a4a3c69542a19ffe0bd43f440058d3a132c35084a3002a00142898027144626dc18782a106720d743cb911b2cc2130c50c44cb89ea128c00a8005004e272c00284a3002a009c5118015036641ec157807b1342043410d85d51431128e0028b3b004e13d406284a3177d130e26587ee8947009c4f681510d8a13dc350851320f629a41a2806b0d3a130c56784cb176a1944251802b0d7620ac15b904b21a6193c5cb44cb88b212bc0988b2122ea052416f82db01fa1c546d2971f0b4d130e0138a69068a27b40a886c509ee06cc157807b021a0bd410d8bb50eaa165432884a302de122c41c4005800a130c00a8339094e2cec83d876302a627fc26589bb021a0ef2265c30f0a610ef650e812589ca593a002cb3b058213d426189f120f61d8c1a2815109d6243c48984a724a22b8c3f387e90fd6412c3c490cd24be4df40b7822302ca030c0638489026e00bc38d87e1000a2e6c39c872b0e7e5b740928da9070e11143258655077a0eec3fc859b1f39130e83d84cb09d259f43f4911b222a598436287f323461fac92f87e70f12412c00a84a70e2e0ce418786a3115e130c4cf81532cd5130e098810d098626ba265c6a11676144c83d84cb132e1b140a9834521b259f440287e708b212bc0988789063a0adc34e851d22e9132eb3e9203275e0cdc34e84cb0e1d130e34e851308b212bca89814922ea0e8403182df098515fe00a8a228a6316945584527856a3bf2284c9ed0d4a268227ac23116760cc2276c649071e22e220ec6490ca21072265c4cb0d7e036486c4439831e10e4934846592da47e221cc11b02624d2c87f8320883b0e3c19042e7868a5d5a0edd67d24064f3a0d7c5dd032b3ae4b3e4035869e3f849c14027806a065431e8026806b48d41979235006a0b9c01394a903225c746fe97b9264e132c21b81db2e8e472c0d78d8b20da0bac93441db89ea00545d28799062a2ebc5cc83c1078e0e8c1c384a11d9e311c88385ff0236168c3868dab15a100d6b2986a105ce076c35082e7002a009ca548461006a0644a7e86470ec50fbe1188330874f33e495843938a664f4a173c39305ce1f540134393a46a0cbc173c027032253f40d58191264e0e9c17394a9083a0c94190875f072637f42768457106e13b422b86512d1e4dac4fb439385ce0644993841d064213b4a5483250ebe17e401387f713fe59fc25184470b3e0e4c96e8a148727111c1c9845109960fbc7ec869b209110760c89327074e0b9c20e806b143627f42ed8447237e197220ec9f125f6289a1f7c59f088e3f5c82143a7804e06441d384fd0a521144925848d0d9a0cac287879f287e1b5c55d94a91bea344a1d3c191264e0b9c01383ef0d2240d495c84cb0e1a17fc22883a7133e26944cc8ecf13390fbe0c8932705ce009c5d0899f134a268cb478998874f2e8401342e78322009ca5482e7206a5d1c95c84cb0b2a0e9c4cd845113ea280c0a987a4874f40d426591cb0bfe447c50592b9086e4c9c2be852713ce0a9431c880922365d0cb3a42e78322009ca7e94a90322282450580271742266c35289e7264e15f43288325264e52a472e95af21361d7c72c42ad8d8a5f2a141d30f07dd099618182070ff9009e01381abae3a131c258850f24765004bc397aa831b44f44d24145994232a41f48c3c804f) (q (ReplayFast.packedGroup 6 0x2b0a141c2c10f6100160028376848f01e4177401388be004a116c0791a3508a616f892c8447341456d41c78d2629320d4c4e7087502861608e228137014c63140999c8201e604d8005004e01e404c8a070656272c4368869064e27b416082a90bbe06a44d08153067644fcab996b3026e04e43ca87970f121dac969821f01861b241238319057202849024099800a026c0138079064e27b419589cb269a289410f82a91ef628840d489a102a65a0450889fb0b3e02620d4c027000a0c9c03c809b13da0cac4e5934d20f628920b7c50320a61fd40b74163814643b42ef82828137009c002832700f2005404d8f7b177a2e5c2cf832b018a087c14f81631746140c0d48a69035e02645d641af81961d8204cc0050cd23dec013832700f207b425c832b079e113c180940d29da24cc04c812700f649a41e493348353060c47385d71c2105be114822729da02442098535001223841ce4163a1da2e043b6874c8137009c002832700f2005419580c51b422f0204cc2b50b6a3bda03cc163013600149168099223a026400a800506561e543ce878922923ffc50d89c9094e01e4928409b800a3dec916809902c60054152809b06c1058e19c8098813b0d0c1f8409b8f2a1e7489691491ffe45ea04cc005013248b44f584e5093e0c9c19582c101363dec4f792510fce1fa4825876f0f1202744cb869d02a6214442a80c510ce0d1414f937d04460c6418f816f0186031c15b86c9026e0c0c15c81c70ef61df414987210c061fe44f285d90caa16741c481a90ac9027683d809b800a0c9c04c922d13d61394429885713e64dec4cb97bb030613b204cc005064e0cac06284a302a248b404c809d248613ac04d8f7b07823ffc3f387e90fd6412c866925f21da058c5d2914717220d142bf409b9752026c5dd409d94c61cbc04dc4491f3102661608005064e0cac06281af245a0f6c1c88fff0fce412c3c4815109d61fa48668165013a02640b1811d045a026c28184a309ea144c3668553012e1fb440687eb24be19a434e956706020c44293857f066e42fc38882db0bfe50f487d8adb23d115fe2cf849f09d615fa293d27b17250c0628195c106020eac2f2409b920e242c10f834526fa5d6418c80c7013508b62758005245a0f6c1c881af09460c9c19580c514d6087c11644f5800a06bc25183270656031427a9243178a01ac5ce844b0a4d15fe588948b091614c61dd8463218d149e1aa8345053e3f440818f5689eb368453744a3800a0c9c916863d0306054427592510fd243340b28163023649a4002832703060cac06282b511ce488a116c0c5053e29842cf844b1aea128c2e985df14ca298c22783cf0a0608b493b840b19763c72277c29f0c1243ea276c005064e0cac47380c5043e13b41a38da113ca27bc14f8bec89db142c00283270656031448b8b0b053e149a25dc3cf089e5704a06893280ab063c70180552aae53b47ac94ee877b0d0c1de44b990de00544824439934e005453742e9867628b40a986c505d11076a238e4f28524fc2192c231031a1fd4175ce4f285a511a0c6cd211a6a378a02ac2311c061fd448f402b9a7e091473c40058056009c02a8005031a256c5df418d804e01540158a23064a15440028da1184100ae002802700aa00ac0c686c5000a009c02a802b064a2d245128e1d10561e241738a9d04cb063c16e418d97820054512402b80aa00ac0c682eb083a10e4013826506922884bcc9221143204344db4439804e27b4132c349002a09945de846119611076015818d000a1e8a175c027033729a400a89a0831b00ac02a819b064a009c0c689a1139628842ee9593107a446c14086db083a281a0c6c325004e36845248b450692564c16b883d083a446c1408b2e8057063402a81af247a0d1c41e911b25fe1b040138265002a28640158a2084cb27b45da882d177906bea00923b0d2a0bac16f82652661063602a8325030a1fbc190818d09de1b0401386fd1c92581c5a2418d80aa438c08d81850fde0c842778325004e48f441e90cd2236392493689ca80ab001402a81af031a0f321f8c361077b1e54414904b225a12ec25c9522831b0ef40d7805507e200540c643f18ec6490c4f843bd800a06bc02a83bd079b2f1c00a8a2a877b01540d783bd0d8e1d3c4f843bd802a13ac1de8bc328fe2e6a1dec01512222454bdd41af80aa00140d7819b077a28ac611843915450ef60cd81af00aa0c942a88da10fee2694346870a871f4dec4d241af80aa0c942a88005030a06bc4c6898f126a498c47383670b7106be02a8325030a154410f834711ce0d3478d419b871e0da4a0082df2ed1015602a81af2802192416f919b224e5da4415847d066e066a1c7ce7121910cc69238518836349045354055835e1b043a781af00aa06c216ec34d126a39f202ac3250d8213a49bd805505ba129c0ca90d9083a1b4c2ee8a4485bb292c2988321044b063c3f74055864a0d340c28fe102fe1fbcaab83210df20b7416f8143107e01541bf8041230106c60d786c109d200149bd81b114d6129c55490d90da613b43bf41b1a2fe4bfc9c98bb6835f00140d78015036251ec9b78a1e83631b1400a83571452129c369894321b21924328838f143d06be00281af28f612d40d8832109ea51ec190832507e227420d8c695000a27cc5dd86b70c9249ca0d7c6c509d2) (ReplayFast.packedGroup 6 0x167674d859d26791d5e76e8cdd03de39aa3a7c6291e911d362d4957e8e9332b4650846318851d16ac6926685e30bdc08a82f08e87023c57c474183ae334a39fcebb1f3e07bc67e472f804e0dca390d57b2fa25e5a38dc4ed06e51c662768e408e1f25640a140dd937a26ec4d880dd0ca2176ca9c470b8d1a1944b4b92c88073135c92c858b00711be64f1937b132919f601280568cab10bc21883ab2159191e02586468bb328342ed8a2a89033f9c3fd446595ee00944dc43e195ee02644dc42df8d2a19520cac2e1180e11d2047c05f0ce202640128195153e023c52e84af2d3616d451d85b7061a3e7a047c0250132017c0ca8671153e129c0478a85284e1f9c89682df0df1065604c867100be0654257969b031e11920cac05f0ce2026422c9243184612bc35f405f8bb21b1402f808f004a141c33e84a727d20654b3e874914aa1f9c3f487eb0236433492f93a907d20f841f382ad09023e8c5298b69145d19f602f8671011e00949a48a828bb3023c04c85d9094e46143a486490236108438a45d98d8a054402f8671011e009454196a123e6292a02fc70b0ce20264230942b248202643ea818f17ca017c8e642df826212bc0a484590a26226c1a78def0bb2163c97282f70cfa0b7a338c0990ce21c3a31ec63d05011c3e387818f2192046c38bc34515c51c3e3878025154600940478a8509d61124923851e8e1f1c3c04792432692063c5e7805f21911c3e047802509d61c3c25285190da61f9c91f8a868e1f009453e80252ec229c216fc51305be0d3c34e95131bde052484285910f060ec22c1c34f1aa1023e0478583094e026425782e724861164385818f2d361afc58096bd171d1c2e0c787ef0131160e04c808f004a13ac3858a7b095e13fc2c1859f08961fac35787bf24be4d440988a5d061a5a6c51d470b813212bc04784a705cd023e04780990db312bc22c86bf8a2637bc34e969b164119c685987d485cf449c3ec8748811f026404782e718462f942528749224e046c60242e7811e490c01284eb0d7d023e27580250132023c173870b09fe5ed4338818f01321b648e6833717a91c2e27f8aa30176063c53e84a50a32112c43187e90fd6174c88d925f2b8244545478649074634ac1ae838525865afa173d24305cd1b660c784ad0d2a5a6cbb491cd022a422c38f893085cf023c04c802509d60b9a194c38506510b9e19882e686531a5474a814a85cf0ac40da84ff2f6a19c425684590d2a5a6c51981c3184e1b646d290ea811f026419784ad004a145c0478e070f1a063cb4d80a0811f0264385870f065e381c17384ff0c0206d4256846111aa26345c7818f22a20ca40508f7901c63d64094808e85cf40dc415878905cd1c3e01284eb1546293c81b88352292146453e470ba48600942758da11486146489793908a63167c29846fda116500237cd23d15451a6e2818ad68b07146453d457f8182107a234c4b50b050dbe2488127028d02662bf915909d60c8424f857f01320dbc77f8fff0fd240ac3f384690fd6497c86687890d06063c24f9509056e375c5c58b650b3e112c9a5811b1f46050c2da806326ba394a234c41922c616f4a9886490d3611a4a9e818f27bd0dbe04c857f0df245640a88321004a25bc37e8a9f14ba063c09193bf1d7e4acc51d8097086e0dba37ec49f004a13acaa3926f106a452428c8a528df351642bf46c988963ee22c1c58315e915fe5b9832101321b247ff92430fce1fa43f58eff2096433492f8b8d16ce112c0a883450afe4d2a364c0250d921be452f81232566112c53e46f98d920094275947f14a647ac879923c8d93009427586bf154102660c780988d7f0cc453c44ef896a063c8a8969b2eca1a5486481c7822a0c0c0e381d088cf15042a386131e21108682e82f68797416cb5a82f086f70cac00340258a2e1a3c012842106f6060c35084eb002a0f2c1d29269092212bc08d83c108ce451c9598b51267a2d4a233c4a717a20c4428d92b30fda2d445aa880d252a13bc5af8b0701890dee35080150656001c03d837a88430f2c03d80790a2e001a1e5c0150d1e00943509637030647e21d4c4dd08610dee2da96371f7d009635f86c90d9a1be43478015121a241c484818309d60d4c83d931102fe498c4b48b5b0bfe030406a8025176e2ebc24f81230886146c3f387e90f8e40aca50842127f64f0c23383cb07460ea41bd46f98d7e218436446df8a32112c2d195828dbb225c48446c98d1e00543828bc509d648f442191490a322e6235fc68f06561b7235bc18502fe24d460c46a5a886389234bc61d1ebd09960c2834d02fe43c413290a928711a3e0c2834d04ca3a446b0465fa85e3bbc7ba465d88b2202a32ac4cb0609193e03c96a28c8f4174464463d88922fa202fc4a500bd176615e8b7e8baf37347cb45b98c9216e22eac649023616e615b82f28b3b192408d82f6855b13dc156419589d206522cdc4af0f8915be25096268acb009c7df42238486088a293c079125113d603c871889db01e402b44a380f2575221dc0791c3d0fc60138c9e87130c843974333a45a36fa179c07905e50bde03c82f685e301e4178432f80f20cca196c07906590cae03c832e864f101c4b2431f8d9e1a3a18cc0790add010e03c8042860301e4bb642ef804e450216fc07920f10b6e03c8c98857308c4a0d42938582))) (q (ReplayFast.packedGroup 6 0x24cc13e8263065909f61e986ef203e137c077809504960cb2114d6ef1ede3fdc3178ff0803312bc916850108b200642c7858d039a161c3b68c7915e1024e6448caf18be329c1688ac08033024c34f853f245a0c1418195d3239a0da4a5f80930d3e14fc91683032ba6469437586e5057e0064257850108e2116429e80a1278a08a495f83f704fa0a9c9a9876c854f14f4af6427d8a0211641999009031a4bda049c69f0a7e14f405084af245a1164049833304fa0c0c64c93c509364bdc1d7927d0a861504257850108b24f5475583271cae11c43718129231109f664c858e8127024c280827d09a21bd213ec0930a7a4fe422c84af0b1e4f14916850109061db2132c2651eb63d8c30f8f6484cb099431486231ed1099634b8f5c83933f94313862d1fe5042e312862f1fd5024e2578459245a14042f880930eda51dc0e6810b278a120a085cc7b18d609e46324093812617c434f85430a820284257850108b2042c24d92bf075e04a4794410b84b231ec63594bd04fa32aa049c5f104da024c2f88501234a191c72b4093814214043718c99095e11640ae80930d3e150c2a0849b09c24afc1d780911559028628082e480d30c2418589b880ab028410f806900e20acc14f8054814301c434780a113260b8c8ac89d100d24dec2728504814301a4409809880d31a3c0c782e300d2042c8ac8821014226f44dc89af29b6335466240a185c616d40859159014228a415889fc81430b8c08591590142269c4cc834704c90286171810b19aa01a48ac807101422804153821f1c32112c50b81c9141a139c2ef8d748393144422781c91e3902860a9810b19aa129c0348347249e3e54ac98649107a2104421878b101a452436384a705c60a9ca1380a113aa27d4916821f1686181c2818323088618cc15b89f70ba60bcc1e58e848143181c87d406980e2042c4c982e322b22744034851726f613944e4922d0f1a063c05041c98b9a05ba085c099095e0b8c91680710a02180403491590a2e072419b810b0f1a197c14c836b2e49042e04c850108b201c428b80a106d6197c36c810a839301a41b88299013212bc171922d00e21404300845922b2145c35e86d929b501a6171915900d201e4038818f037a20840e4429ba39a12bc09491510e8d072614d818f00e20bfc08589d1132627341a481c9061a4b34a939305059637aa17fc29b031e38cc6f981a7058626f4a93899083d3390c6f981a729b501a6038807901320b8c28080692c72063c8ac91cd095e046c17f833706ce2b8c2da85b71f3e3d9c75d81e90216368451e42ff831e0264257814b239a04a403c88a705fd0b8e1718071065e063c5ed42e3851a023c03885510d0226941c7834f28b2289c2da8cd505c60d1410f8f18871f0a340478a2b071e289c34686150642139424f89a52822112c4ff438f8c2a0c84272828d011e19041c74615851a023c11280710aa227844dd81a7065e1c1a2bfc34b1325149e0148e4488770b4472e42e5895e1852146c005051a0264038865b137e149c038835113260d3c19086d7031e5164a848def087616d44e682e5208219441a28fd28a4f0014038828d01320c844e885272efa52242bf89c68a4f0014293465b800a0a3404c807106423a04277c44b13850b9697882e52471001636b8071065e063c146809909de2dcc00282b30b6a1be435644ef8dae01c4197832109de1a0c7e386510cb6277a387c23d1df91b6602d8c991c7e5de2146c28d0dae1a02171d43d0b9a1c420cac2e303291ab64dc82a70d5917664ea90fb13bd0a3636c828d0a4f01c42ec852713250a36257828d0dae01c42ec818f2d3616d4197837705321ab437cccd51f7d1ab627489b913fa1774acd45839be639641228d1c851b190436b947b0b06023c1464615825e58ca2ecc6d7011d0a362748071051a264c4d385dd271620d48a4851913310a3627485270bba1764324960f051a20d48a485191401176629385dd095a1a5427486b90b2a0a3414f954f1401149e274807113a249d442191491c190a36274828c8a0b1ab4b4d42ff9bd20bfa1bac2791db90ca6253868d13aa181c22593c880e31dd403842b1889648f43038841101a1e52132c44b168501c61328071108a01e401382b109da2772158c265056201c4422802716e613b44d08a2513f659045104265908a01e4047826513c20ac44d280711456063c4ff84a52c7e20845134265908a01c404782b100f213a413286f885630ac43e04265831e208404782650d8a063c27482b106ea0cdc3a289a3164627f2132c18f09d201c4047887b10f22804252844b0a32176474088630fd21fac05d83210ba6446c92f84af135244548ea8b190c920ca45144071908a01e420c8513004e0d3ca848def1fc21c4422e858d0d7e0994257879d016e02ec05885050aa6149c2c6818f00f218543878fa3022a01c2387c58d29825384387479d908a01e4a84845d0d7e12bc20c834f0e2237bc2c682650d3a063c03c82b10f3a3e8c03d92a51eb239bc51c479d8b1a52e4a7081048f2f11244d8479585462f2a2ecc5d9141a1124431435d8c920d723c7d5252c891e0e57f82768577117c15d91748eff112c8f4477d8d263be23bdc5012bf11dde26b84d1278a49623b7c9e3004a2e223b6c4af20ce508cad18e568ed7502c11742fd85fa2c823b0c34f0e5d) (q (ReplayFast.packedGroup 6 0x3c00e91d91ffe1fb440687e72096212442b831b10e606b41c183812b9e030421a85ff10b60a9487d434f866e4aa20f5c5390a8206b418d85ad05de19248ac80df001e00841c0801d002e21cc8ec885710b651c494c885f08f240cc0708bf281bf456400a86cd035a07ac47a8503069e11e422680de869f06b428884b9004a154a0f5c01512020c6c486837f0a8214e42d6921d11e1037e29480f901be07aa1a6c071083a00d218dc1ad0a22543216ec919002a21ea155c36d1f2509d6038832e8457151c00e822b030909ce62e825984e600d20c9cdf91bee0b0c6f2418984b24a8a0c2c275289a00d20a8c6cd169503161de834306bd023e34691b280b3032c06380c30e4900d60c982dd00b200540628151011e22ec01a84ed00ae06142a88189149213dc1558b48830b48dc0c2949500b5062602c8151002a1904062418586fe51ac4c3408f82a2016400a80c5011e00d404c94990ce100d602c8015018a05440c988bd030a01e402d834f063600d41b894c52b2d06161a88058811f016400a80c5011e026402b819300b20054062808f01322d241d284f10312061452482ab82a212d402c869523a21544a92882f1056046ca9385b92229062602c8015018a023c04c8718811f064c0a884ad2932023c0c48b49069a19d423a846f023615440c98059055620bc52442ab899a016400a90f1018906260a8949905560162047c15100b2526400a80c5011e016400a80c503120544a4c8551095a064c5a48a49069a19d49f384748327009c0c9415180b2054416e805700b205441a8c0150faa03121a6c05700b10b7602c801500aa0312155c015011e03120c9c059002a0f24720415180b20054062815103260f241a682dd1495064e0a88059002a03140c9805902a22aec00a80c50ec20aac1a6cabb0796005439180c485572d34a92882f2a4e20ac155415180b20054062818f06a2016400a80c500aa054445d88bd168a1fbc1d2845709e20d34524850d06b60cdc1a78b490d8e564ca929387105a032c41e87ad0fa6154459b87b9126a0f1459383dd165e140c2278aed085e50341b7893286b7016403c801506e603121a6c34d02fd0d4602c8015018a01541a88a49069a22ec35b435181822d141a28015018a4df49c38755169243343c5911b22b2154419ed26d2eaa0aae2ea926e824b0d2420492e880b3016409289d105560314347857e855704944e8833d00b104960928993068a0162092c05906720d440624059824a016402a89ca80b30d6c15581252a9a14ac88f932325720e944e285f90ebe11441c38fdf138e4d6499280591d3227421adc2ab139a0d6c4e58abb0a560f2cb4793ef13890d6e02a81248557063c092c12513962aec36b80270556114c3f2405995760164302835a855704944e582ab004e3ee21adcecf07490aae09289cb0556264c0c591a10a5611044e342ab8556594c4e642ab86b627142238b40824b13bc24189d1018a0aac4df84210aa2134c4e687050026264c1d281530249134e8f196e6884303148ca95ac855741ec4c98421139a3dec2a895ad0fce1fa48258789223627347bd855109d244640a986c5145a445409b82ab163a44da210d6e70fd2446c269855109d2598488a83a50c921082269d07b13265b9c3f3904b22321224ae780c10fda20343f991a30fd6497c3f4902b245a0e9415283630196271c4e1962d21f627142ff90068907031424187df1325120e241868d0a09120e2698483094e141638289cc89a71bec0c18e0e890713a4ac84173a5fa40340b94421826212bc38a915708410f2e96283a48793064c06243a58642031400a89c882170a6408581c8871f36246c786a31b290da634e956680271a74ab3801286472e8c00a8a068613005450142ff868a29a2171cb59061a2b3a009c89b00321b348ac850108b212bca89869d0a2642ac94b82e30b92183400985d085c712bc823854f1be2199c1968c0119450a9e481829b804a214a13ec8cf002a2132050cb5116be2d541f68b5a8127226400a884a8033006434f84af245a116404982af039a01ec1d28333060603ac10b927f278a160461f8caa812712bc22c815d0d3e14fc916809301424564a29818f00aa473444a86170b1e221c64840a1895e006413e82e30142140495f80930d3e0a6c37a906f054e14b2171c0f701e6050a14dc5f1056909f69168459095e04a429f95d30535024e00c827d01250a6e34f9175297e1c7a13ed22d031e0d9c14d4093ac7216d4916850100321a7c05084af08b2024c2c6858b09360b8c16591a50dd609f2171c4af05964afa049d22d0a021db434f84af08b2024c17191a50dca0bfc24d851519f2312c62b8c9b03e2320217fc2e300320f2407e91cc85cb02cc1e9901e85c748b409482e301261a7c91685010eda150c2a08019014212bc22c849b0b26073c01184d3099e309407980e71e760252049c69f014212bc280845901264afc1728af109350b9691682e38b220b2e34f853f1129024e34f80930dd6150c2a08019014212bc22c827d09360ebc165812908da008c4998b1885971164257869f0032024c375827d09360a9c45f80fd07910ac6518801513210a9e08081032ac509f62678c49020603dc80f4093ac7248b4280876d00321a7c29980a1095e469472b81292516024c2a185410a02116424d83af0046) (ReplayFast.packedGroup 6 0x169c17c8e7a8043074c038822d004209d40d385cd184e05ba0d3c071006a09d414a81a703a608b43b8436f958e2b340ce8ac886db0b0402b436ba09a06121b4ca63002a266a188c311172e11045d6435f84ea0caa1a6c34d19110d6e7448f4105863cda1a8cc8918be0b0c63f434d98be0b44657431b9d123d041688f7085bb38cc21d8df2859312d435c42bf9ad63aec11c8f268573163494f42ab8eae23a40f18740802f0d9c038801700690a6e3ae8eb083333ac40cc8fc284af01c406480348447095c14d82c5044636c214dcd3d1a6d095e6838237047a0b146a041a59a72095c16281a484af3cd46a682351e0106966838db4804300840d0c071006a0a541974021804206940d0807900e20cbc58782bf20a2191437785011d86374a010c1a1004107b60388257006906960d08071006a06940f68257855631b20f6c1a1034a01e403881ed06ce1f8c7618129211a0acc3a341ed80e200d46e1951b0ee106960d2807100f207b41598de683db211c0d2c1a500e2068401a8367065e1bb437282b9059207b4a768071006a348c14d8dae83db01c401a83670572414c12b8c3303da5082164c07120a63134627942085730ae412b82c905ba09142918d4285bb3cd41618f3e859308fc63742b998fa0b2214dc2c511f907b66268c5b1861069603881a1065e069428085cd0ddd06966d3807100f239bc11341a180e217e40c78035052a1bac0d28e7b00e217e40c781a50dd600d49f5829500f206820d2c0791e125eccad441a1aba6374a0c9c0291c95003615c81ed0dba0ae40f6800d053607b415c887d05ba244400688cf10a640b43fd88ff0fd243340d0864906d2064a0d0d6ab2349064e0f682b910fa003448b868d10a61fec3f587bf0fce412c467902d11fe129c0cf81a1034a4ddc353830d0b2a3f8444c83370a3a085c32693cb02760a440c942dd857207b4467800d06d211cc48b427d9c2e37cc11c8d1c83db0ae413e81ed002a225c43841ed86d20054b148878801b07b415c800d04f9007e7d38034801b06449938027033e007c00681a5026a0b746e241ed857207b218bc1a3033e0fcc9ea803484df09bc755803485bb153429d8687223e1a1215cc2dd063601c401a82950346067c0d28e7b0dd60ae414c83671d6a0c5c7498f0304763e1a18bc1a3033e0c5a15cc31b05ba01c401a8295033e069473d86eb03460ae4a248dc30586352475e431b84ea0b760388ccb006908ae00785bf0b1249642a7863f0de5087e299941e84333d0478382371f4107ae02a80a0835b422cae986450ded059e66d8edb03de39a208fcb59002a2772050c0a113ba028400a8b5922b2015a050c4fd28a643a4259819129fa52a4292843708a2028400a89e313be27544ec8b1713ad038e0718b5d002a2782071c18f00aa038c5c38b65221a018ca54954d07e2046c5b7832122162e2a071c05501b62e1a06fc29f043e4a6c46195d71ea63bd466f95071fb63bda02fc2192a02084200bc36b01c5003e00b800f00be514c0f54017801e015400b805f001e4564a2989810d1a01c4bd88034801f003c02f837f01be047c00a887f004a12e49bf818729fa04c433e411f81be005c0d6838110ae21245e891a110be12e442d8f6b0fce1fb4896880d2aa60d6c43d40df81be226c00740df81be215c15280df10ae0b74007805f0a02005c1bf922d1cae213c32486aa81bf005400b82dd0d1a003c02f850106fe38e447884b91cae13ac732405f81be017c00b831b0a8e150429c85f30b5a047c4788915232e23d208fc0150a72037c2a385f310ee217c2ed80170636150429c85ad28e23fd206fc31b2382003a02fc05f00aa01c401a85470a7217eca3080df12f221bc49d85e1014635b206fc00f06fe009c915822a80bf01c400781ad06fe151c29c84ff0bea3a12010c071006a0d341b68582802f0c6c00b898310e60dc4010805f12e100861b8954d001d005e18d801712e2514c1b8401780aa0dc2007c00f1bfa06b2007c0df023e003c48a831b121a2404328835f11ea152c29c867f0a8e17cc8b6400f86a20e0c253801506be003c2ff801710be0a9400ecb050c6d005e00a8166801f005406f887706a20dbc1c18015001e008400e801723b2129c788843712a6146a1c1c35f06a20c6c06f8963130624f424f86d286e30c6c439801512190dbe06f84e509d2259a1afc3db06be0dbc1a8811f01be0c6c00a8391122a1944486436f81be0c6c0078021003a005c43b88730ca247621afc31b023e037c2a585390cfe0cac7e343518972047e08f81eb80aa21ba0b3c0df10ed047e038803501be02644bc831b12e21f2c190854b0a7219fc0078021023e01e409a88df038a47ac09187d71b5a059c41882450db5047e06f8099063625c43e5854b0a7219fc7e340df86360d4408f801501be25c404c890c81bf047c00a835103d6037c1af84b910fe2464b9f87fa86bf047c1a880df00e200d404c8467063606b42a385410a72113c49d85f728c216b4a2f85df014635a208fc35103d6037c0078021003a005c43d91d9109221bc02a831b10e6215c0358b250bfe3c44076811e86a3037c71c41eb8a16037e0078021003a005c06f915903d6476443783511ffe1fb4406835b90ae21bc0d683811c0a0d6c5e8885e86b70c6c43985ff28e225821a8c1eb01be21bc8ac8021002e))))) (q (q (q (ReplayFast.packedGroup 6 0x36f2291c52306ee02ec28582510de2185c2a584bf20b619ec33e88888a47140c2a080790a4509961328a11088227ea132c44b088627da0e4c1c913da27cc4f484e5290907264f580251769042e132810b0c5607220abc0b302ae48022e5c015004a2efa2e4c071065516f628a8d11033e008c12b804d081903260cf80c9032a50122dccd4f1a160b346b8435980f60422118c23106b1069e11881a686d708c41b545b7846241fa010c231004100d671e80348b6708c49f14307860e00d22c9c7830069164611885b2817b02f401a407180e200d22c6c64f006915fe11896988ab308c46144249849200d2214c23108510cce11883328aa708c43af44a3894600d22a8d0cb00690a3614680348a9f40a401a454d980200d22a5d4030069152611891a88a8f08c4761401b8462006a2a1c2311e6115061188e0a8a772c1c01a453984623162295c2312849148e11888c28a17430c01a4505abba00d227ac231229913be848803489a708c49f244bb8462418225cd56f006912b61188f1e890708c4b524479846244ca23bc23119c911ce118929a88df08c49bc446984621732233d5cb0069113611895a8887708c43fa4421846257420c7c18f006910761188c50881708c48264409846251221f9c2312aad0fc611893d087c308c42f143cb846242ba1e4c23120a90f1e1189052878b08c482743bd846240c202fc05f00690e962f4803484d309a401a425f84be00d20dcc1b90069071611881c484c7098c01a425b84b600d2133c2670069094e129803484bb097401a426184c200d212ac255006909461288034849f093c01a424b849600d205ac0b5006906ce0d98034838308c40e042b584620ad21c1c2310bf102fe11880be84ef09dc01a427184e200d21c0c5ef00690dfe2f68034837706ec01a426d84da00d21bec2310be90cbe118832e865b08c419642af855e00d2058c0b1006902de05b803486ef17c401a437383d610ca05dc0bb00690dc6bbb8022847708ec35c43678b0e45ca1acd3d10aee30a40a141a7a0aa50dca2581a6824b054c09243218b96016a007c00f0eed0c1e007877a85f7003c4594039801e00e205ec00f01790be6007869a85af003c25d42b3801e0c1a146c00f1d8d0a1e007922e84af003c499423b801e45aa113c00f21ad0896007888e83d7003c99d41e9801e5eea0dec00f17dd063e0078f2882df003c999414b801e198a095c00f26c1038e007925881bf003c84340dd801e46d206dc00f21a90326007812a8147003c8d34099801e456a04ac00f201d01d600785e480bf003c2f3405b801e153a011c00f004500ae9ce91cf047600aa02ac9d7004a295200bccf10c4633ca002c017031e00141598071006a13d41bb401785822dcc002807b05663e8c038805f002e00d44238055095e39bc0e682f9044e016c03880df0069016e10d95c72c1639dc17d82c71b850156b4d8005800a514c00b805b00aa26dc03a818f07c251d48fc4075801e005ca2988a108d207ac1b686cd2a6216f4143405b800a48b40f5805b22b201541b6405b800a514c00b8055136d001600b8071006a01d4aa6805b000a26ea02dc18f00b62cec38d801700ea5534146874280eb016c59d818f00ea1cbc00b8095013101d600b8071006a26ec03a8005800a26da03ac00f1676005c4de89bb10960c8402d818f00e200d4a5496d1135e17e42ac89b113220d2c7e5405b967601c402d85f9295201d204ac0711b4200d203ac01700e200d402a807480b701c419b8b3b002e00d402a805b00eb26dc6d08afa80b701c41978b3b002e063c25994a92a9a036cbae9151064201d406e805b012a22a204cc9bd01322bea02dc05b06b1025604a96c315cd025632882d715d65a3c570405b812a03ec07997b900b5025600780e3064203241598017031e01c40a5811b024e008c04a805b2952156405189b102de1d7c4d7843708a2311c1e389b2814752a4159801700e200d40de8ae915be177c0518d62837b01c458d8034812b01c408080e7037a0f4c0df826b012a4ffc1ce41bd8566005c0c78071006a4dc471d416f937626c44d785db292d052e19082b3002e063c03881432ad204040b7905b038231440df8577059206f41f0814b01320d9c66a8fb28297052c23b8ddc837b063c0a181012f71037606e89b882df063c12b414b95ba111c57240e3844a0326159818f019203cc949814302de038c25781e881c7063c079814302de046c03882b3037a005c19082d9029612d434183e1277a038c88b8abe86cf02643cb40c9831e01c401a82b3037a03220f4c0170d7e015402b89b6804314ec2a4401780e2005c010818f096a050c0e996bf052a409c743402186ce24d400b81e903a6063c0388295038215b47df818f06ce005c75180db00410d9e00b81d3031e01c40de829482df01c4a54954d1d8500860b780990b4616845ee4017804203cc0f481d3031e01c401a801701925fac03894ee802f0084540818f03d20dcc07980710fea005a0f4c18f00e2074c03c81bd03d20a560e982ab1c5a09d639f827503e207cc6764275a3fe3a820f4c00f00e2063c01081d300f206f40068367006a01d49318275052a45640f4422d882603ec20541bf81e60df20d3c4bf037d05be0e98cd50b4627f2010c18f06ee074c0c78071006a08b44238275052a008437588210b6a) (q (ReplayFast.packedGroup 6 0x13c0a442d781fa03c4138409981322512150c6a51c65026612c807900e212d4157869526a6026422c80432de239bc02486fd04e2532c30c955c813301c425a935324765ad434a825901320a8216ac2d50c4e18b47fd42d59fde0aa63108ff081331a5425a8079001a0cac37e86610cda1bb4a6588831a5a0262150c0270936131426785110342329407c8dc6853b1f8c02a428d9d76377c16a8ff884d353446664265932202744d6425984b20d7a131c447172d0966134826300e21bac3738377194601543758dd300f239ecae9853f0d32458408a831b026a00f4673960b04360a941b78ad0815b00cc038907508c61eac39e80ad002a0e445da423b851639aa115c5112cbd089e04e89ec8393009c51b809d159d069e188801504c906860138311013a009c0d381a1088229da0d3c44b088629ca0d0c02715162eb404ec15303420d5c196832b013a004c00a964f2d02139439a9706813b0d5c195832d0342054c19d8015013a0a941b09417104e032c2738a170a16283204ec35702d60d540d081530676027424295270f160adc8d88751092e56e464e842b093505be0a9833b118901a600a80688133144c2d593c502de0264ae483b0834306840a9833b02d600541ab8027034e28941aa86c72ed20adc393831c834f06841ab832b00f21064013869502a6005400694010cd619841138a11066a27ea0d0c0550342009c00a83572c3e195c19581a7002628620d3c1a1002a015401396291449068600a82a082cb1b5c195411f8252008a04fc01513f9015603c802700aa068408f40558342069c02a807904562d7c20c832b02d60e9c02a8079068a274c0e48b5b0bfe027c87e864c813f015403c834513a613ac195832d03922d6c0a984a7119a234406580c701862d542858b530892509c4a587e70fd21fb409b8789219a20340b2809f0e3a1de4714827b2bfe2d42115c05500f208ea0e4c055034201e40e4822b16be08ee92189d28457072402a81a100f20d14348822b2416274c57184b502361df458f88168457068419541a7834e009402a807913a507260d3802500aa01e40d089d2818b116427f865d09c25a144ec405580aa01e400a89df0e0a015403c801513be0d5c0d3832d0656054c06289e30832593c27284e713b6275c336854c818b00543ef844b13a9015600a807900aa031492489e0818b015403c8027018a07248c9876e839301e420c90ab018b015400a8079034e03144f1833b226a004c4ed41b7968e278a02ac30f002a01e44d581b702d60d5c006802703064b8c196832b05f6275408d833913b64cf427280550a760ca43b741b7861e005403c89ab067206dc4f19785053a005403c81a72f0a0a64728955f270e139c21b80c113ae02ec1ac41b786ae0cac03c81a7094e005400989db09ca0bd20d3c1a100f2294400a899482af0a944f440d781aa46e201cc039004a13b406b81a7089e03541e78bd1281a0eac32a861302ae16fc2e385bd099a13fc0bd905b081e02ec07b92da834f185c06bc005272a00e400a80251782035c2768fc481af17fc3028bd9175900e601c85ff17b21e1a064c5730b6d00e60649395000a00e451289f3054a13a406b844f01aa3e0c5e8858b1402184c22586df0b7e3d847f789bd0bba0aba06bc2a50c2e285c7b784431fe2040c72d403981924e540028039033e07240db89ed01ae27a40d384a513c9035e9ca89ed089e03547c180d713ca02ec22583ef1f71069e27486c10886069c28d41b78192001401c819f036e0724360814d06561b0c380883d0f164b4c05d80d71f89072626681b7830605ec06a8b14834f1f9c89686c30e0103269ca80050072172c5118a2b13e2032427f8a1d0c0e0d047ff87e7225a528a064d395007200142e58a2b033e181c0d380bb01660fbc0db8fc50c2e4a1422783cf17a2503474282d708de124406441b78ae616dc7e241a7a72a00e400285cb1456181c0cf80d7034e0fbc7e241a7945627c430382a51ede096c7e240d78c2e4a147c58bd12b820eac2db828c80734e540db852301ae069c12d850b0072005415286170f0e3dba0dbc005065a06dc2a4803f000d06de01c82a900f23d4429181b700f22a0400341b780f2140c37a86f119b24b6c9eb854081af01e406b41a786ee02ec2a58259097e0abc8334039800a00e44f6867d007200144f684ed0a06067c0d386f30de21b3c368857306ee001c20e85590b9a175c5de41a7807200145e081a7017615042a841a79b4227b201cc005004a27cc36380390a0600140db8473034e072405c832d0a91072601290e10baa255c4f741b7800a148c0128039036e153428580bb06ee140c2ea89ef0cda072482d914a836f142c05d8377033e1b3c36884bf0af2419c15785d504e627bc372816f0a5e08ea01cc005004a27cc03c86c70072035e1bb80bb0a9615043784039800a00942e889ef0a46140c0cf83d9036e175422780d51f060f3c5e8940d0922126411580d7007108ae5e88491079e113ca068079033e02cc11582570193032482d45d5894e27cc44e89e925ea110c42088430f9a452428d84b72a962792115c503033e113c06a8f83079e2f44a068e850456124401cc0390b790f6628183c9135a175487083d91d0917564f9889d13d24bd42218841101a19622e8c19f03d117360b786b48a83136c28186e30cf6) (ReplayFast.packedGroup 6 0x8f611e825e829b14ec21d814c8a77009ca1745378b8a0df2291c5b50af5131601383c52542040c22893d886a306947a842e181fa052204cc0050e0a026216cc12315990266a00832d01310b2e165862d0e9d0b2e7d9862b1e8d0a761709216844f28ec04e8ad283e3009c113819a809301241ec4145999e07c40a24263802a009c53490b714d5084609183c0840f112413142058e5a02744f2412f80aa0a7416c908b06a20844103813d025e11649e290a0825f01c414e82d9040a081c09d82110ad2192403c8685039204bc673420780aa0a7410382d884230a7416c8211055e04ecae3421180aa081e84582a0840b0b2c1028261040e01ec1084207840a0b641658261040e571a165c079001a0a74159895929ba0a7416c908b0ad201e4342863f060508161028055053a0d7c16c908b049601e41a886e50dda096400682cb098a39bc3b544c588b2131408f42cb80f20a7400682b312b1081616c825904e20b2c2c38205214113b698b867c85970a7416c82cb200901a602a802700d2088a16cc29d06be015473d807904b2574c32286ef0a020b647378545045e09c4097c53f0a6e0abc2d7411f825e047a14ec0551ba60a742b4807920c6190c34286ed003245c428e971e83b3076467544e1808a15b40e2446593de11945db44c59a521314138436784020d9a26bc2fb13e112b617d879888cb005402a802706de12b453543598e52286a166c67d04461194b1489bc8487052407e90c8834b393c1ac8299048608d47e18f2b00aa06947fe84d70092399c16644d784863f0c03c8299034a3ff402a82351e56071429b96e31f0e0b1c7d043599c9e0a641ac8d5f00f201540d28d7109ae071429b96e31a9e0b1c6aa44d780aa012473385b8899b2e9400a8a08898b024481f405b8cee199c00c805a895b4e645de42d585aa3db47b7861f1ec1125e5678015136d11de25a874c88bb152c1bb84be84db09b426c82768847067c0d1826e882b10041c14413827e00542a943ab8f0a11041d54173869605ca1f9cdd10e050ebe334805e8147028c3864061875e01820f3c1e71bc90c661e4840e8447088c567412595a22b540928a30859b3e1c1668de084bb3b0479682391add05160f281fb1985023e013888a81131f34211404390ea0054488402daac2023a014c02d01ee00b412e804319520224014402d88b2416c021802d09aa131c209857d08b2416c0a240438086325a11ec20b0569010e02a8f090632321c62182d3195900b664b802d00860c6422c905b0e91010e0168f09192d00b622c845f008608f422c905b07e6131c01684d700861bd476543f3808601e422e433b8a56097211ec04905c204d2021cca900864c0c0fe841518d2325c02a825b095a1ea411e849680870cec0218c9686771334262408984ba01140cf841501121fc41f9853508ee0cea266c3012e75131622c905b005a53a4b9d449b802a282a24bcc2f18760b3461a41179452009460f4113822e044c17943a78c52188c7e0438d88be044c40a435d85c2574a19dc49508be0e9a174c38d1a050a6e14d8f06829b009c27e814c836f13f473a930082a302844e9414d88d21bd2062d203275d028600a80c5029a02844f0414d802a03144ee81b7132a126c00a86d7018a277423d80550962529c4eb92bb24c9031600a81b7132a03144ef84a7029a59444f0414d88f6005406284970bfe004c4ed8fff0fda203415285d8818b005426287f3234603144ed814d13ae06dc23d8015132a015419d96b304920ba44f0414d802a03144ed84e508f6125c0db84c50fce1f1c2ff8995001a112419d81532692522c4f0932b096a036c4ec40c5802a11ec24b84c50fda20342ff805502a227840628d4513ad031600a847b00aa05444f08513092e06dc26287eb24be1fa488d87e70f8e1a442ff8419132a275422580c5029a1294274833b222a522c1ae44c5965a275224dd1c713bd125e23d84192c21121603186e881b7482c908877d0c1a036a19ac6171fa906de00a81b7090a015419a448586a611ea241c4e72ecd11ee00a974f13c511e621f89c1294911be25291c4859701e41654463a7ee09ba215c5a916ed07b60f68184883b11043444321800a594a069c1a3064101be03780d282a314040a843d998da09c2112c00d04490f1eb18932f268609da1e2d02504d905ce065860b02e509de693827687632e4c00a89f6813f027c5cc43ab93fe00545cd43a780c2008a1c8c05713c90d861aa8f56866b0d047d4432fa4c25a52111c02513590696197822308f2002403c852b00aa0fc437583c52dc20692111c3610ba60cd403c852b00aa0fc42bb83c504450dbe4f7802517790d8623c80091d2e0cd403c852b07e201541b7824306c10dbe204805486c3353c1628d0a86b334fc11b8d6c86af347472c82431c410cd619a86eb065d0cd623c80091d5e01e42958d3886431604190432b8d2a12d45f54329878e104218ec483021107762b581dc86371b342a643118dde4644280854685f71b5c2e4424da0961f9c3ac87cd2b5611ec95b41a9819606a20e4c05504ca072400a912b1599026625a809900f201c4027832b0cc219b437686e5062248ec34a84b500f2093417d8148849b096403c807105ae01bc2e794dd060a3b441aa824d19f10c4691d869500f2432417dd5d312b25374181404f85da))) (q (ReplayFast.packedGroup 6 0x50ba048c001163502160008cbc810329a45cb81af175901e600092da80ef0004378407180023902034c00119ed01560008198809300047bb403580020d42015c3d10459009e0a28ccf004e335c663402783e62492000c099006a0a64000807903920964015800d00aa060c15981430092045415080010392009c03c800d0566060c12c8035053200ac0a180492e262d1c0384035800201e45a3803503920964015800d00aa009c0c182b300ee050c0348049022a5c4c1ad807181aa099c01c8455021d01a60008183039201c4015825b055e0a540344077839200ac03b8ced1e0e3d04130825b1aaa04bc7508081010a3e7a024c07700f250d40248134806b000403c802d968e19f2000c099000200d40e4835f005a01c40488055132e0c2c8c98013087100b603c8035039201c402a8001012207c42538389132e00b421c841906160d3c89a4035839201c400081f100aa027426b803513d63ffc3f387e9209640ac9be80cb13d2142c0af8204806b0724038809d0002024426b81f1002627cc40c952509ce1f9c4f396e70a160682000c1c900e2015403c8027002a00d4000805714d2053ca1d8bb500260d7a000c035000200540e4807100aa01e417d87fb0fd240ac8f5813b14ce1d8c28082630236049209dc03500aa1fec3f4902b23d600041e0835f094e290408d80790a02049628e876c806b072400a8071004e00d2000c015039201c40138001006b11945358bbd095a490c0098bc4800300040e4812e800300d400a81c904b201c4015807700aa009c7d08ced1e0e3a8413a80ad11c6125c3b287670ff640b417d873110061fac56682270002157425785010f7500d600a81c900e200ac02a8079004e04bc13a80ad006a2b4408d829c815b0abc10d4091934602744f7403f8206344a018d6e7013d00ae015803f02760724018803b00aa01e40588225022a0a8201fc03100560154078949a806300ac03b807904ce0c049dc82190056099c03c93b9060214ac018912900ee01541698091007e18ac11b8f26807f01e401593b90602099c295800500aa370401f840881230154015826700f24ee4180852b00620b4c16380051bc23e1c01fc3ef022a4054188402b805601dc03c8d3f015a0c0401f8d4b04f234cc0ff95a31ae2024409240ad8056355402a8d2f059e342c048c13b1a3900c603b8f2f1ffa08dc7b8402b8062024404b80770056063411c80fd1be500ae018802b0122025c03b825904e2039c6cd828f1ff653141448eea806300ac048809700ee3cac12c818d01fa09f2015c091012e01dc2e983d901ce04040158e791b023c84497861f1e5a531476481d71e0d00ae0488077012e174c1ec802b02020b5c01883e71c9900c6040809100ee025c2e983d901ce07b4018873d100602b40b2855c815b35e414782891d8253147354031812201dc04b85d300560b5c05480311be5024611a808100f207ec833803f2b46025c18080912252009c125813b043a06940a08251038611d431583e91ee202b46e0425180aa3fe41698dde843b025c180803f0122092c09d807903f6568c12c80551ffa08746f0424b860201e48948097007e024412c8e211cb218ac72a423580ee01e401f81fb2b463cbc180809700aa385c09d8db7043b0b4c0d241fb860201dc0ff81fb1dfa3b2413f8d8101ca385a0fdc30103fe07ec76982891b0a0394710409180f2113404841fb84f207fc13d8d7d01ca38020e1c0551fc60b4c6ed41a580ee01e47a08f07046a0964138803f034a070c299827929c23b720d2c1ff06e9049602a8d091a15024603b81a51eda1c3c6a54077824a01dc048809903920944125812f0b4e530c0fd412580ee02440e482510496339a03bc0990392094409780768123024404c81c900e208741348125002a0992134c1c900e2009c04c809100aa01e41664091855609a430c8011012201dca60409185a201e41af82690c32173c3668513012223841558b4700ee0b0a168c1c90556094412585a6858702640e4807100aa0ac4132809d029e2b44a1d8acc80ef0724128824b00ed0aae04c81c904a204ba134c35f0d9a58420fdc1c904b2092c027c04f1fee3fd43108f6683df00c413441c9800a0cb20afc9e713de0e2c4f5404fae123db430e862b1edd00d60f7809903de07ec0af84af009e1f8c01a84710dda0d7a01ac4af02924734006857508d6418c375805b05c203c407f859b05d60f4401a415f83de07ec25780550392057c6e941fb80aa005423281fb061a0b620e4c01503de0154013811b039239ec1a681fb08b20a7456882dd02760bf4155429d802a0c3417184a70446290451841fb80aa009c00a8465061a0b8c8f08acc839307bc02a801520ce1b541af8fed053a11942768f85061a0b1c0e441ef802a3e5c16182d103de0bb47e382d31bb21b547df85d715a207ec67b813b1c810bb602782ed095e411440f41ef802a0b0c7cb82d11d620b3c0f78dd885a32ae45ad85a107d50b0e00a82d10a2e0b0c0038e4101fe1b245a842c3896a3e5ca00804f1d620b0c1678f7f0dfa3762168cc971932015c0d58691092e500425a804f16425de20f7ceb1192e32647cb801503de015c34e853b1f8e0b4455c8b592ef212cc590453b9f2e325c64c869d211645d47bf84b305860b8c5c241ef802a0094720813b19ee07bc56893971461) (q (ReplayFast.packedGroup 6 0x28044ff80d702dd017e0d9846708560bc40c7805f04ed0286ba78059800a23b402c8517014206d410c8b9903d20e4210cc00504322e6c0508b9d036a0d1c02c8191096623b419782b31729086691a8058836b001402c872d036a2e6c8748321013d06d600280a1173a27943968059295222145c840a1800a01640d5809f01420c8439640ad836602b20c3c61703d9028686f8059800a0864396815f13ca016404f87fb0fce54945ce81870d3a1fa4866904b26fa032c0508013172a40b45a886690369076e29a867906fe06ec2a783e707320abc29141b5800a1b3447692970256360c33c8b9100ee43b41bf4187800a0864396815f13ca016404f81db173501660028059173a00140af82192d821cb202cc0050a26057c4f284eb04321cb425a8059172a1164a3d8b3308322e6c1a28791275e2b8c28f811b0286147498d824309fe06d405d95a304d9016600284eb0a0e3ffc3f387e9219a446c02c8b0316a10166002904b08ae053c47788eb1ef62e6c936955926fa0ab42dd811d024201620afc00502be2e5a018d19f002a27ec0d380050e0a00c20b7c00502de1cb400a89fb09d2061c96b8a00830f00540c389f9095e116428a869d1b3a300a0c3c651002a46144fd416f800a00540b7872d13f2437c0c384b3002a280419783370e1105be00284f911221cb2050c0050761024e00280a10562154c049801502de26f424b95250fce2cb44d740a181260054150870513720014049801502de26f42a984971b9258a427280a085430014049801502de26f41a08553092e26ec5548705137102864da922d01410926348860d0c1e037c8b0416f85be024c289816f06a60ce4150832a82df0014158855305be024c1528015092e05bc51689bb166609244da9707093e0bd216fc093002a26e400280930672154c24b84a7054a005489889bb002626d4111c4e5115d024e00285690aa6125c4d684eb044628c404982df15a21fec3f387e90fd6412c815925f068a4df458880c11596122424580c515a61b340098acd23d62ae43348ac72c6e431c237864915920be42278204818b03143fd42df800a154c1118a31068a00142a98223092e0b7c5668fff0fd2446c86687e70f12412c24f84b50ad226b4518814f0126193456580db15a6494c19e8ab885bf001425a85690d3a144c4d68553044628c40a7849709d61164a3d801305be45d455c8ad3066e0adc6c392f90507046c3248283029115a60028553044628c424b94cf15a9154e2b48005002a06ac56896370aa515a60d589b90b6a33542b2455d84fa099c1da830c8aab00142e589f08433001410c432d865a01a41da809c8a9b53ec08442b5800a0ad223dc00513ce0094191436381ee01c21b0c20520ca3e0a17fc00506720bfa093c1270291050e00291470892112c0a141a7800a069a1aac00506a90d0e2a8836120760d0c55494cd002a26ec2a68363061611ec91691e7136915361a1854d0aa716d411a455180f6001a2a6c62f0c4a5484b73406b800a01aa1b0c4a7002a0cfc1b082af0a990d86002816b054a0d822a6c9bd2d062d8404141a3833e068c0e141a5834a08922a5c5351d1901861c98061023d08960cc822502c9075621d84ee800300040ea454980021552165c00105950ba600082e888470004211426d800209b214dc0010535151e000946288bb000422e4155800205521d3c001074d0f1e00083c683eb00040fa40af800202ba053c001014d007e000801e8a8b00048624541800222321b5c00106d506b600081ac802f000400b431780020c5a29dc0010b650e3e000838e860f0004183452b8002164a17cc00105f105a60008168849300041244429800210a2277c00120490a4e000829289db00046ad44d780023752256c00109dd09ce000827285070004141447580023a3a235c00119b111960008ee888c700049dd444d8002400213bc00104ed1026000946687df0004a3443eb800251921f3c00108c50f1600083c487cb000469843d98002398a1e8c00118a90f060008c388717000461b43758002323a1afc0011dc10d6e00086f286a300046ab434f800236321a6c0011f190cb60008fb086230004785430d80023d12180c0011f550bf60008c8c85f7000437b42ed80021bd2175c0011f5d0b8e0008fb685c300047a642dd800233d216cc0011f790b5e0008c5285a3000473942cf80023a920c2c00103090b360008cc884df000413742c7800236ca161c00118cd0aae0008c2a85430004645429d80023eca14ac0011e910a3e0008f9085130004766427d80023d1a13cc0011ab109d60008d1484e3000476a426980023e3a133c00119c509960008d8e84c700046bb426180023c3212dc0011d8909660008f0e84a3000478a424b80023382120c0011e7108de0008d5e846b00047df422d80023f1a113c0011b2d08961208140843b00047cb421b8876070a03ac00101c601d48624219972e00944f24205879e4ce20fdc001078a100413741c38132070a0f8c00128a907b60008fc483930544050802516b1070e000837701760612003c001000d06960008bf0834300047b9419980023d420c6c0011dc905960008eb082bf00544fd4145876a0f94a5696ea828700544fa414180023f0a09dc001289d04be000850111c239d416d859118e104960008c96813b00047dc40998002) (ReplayFast.packedGroup 6 0x167c16c835f0522099205fc0310792152c05cc3eb07720afa04dc3270ae2416c1ce83970012012c1fd840307ea12ec045c03100360fac0e181f50772134c2db82bf0aae09745b6829b0116026c12d823907c9026e14582c70136158412886b1294e001a045c23b05a1021e1e082c304720f42022c29106bd006e18e80b9008a011c2038571073e006c05f8189010e022c1c1853901c604ba022c045000d067e5e48323087a05b617a80151421011605c8045033e02042b381af0a6e05b401841af808a02e418e81af0a7242740e141af833e4b8405c960b0101067e02280b9063a03e42008415223e14e401880652c16167c84e83ee808b143c05c831d033e01142b981af01f2100420a911f0a723df405f803106ea038c2ab82ab1a5106be04081af0b0200c427c855c835f020405c81af0962582a0d7c0b9294e4c041c1416d8aba06bc23a8261076a08cc16740b982820c7420982710596160424d80b901660cb42b5972f080a412413e84e102d909f60a082cb04e216042ee8423050e19d42a1850907560a7c13e432d88260cb4018450981c6464224dc31d034b0694a39807888270c7407c8141000e4fbcb8e84fd0825098618883b504c10c7618e8034827f126c09f437589fa001a18ec4ef0a120c72155c2ab05fa0edc1ba4509800e114ca3b83248a0f114c00344f9813a189c0f644f18a060ef417d44cd923a0212133c267099a0a52154c265076e0d3a147c0eb00e10a26095843484e309c4316861f05c109c6154827c848301ac1b4416982d20d7a0fbc1f703ca0a220f0c28f0482078413844cd876e0c32260c27d052a0ecc1864371ae260dc225ec5fd20b5125e2cf803085f30be400a899c8627285c00a8312811302242364081800200c2002c0050101123e00294c6839300140e44207800a081a11ec0050479104e0028412875700141d54043800a010a0a8c00502a10f3600283cc86d300141b4419b800a066a0abc00502ad0c8e002832286f700141bd4439800a10e2243c0050a1111e6002878488db00143b14467800a4912212c005084910fe0028736885700143a943cb800a22aa1d8c005114504fe002813e8733001447d4391800a23da1bfc00511f10dbe002887c86cb00144814359800a2ea21a3c005173d0d060028ba2867b00144f4432f800a2eaa18ac00516a90c4e0028bb285f3001453242f5800a2eb2178c00517690b7e0028bbe859b00145dc42b3800a2e9a158c00513d90ab600289e6854f00144f84269800a27ca126c00516b9092e0028b58842b00144cb41f3800a29a20f3c00514a1077e0028bc083634b7c21741af84ce0b34119824a82eb3f341da8fd082e7077c10a8092825332fc0f981e6817b04a427f811f017a41620b6c3cb04dd049602a81251029056e23686868243116482d4117800a0a9a088c00513e600945e040df81be4822065c4ef006a3adc192408d8992136c176406580ca02346fe82b280cb01941528007033203f4038408d835e0232044c17309820222046c60900ca00544d1808d05620194018817d087e129408b834108f2521c290408d80ca00544d1976f00ca00544d18453006205f4156808d1451019600289ef00ca0acc08880cb14d60dbc229817d055a28d45e240cb80ca0acc304800500ca0acc06589ef022210dc09082b1006234943e388072f0e1e540494121829e13ac0ba816d08fe12249cf851a8223001403282b313de04445e294f92f720dbc535814f0113032c0b9848f0b3212f43ac848701110446002811100ca0acc4f786cd024213f498085290926062c0188a6b0746053c220962a8243001403282b306de29ac06582b1022227bc22186090242004c1ac4121893e3ffc96c87e709124bba088c0050f32019415989ef02222f14a7c86c1024252a40c882ad0bfa0d640ad8030824300144f782b106de06c2088c0050f32019415989ef02420ac41b78a6b01960d149be8755209643343c5911b0fce3ffc0884211819609349be4121800a019415994a92f0e437c1568315012629ac15180cb1a190196032845105e20272032c00505620bc416f8a6b13de0bd424f803127121fa48668211068a252c09b87e720964df406380c3029e13c4a4587eb24be241c48582f902421f843958781062609a4156838700ca15ba134c44f04d10be600289ef05620b7c38b8a6a842313c4230821122890bd6018800506b20bc416f8a6b13de1b8415884eb094a146c17a8013279e1e6217ac0050dc20ac425282f113de13ac28d87e705be29aca928bc485e30bc421b97b885e300c422582b085bf00148d0836e835f06bc01842b3800a284c00a8bae856300141b242ad800a1332150c5a7012509b690f80928447001c03880ff013908662a88093054606620f4c5d30bb6163405d847a836b47c403b418f837209da0afc101000d028607f8006813f1d2c59640598546024a018c0050062027c0c78059002a27fc0508a010356057c1528a2d02fa1cb20c7c0050062027c02c80150142280415281ab02be2ccc4fc849f09ca42f419b88ae82df12d406d4031800a016400a816f13fe00c4396833f054a0284500832102be129c009822313f105be00280310e5a01641528321145a057a018c16f23ee01640c780d50061063e02c816f23ee005442c81832e26443c06e800682df05ac0508059002a)))) (q (q (ReplayFast.packedGroup 6 0x2e6bc38093035601940538417025e10f415185a10c7202ce40387c7267e00c2057c167015e33440f18e9c815f075c0ec40a7a95206bc05390df06420da2053c609082e061a04fc01502fa044204dd68f2532010c32482ee812b12cc04a408d811a10d204cc18302f5022e324865100860226000831a810f0004285403b85960502000c03b000201e60788016807f0d44167823f061900060448001006a00fc0008078807f022c01f80b3010d00fe00081a4807700fc000803b013e089201fcd130077026c01d80b3097600ec2f58017007e070a01dc09b002e00ec0c480988137000404d8356813f022c23482fb07e249a4118409b800210ecbef40898002075201fc07b0ab100e67fa8cff076e3f7a000c0890072000401f809b0a8d00fe0448039007d02260448a81002d022601c800103e203ec04e403988d2022c21d82ec800300040188437088e110404b802b25c2005c8d0806501fa0902015c309068d000621b803905ca029c000840b005602241d384ec805710dc01c82e5000213c4045809f081e00ac3f84001814e10dc01c8031038602bc104800101ee149c04f80768003070c018808b000214b404f82fa815f070c1e481bf0101029e21b803905ca029c0e1820b1c6a0c62053c08b010f0ef417640398bd6068c21b808b0072038c04380f701c214a410281a6810f00e421b91b704362a040434039817200e426e8089086e3c4c10d809fa0b619ec23940398172068c21b80390a2238549da83cf08be00a412b809f1e2500e605c8437034e143c9709283036e02bc950849307a600e40539297208a0ae41814039834e10dc97080388173022c1ad40afa5a20fe201cc03108820c4c032859f0ba610dc14c808b1822029c01c82f90c0e549430d40a78976070a04fc6e30249022e04584fd0a06025e0188143088e0c8a045c09d0116040400b408b8116027c04b8034813f027404580970a06005c04f8a8128ee13ba04fc1010649026e07b8192811708dc00b80f50139022607980168107145c2258083000e040404e40838a2e0862034c49509321244086835517d5014e19b80c48087014c00a8043079a01a416f855508da1e3c018406980d211e48d0846d08a200c402183cd00a600541a494a90566111c370846706aa181c7e48fcf250a0e5a034c043079a014c00a8069146a0aca034c043079a18140348611011101a60218053002a01a416f8065079a181c190846d0316468458a406980860f340328053004a13ac40c846c8087014c00a806905be13ac021824d0062129492887eb24be020c032902d059a1164257951307420dec22584848107014c00a80690aaa11b41a28053002a01a42aa846d05be13ac01884a524a21f9c825814f02e2010c22584b50d3a1fb440687e9219a093428991452732046c16690c90a3a090c0a48093099603fca4787948087014c00a806905be13ac01884a524a21f9c825855508da112c021927b08f2113c04e404380a60054159806900860434029801505be00c422580930b4651ec3f784af026216d40a480ff1fd1010e34e8053002a01a416f8031089613ac25292510fd6497c3f4902b0aaa11b40a78043059a119c1bc8da9267a11e4324811b0b3a0bcc15e8163036606ec049812b0b460eeca4583370e2501a60be81ab00ca0c84236405380e2014c0c1846c80a70a9c19f805300ca054c0c88a23094e020c033c5510125014e15381ab14460a9419f809f006101460f081f702d20a52024c17519f5011e25a812d0291011610982a08043139496a401b855232e200bc01706c6006a00bc02100a20124131806705a2400c00b8047008a02042b38cc10035011e0108067008e014c00d40498092019e21d80448093006c024804700d2014401082e90472005c1888563196a006c0a283eb00a7040c3ff4051808a006ca588047004203ac3ff40478036022c034801706a209e41da8030808b01a400b8021196a006c0a08047008a020446b8a97076a1eac399809b00a60554028804900cd014e84782b507ca074c02980668137050454b87ab0e660ed4122809b02aa423c15a83d903a61cea04dc55b00920512022c021008a006a045c10304e9011e1a88245059d0086010804700610086010823d003501260e982b4804300c40108047802e020400d8103099900860248021003615b41058769031a07b4148828f044d008600d81fd0569005e00b801b0042011c07d80f7000e17f425e808b0ad641c41fb88b4811705042268197014e18a40574021802e015400b81410bba177c010813f010f001c332905a808b040c2c14021829a001a00bc0450ae200847be80170876026c193808700964864018855700ca167c15f40878042459a022c0170ae20084210853901c610a2010c0170876026c19981c2802f10ec04d83270ae2006c1c1857f0b8600842db837d07f60e542e0803101165ad400b80bf008a3ccc04383eb071a02e426281a6817307ac21840458036005c05c81fd000e011417183b905b10116af880eb008a06be0d58064825f1e1c00a8424808b167c022838e802f005c00d408b81360e0c1ca83fb0ae216dc21d83270036022c00bc1f505ba070410580168117026c1c18031072a100c1fd857106fa16dc2e1857f08760c9c00d80bf025e3ccc045412f803602e40e281fd2f9a001caf8806501d6) (q (ReplayFast.packedGroup 6 0x29e00281508143009403b409f85a60d3204cc0f9202616b2029c0010176014a04bc0cd06e102562ba839c8117018c09440898002032a03ac1a300e9021e281854881070004282406f800214da035c00108b901a600080c880af00042db4053804a407a028c00109e9011e000837c803f000400f403d804a1512019c001070500a6000857e804b00041bb401586b20054506402388820fb2010c53b0a5500160148021004a005401681f3095e00140218031094a1b4c17380a6800b00a422c80150042009401181e7000a0be42888013091e0d5401986950cda0cac35a84d704020c12019c01500420094016802903e6004c21c84eb1b920192014c021004a0e2400a8021004a008c0f38123005a4e840f94023804a0054010802d03e600cc1c48fff0fd2446c0118043240649bc6dc8064804700b4010802500660e2400a81f31ffe1fa4815803d0d3a127c275800505f214440008f7b004600a40238087014e1674018404780420054012803d000a0be47bd80650cd20004019838906de00b41ae9045028e052404480e501fe020c053402980ca091c18181b306ce024c8ba82a30b4200a463b4023804200940198389002a00b40f9800505f200c40118c2d022619246d48050804700c4246803d0d9a00040168021004a00cc1c4801503e63ffc3f4902b000a0be40118009037205642ce8e15014d008e018848d00420054012803d000a0be43668669000200b4019838903e60dbc01183af00a6056470a80a71b52011c32484c905f5014e0108015004a00f400282f90cd20004019838906de00b40f983d7008e014604380a6808f00c42488fff0fd240ac2ce81bb03d60a22011c4910042009400282f90c1e008c06787ce8047009400a802106de001417c8023039e01ba01ec02d004200940198389002a07cc7ff87e7225a48f421c4033804a001401082f90a22005401681f3095e51ec91687ef02620194021814901ca03fc019843900d242d42404033a45a010ca3d8065005a009408684af08b2001401082f90a2200540f9869d00a62faa010c02d002a0084288803306ca015c0ef869d007a116425780470fde04c408682bb0292024c590917501ba03f407280ff032a0f5c0d080510862052c17b4047805a0054019824b005a0054019805703be00f401880130086009402380650ca60bfc22d86bb02360b1428e81330b4a024a023c02d002a00cc02b81df007a004c02184af08b21a740108511008e0adc3cd9175163e046c22d864908c6080435a4047805a00cc012801500ae077c01e82ff0026010c257869d0d760a0c704403d802a00b401982f100ae077c34e83650042011c0358065096a036c8649013128a454408d8063007a024c01885a327820d04227808b2f2a07ac12484328117432425a81c72ec9011e00a802d00660bc40a7804700ca022ca1d824a8107142c334803103b64a6409586490752020a045c02d0142011c032802d0066125c00a82f10116010c328823525e608b2045c033005a005401080010a16076c04b83b1072e0c02023c015005a00cc178808b00ae077c34e8365004212d406d80432a8e092c04a951302ba0eb404c8249013e03940678047024e008a04fc36508623e0c1ea842b01be5e7c0a04099889e03b41158103078e0ec41a782eb050a0c3204ac49509aa092421680ed0131022e01680150066022c0168033004a0bfc0168033002a015c0ef8021012a0194230849d06ca036c021847f02f22c4204ac4a90061022e17884a10061015e1a5805708fe11f450240578df600cc02b808b012a1bfc0214095811619bc35a859500020054016803328f60bc4010850b068200c404b83b12a4a1eb43e983c30442538a045c34b0df600cc010802d002a019434686072a4a4aac40d880710861d6c24b8b1108fe1a9c32480570116010c000850b00ee0d042e9820707e5022e24b80150e16036417884ff068210ac05c40838002153c61683728067020c0184019895e00648238306805f225c0b74021805e1f9c8258020805f0014016816d09d6069c28f4021800a0054010804307220e643f490cd22364df406380c3068a4ea49368e47275e556401780a9023a48ca010c005005a05b4010924306250086016800502da0054009832f1ffe1f9c82587e9068a2c4409c814f219a02547bd8065026e122c24487ed101a1fac92f849f08ae13ac1c883990a1a027c0b08021101e00cc2af808b0c96067c1a383df07d21e4c36592af0b2e180c318409f893e00c40d38530812b0054906831480bf04bc19a402d835600b4bc385b4805b06ac0328497046900960168005002a017c1bf80950049026624a95e880bf4684012c17d002a044404f8001022e0014012816d0a160d0433e86690062181c91e82071082203404c879500ca024c33780bf00bd026606a8015004a000428583410132174c05cc031040e47a204cc46b0131027e002802502da027c0e480d706d9027e01280b9013e0f2c0cc409f802a010c27b809f1b4248f40f49380817302e405fc2af1b42027a05cc093006205f404f85a30c0e08d40fc81ec811f04bc58a4005800a110c0478222800b182420b818702fa023c00a84170009029e00a847b06d1023e04780430356019405380b3a3be00c2047c1ab00ca029cbc380930172023c2e98609087a0a8c2d080b30c69) (ReplayFast.packedGroup 6 0x112c22094a902d90036157800100b9001e0078007055e083c00b400780f2103c2b585b50b62003416d81dd0356001a00fc00f00f2007c010820f017e159c2b5840e8043007c00780790042103c7a7856b073a02fc0268055055d008600f800f0ace00fc05f401f803e020403c801f001e039c7c194c5081e00c403d82b50126093c2d18464803f007c1e780530086003c14c803100f2008407e80e700823e0c21785ff0922126401382af012600d413592771e9e05ec27180950dbe021c35c8064806b00c40078021004e0abc04985a301ce3e0ca62824f08c9009e007807b0569008601080270ae200d400783cf281a00dc02b82af01265304042403780f2041c288800f257a124424a8037007f005c157403781260604042402780f2008408380cf1e9e00dc1ce804b009a009cab192bc804f01e41e7940d001e0dac013403780f2041c00785330a6a15e40c283e1055e024c834808480431444007807901d600dc296826b004215e40928f83079e50340078027855e024ca608026804301e401b8f4f001e03ac1028f83079e50341ce8009009a0dac0104037801e03ac1028f83079e50342b8805700fe008615780d6803f0f3c00784fb275603ac0d8400f80f201a4007802109f614a407d8571003e185c02b83e3190a0d8403f80e502e500d600b807e803f003c03c802109f603ec2b8803f25064a8401b8229003e52542a64021801e01a403c8031006a0b5406c80a301be3e0c067807f004100d6034800f00f200d406e807f07c63214022400f80d201e4018840f001e0e94028805f0c2e321430982050982035402c848f00f6012202fc06900be0144070848f01b5017e028806900f213ec01f840d091e0f3c02f405180f203c48db840f00a20f14079850f09f61362079c051001e01a41aa806900f2038430b84ad01aa0812070c0690062028c06a8f82814704bc7b780e11fe1014603c840f001e0e0403480f3190a0d5407b820d00b216c47b78585257a04ba007c079081e003c018403f83164eaa007c4ef0b8a0324028800f007d01a60188079011252a403480a30452408403d805904d9028e03c80dd00d20e04051807b207a0422051c5b520da19ca034c07901ba0e041d28317078a01fc8db80a301e601a400340fb84e60ca406e40f7821205dc08740f5825e3dba057d18b015d038e2c0929e81a7087c4ba858101a64a7c071840e80f302ec03c807081e7066411a862f013903c626384d50819037606e840e81c701fc0c240e18882112c15282f480d3160410685b0806b00d40348324807f04ec01f83b30811037e03784ee81bb01fc13b40038006536439c40db9faa3d5c3138fd081b315c42b5810a818f1824039408b80fe01c407c810304ee031c00495bb07890216045808481af024c0e88026818f15c406340cd84ee09bc02780f5237a05ca05ec2350c56066204bd129000d01fe04b807f000d025ea54905c80ff01fc03d906680ff01fc82e40118022025a03fc031017a15e4026839d155e19240d981311c0e48b406b80cd00c60b6c09083850126010c03285a501b201fc04980650b4a47e203fc5a50952018c03f83a1077e497c3d987eb104659f4354830f01890366254868b2ad21a9c0c1881b1046209482587b322920efcb3e8489018a44640cd40d78af201340d9809300620e742d18e070b6a1592066d4a9000d030e0f2821c817b15e402684ff0739001600281ee816b001477940a1800a055a043c005090d01de00291d880eb00143d04003800a000a039c005067901ae0028a0e80c3001450c405b800a27aa023c00504d100f60028a248077001410a400f8ae2011a006c00b001e0174157800b001a4d6c00785a9007500360068061081d0036007800b001a160402e82af05a90036007800d08e600f4157810a807b00140a8800b0086003402d85890d6600f202dc0430a5e00f60328653013a3fe43148ffc803f12ac1ce400d800a002c007805d02a207346e9801f0096003408a8135017a01cc10b400f800a0184207906702a2024c01e805b001e0a342d18030801f002c030840f20ce061429f853d0a661a1c27f800f0821016e030840f0a7e14cc005815b00c2103c025805b0a663e9401e86930d6500f602d8061081e14cc01e804b1f4a0e74b7884ff0822133c9e2403d800a161402d869302a2018420790670a7e14cc005803d0822133c6e980ab0d0d00f629f8533001613fc01e405b8016016a030c00b01760176048804280b70014021815126b60194329822c807b1a1c6e9401f8a7e14cc3f1815b1cf5003e1e9822e8017030c000800f007a002c129801e8017002c050800101765ad4035400b801600143f18150807b01ec283400f804a01dc0e1800f2bd6007e833806a801f070c2bb800f001a016c0e1800b063e15dc23b8074801f12bc0128077000a009428180cd08b2070c0058001001a15dc33395a30cda054400f80b507fa0cec238811f00e60094006803d00ea1344007858f00c2013c2c4805c803f009400f808702325ad4149405b8726038c01e400b804a000400580bb010d002e01e80a120a2002c368800d0aea016c1ce40cda846504c0c240b7816e063a065c4c909b60bea064c57300de0952063c3fb0735031600282b08187014c26d803c817f16c42c28581257902e62da85ad00520aba054c0050559))) (q (ReplayFast.packedGroup 6 0xc40078005102245243da948d0011001600a801b001e167c006863b0f5e1edc2e9902b2346001401f8093002601ec0a48061023600d2006c59f001e006c31d85d3000a002600a80010b3e004c34e806100720094026809307420abc6394005802a00040118519000a01043f48021003a40ac04980a7055e48b409381b3016e12e40278277039602c403b40058012003400240438686001200ac01500850156108800880a711bc00440518e420022027c59d001101362b78008809722bc00240499d360022023c37900110116463800480835abc002403f956a001201dc19d001100e69108004806f4a640044035a9c60022019cda9001100ae0368008805355ec0044027a67a0022012c3870011008e273800880430c3c002401f888e002200ec30b0009006e19f8004800f005402180010a0212bc91680a700320194a4c866d243201fc73d804b000e06b200cc009000a111c18586ae802f00c400484470139005600288650011003e15280048017120c00440058012005c06280150076001403980c7035100160048017018a112427380050016011c00c800f0012139c90580430bb62514018809300b2566a00cc5ff003600640048017018a112400284271c99006e004800b008e005c062844909ce0014007c065001e373c02187e90fd640ac92f801300b60f740184019800a002c023869d0a2602ac02d8019037a010a00cc009002e031424f8005003a251402c40158012005c06280050016011c1a997d902fe00542ff80c127fa03540394017800a002c023801729fa010a00bc0090356019400b80b300e5005e002960d0012002c02381ab00ca016c04d8030800b00c40c880c50032019425a80050086005c2528efa800b002c02380052421006600480170322031424187ed101a1f9c82584e7030600ec0188d750efe0a149be40178012064406280310016011c2e985db0086004c0da805a802b0024062844909ce002c02387c90f8e446c3f393891b9e016c0328b332ab2010a005c0310012002c06284e70661002e00a86d709fa002a00ac0090086005c00781910029005e004804309e6176c3638017003201d4a92882b21f2500200cc009002e4c9c02d8019106a1f6c01892572191006600482810085005e06280090c7a010a00ac00900ca4c9c02d968f0061002e2598191006a00c4292802308a201ca002c0090c9219b4002400380063932004c017004e060c019802b004a00040108043067248c400a923d10864524004817b09be006401580290a3200c2004c183004a002406080d101aa006c005841f023e007a01ac043223e0192013c027005600ce010804309fa064429484b30062447ca7e845100ca0054011801a804f00cc013936f003d009e01080430a2e004c00a87df006a00c2010c017002200cc0388191005613a4261803f226d00460c1807080130024008400f80ca1b5c01c85db1f42003c01080930b423e7a007c039001e00dc15780271e8100e60328039007f0c3c0334039818a00de5c18064806b111c225802a8003000400780428007000c22a401580060052019c00306d100ae00183228053000cb834025800610fa010c0032145007e001857c8037000c0154017800602a2007c00300660242006c4a700c600c403d8f6b088a024c3f5830f0b4a497c8c393b08017432401893a500c9001e0019166800b36a402d40038016001c227808f001e001c227800d002e006c0fd80cd0876005c003800f00160034227801b03f603341fd840107fe074c28983db2b7601f400284d908320b040b2800304e9001616b82fd000a0e2a00bc00f0062024c2d18234801b003c0038453089e00c421b801700b2024c2d1800d01160a540808540802f001c00b801b820200fa00bc017001e02f40a040178016001c20080c9002e04140ff81a0802f001c07483fb0016003c26680308017003c0038453006210dc07f8103003e022c00b801b0b46024c0d9800b008600842e98025004e12944314025800e00c400780ff0206007c04582668043099c31580388037005c00f80070116040c07680ff001e113c018826704ca006c13d82588037095402791bd04fe0d7a00bc00708a600c400780ff01da040c00f808b03f6113c0b991bd01f209dc01280170ba610dc010801b050a340200fc00701f2040c044401784ce189468040058ac60012007c007089e005c2e9859508a610dc01880250086038c007801f0042009ca0e87ed101a18c430480a0804f0a940624021808618ec4089149283a05b430482e0803f038c2b385d30b2a10dc14c8101055e097c31d809310224524a0e816d0c1202ba00bc00708a6057c003800f011602ec25f844f04ee09cc05280170366016400f85b4802f001c00780bb08a6005a00fd1cb01e9005e04b8276801f1654003844f0062114c21b800d8002010c14f85dd0c76201c40887c7229250740b683a30c12106c25b9038800f00c400f80070896110400b816c800f003c0038025008600342b3823d0b2a174c00f8299006201e431d880710221f1c8a4941d00420abc069824f0b62161c00b816d0c123b9c20e4017801a001c00781ab002d008603783ea802f159c05c400d803e00c40108007003e003c018800d055e00a400b929f01ce080c6cc400d8126168c14e40078062003c00f8007001a024c2d1829d0043) (q (ReplayFast.packedGroup 4 0x44018801f000e000c0008015000e00c40cd8b2d0fd6005c04580090712140491684af2932029c00c80648013000400a801701162cb43f5925f0046009401986490012024c15185a30dbe566c02985ff0ba60e84065843501de0c32004c95f004d001e000803103362cb43f58007071200940138033008e046c32482f9002e022c07680090126128c04f80a68013005459687eb24be008c15185a30dbe566c02985ff0ba60e840464005800a00b400d816b001a002c004809300f6003a005c01500aa002c3f3952500260c4a007c001055e006c007816b00410036000801b001e05ac00e809300f60abc0068021816a05b4014860900561f442ca8773271a0a5a006c01b001e003200ec01b001e05ac004800d80460154035849f0095002600780b502da014430480c300550016000802d002e00c421b808b000a006c0078009004612940254009802a00240329499001e00f403095250c0e1f4c40380490c721a5432485950591002600086a10086011401e4005802e00c400284b500ca00e40498001055e01ec25a8065095e022c21b800f003600240308023008235d400e85d3014e06cc05684b904ee0f9c0e68535013100260008015055e12d40328025006e00ec70d8649014e04f40414005802a00140178064800b000400b808b086e) (ReplayFast.packedGroup 0 0x5005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38621 : (runProg 6 (evenMask 217) (s38621,get4 s38621 0) p38621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h56 h64 h72 h76 h78 h87 h91 h92 h93 h100 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s38621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R Z5164 u78 78) u100 100),Z1019,Z1019⟩,⟨Z1985,Z5840,Z1985,Z1985⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4220 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1155 23),Z5287,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2216 43),(R Z6540 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2994,Z7428,Z2994,Z2994⟩⟩,⟨⟨(R u72 Z398 72),Z4568,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z5417,(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u109 Z2361 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3235 u64 64),Z7584,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4708,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5641,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3581,(R (R Z7711 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z5184 u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨(R u56 Z2844 56),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z266,Z4294,Z266,Z266⟩,⟨(R u23 Z1206 23),Z5311,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2244 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z477,(R Z4601 u100 100),Z477,Z477⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5473 u100 100),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6934,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7622 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z5762,Z1784,Z1784⟩,⟨(R u56 Z2646 56),(R (R Z7179 u16 16) u30 30),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3620,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨(R u56 Z2055 56),(R Z6198 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2924 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z300,Z4361,Z300,Z300⟩,⟨Z1307,Z5349,Z1307,Z1307⟩,⟨(R u45 Z2311 45),(R Z6775 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3108 45),(R (R Z7487 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z609 76),Z4644,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u23 Z1581 23),Z5497,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2513 113),Z6971,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z932,(R Z5092 u78 78),Z932,Z932⟩,⟨Z1862,Z5782,Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3674,(R Z7791 u30 30),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4164 u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1135,(R Z5268 u100 100),Z1135,Z1135⟩,⟨Z2155,Z6356,Z2155,Z2155⟩,⟨Z2973,(R Z7401 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z382 72),Z4458,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1341,(R Z5389 u100 100),Z1341,Z1341⟩,⟨(R u109 Z2328 109),(R Z6809 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7534 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4676,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5619 u100 100),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),Z7017,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R (R Z7677 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z996,(R Z5125 u78 78),Z996,Z996⟩,⟨Z1953,(R Z5810 u100 100),Z1953,Z1953⟩,⟨Z2754,(R (R Z7289 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3735,(R (R Z7831 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R Z5169 u78 78),Z1027,Z1027⟩,⟨Z1989,Z5845,Z1989,Z1989⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7323 u16 16) u30 30),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z5292,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2223 43),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2998,(R (R Z7433 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z402 72),Z4578,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1424,Z5438,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6913,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3250,(R Z7597 u30 30),Z3250,Z3250⟩⟩,⟨⟨(R u72 Z811 72),Z4727,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1745,Z5646,Z1745,Z1745⟩,⟨(R u113 Z2612 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R (R Z7732 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5191 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2032,(R Z5992 u92 92),Z2032,Z2032⟩,⟨(R u56 Z2852 56),(R (R Z7354 u16 16) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4306,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 Z1216 56),(R Z5318 u100 100),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2250 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),(R Z7456 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4612 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1560,(R Z5478 u100 100),Z1560,Z1560⟩,⟨(R Z2485 u128 128),Z6939,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3337,Z7628,Z3337,Z3337⟩⟩,⟨⟨Z902,(R Z5073 u78 78),Z902,Z902⟩,⟨(R u43 Z1801 43),Z5767,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2663,(R Z7192 u92 92),Z2663,Z2663⟩,⟨Z3639,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,Z5217,Z1122,Z1122⟩,⟨(R u56 Z2063 56),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,(R Z7383 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z318,Z4366,Z318,Z318⟩,⟨Z1315,Z5374,Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R Z6784 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4648,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R u29 Z1588 29),Z5502,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2517 113),Z6978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,(R Z7655 u30 30),Z3452,Z3452⟩⟩,⟨⟨(R Z960 u27 27),(R Z5096 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u45 Z1899 45),(R Z5789 u100 100),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),Z7246,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,Z7797,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4169 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1139,Z5272,Z1139,Z1139⟩,⟨Z2178,(R (R Z6446 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2979,Z7408,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z386 72),Z4468,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1351,Z5395,Z1351,Z1351⟩,⟨(R u45 Z2332 45),(R Z6843 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,(R (R Z7556 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4692,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1654,Z5626,Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z7027,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,Z7682,Z3498,Z3498⟩⟩,⟨⟨Z1000,(R Z5150 u78 78),Z1000,Z1000⟩,⟨Z1962,Z5817,Z1962,Z1962⟩,⟨Z2770,(R Z7295 u16 16),Z2770,Z2770⟩,⟨Z3759,(R (R Z7836 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u92 92),(R Z5173 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1993,Z5854,Z1993,Z1993⟩,⟨(R Z2834 u120 120),(R Z7327 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4253,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),Z5298,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2228 107),(R Z6592 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3031 107),Z7442,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4582,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z5464 u100 100),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u128 128),(R Z7601 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R Z5057 u78 78),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1756,(R Z5753 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7141 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,(R (R Z7736 u30 30) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨Z2046,Z6042,Z2046,Z2046⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7360 u16 16) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4331,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1241 72),Z5322,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2274 107),(R Z6715 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3092,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z501 76),Z4624,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5485,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R Z6950 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z7633 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z907,(R Z5080 u78 78),Z907,Z907⟩,⟨(R Z1833 u100 100),Z5772,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7215,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3654,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4149 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1126,Z5237,Z1126,Z1126⟩,⟨(R u72 Z2084 72),(R Z6312 u92 92),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2958,(R Z7389 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z331 72),Z4431,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨(R u109 Z2320 109),Z6790,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),Z7507,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4656,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1608,(R Z5608 u100 100),Z1608,Z1608⟩,⟨Z2522,(R Z6996 u92 92),Z2522,Z2522⟩,⟨Z3458,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z985 u87 87),(R Z5101 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5796 u100 100),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R Z7255 u92 92),Z2731,Z2731⟩,⟨Z3688,(R (R Z7807 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4178 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1144,(R Z5277 u100 100),Z1144,Z1144⟩,⟨Z2203,(R Z6460 u30 30),Z2203,Z2203⟩,⟨Z2986,(R Z7413 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z390 72),(R Z4556 u100 100),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1355 u92 92),Z5402,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6850 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),(R Z7569 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4700,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5631,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,(R (R Z7687 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z1004,(R Z5155 u78 78),Z1004,Z1004⟩,⟨Z1967,Z5827,Z1967,Z1967⟩,⟨Z2780,(R Z7303 u16 16),Z2780,Z2780⟩,⟨Z3763,(R (R Z7841 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),(R Z5178 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2000,Z5861,Z2000,Z2000⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7334 u16 16) u30 30),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z255,Z4274,Z255,Z255⟩,⟨Z1201,Z5304,Z1201,Z1201⟩,⟨(R u107 Z2238 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7448 u92 92),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z455 u75 75),Z4588,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5468,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R Z2456 u64 64),(R Z6927 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3319,Z7607,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5064 u78 78) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1779 u100 100),(R Z5758 u100 100),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u56 Z2634 56),(R (R Z7162 u64 64) u128 128),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3616,(R Z7743 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5205,Z1101,Z1101⟩,⟨Z2050,(R Z6068 u30 30),Z2050,Z2050⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7365 u16 16) u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4348,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1278 u27 27),Z5342,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2300 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3102 u92 92),Z7481,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u43 Z530 43),Z4631,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5491,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u113 Z2509 113),(R Z6961 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R (R Z7643 u30 30) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z926,(R Z5085 u78 78),Z926,Z926⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7227,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3668,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4154 u78 78) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z5242,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6332,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2963,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z344,Z4449,Z344,Z344⟩,⟨(R Z1332 u30 30),(R Z5383 u100 100),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z7526 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4672,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1630,Z5612,Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z7003 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R Z7672 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z992,(R Z5120 u78 78),Z992,Z992⟩,⟨Z1939,(R Z5805 u100 100),Z1939,Z1939⟩,⟨(R u56 Z2747 56),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3712,Z7819,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4186 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1149 23),(R Z5282 u100 100),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2210 43),Z6476,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2990,(R (R Z7422 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z394 72),Z4562,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u91 Z1397 91),Z5410,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2356 109),Z6858,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3210 u128 128),Z7574,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨Z1678,Z5636,Z1678,Z1678⟩,⟨(R u113 Z2558 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3559,(R Z7697 u30 30),Z3559,Z3559⟩⟩,⟨⟨Z1008,(R (R Z5159 u78 78) u100 100),Z1008,Z1008⟩,⟨Z1979,Z5835,Z1979,Z1979⟩,⟨(R Z2784 u120 120),(R (R Z7310 u16 16) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3774,(R (R Z7848 u64 64) u128 128),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1021,(R Z5165 u78 78),Z1021,Z1021⟩,⟨Z1986,Z5841,Z1986,Z1986⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7320 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4228,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1156 23),Z5289,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2218 43),(R Z6552 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2995,Z7429,Z2995,Z2995⟩⟩,⟨⟨(R u72 Z399 72),Z4570,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),Z5433,(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u109 Z2363 109),(R Z6892 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3236 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z4724,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5642,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7109 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,Z7725,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5185 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R u56 Z2846 56),(R (R Z7344 u16 16) u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z267,Z4295,Z267,Z267⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5312,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u43 Z2245 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R Z7453 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z478,(R Z4603 u100 100),Z478,Z478⟩,⟨(R u29 Z1492 29),(R Z5474 u100 100),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R Z2482 u128 128),Z6935,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3326,Z7624,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5070 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5763,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2647 56),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3633,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z5213 u100 100),Z1111,Z1111⟩,⟨(R u56 Z2057 56),(R (R Z6230 u64 64) u128 128),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4362,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1309,Z5350,Z1309,Z1309⟩,⟨(R u45 Z2312 45),Z6779,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3113 45),(R (R Z7488 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4645,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z1582,Z5498,Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R Z6972 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,(R Z7652 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z933,(R (R Z5093 u78 78) u100 100),Z933,Z933⟩,⟨Z1863,Z5786,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z7238 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3675,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4165 u78 78),Z141,Z141⟩,⟨Z1136,Z5269,Z1136,Z1136⟩,⟨Z2175,(R Z6364 u92 92),Z2175,Z2175⟩,⟨Z2975,(R Z7402 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R u72 Z383 72),Z4460,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1342,Z5391,Z1342,Z1342⟩,⟨Z2329,(R Z6820 u30 30),Z2329,Z2329⟩,⟨Z3189,(R Z7536 u30 30),Z3189,Z3189⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4684,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5620 u100 100),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z7018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7678,Z3491,Z3491⟩⟩,⟨⟨Z997,(R Z5126 u78 78),Z997,Z997⟩,⟨Z1955,(R Z5814 u100 100),Z1955,Z1955⟩,⟨Z2759,(R (R Z7292 u64 64) u128 128),Z2759,Z2759⟩,⟨Z3739,(R (R Z7832 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R Z5170 u78 78),Z1028,Z1028⟩,⟨Z1990,Z5846,Z1990,Z1990⟩,⟨(R u23 Z2807 23),(R Z7324 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z227 65),Z4235,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),Z5293,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2224 43),(R Z6570 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R Z7434 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z403 72),Z4579,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1426,Z5440,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3252,(R Z7598 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R u72 Z812 72),Z4728,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1746,Z5650,Z1746,Z1746⟩,⟨(R u113 Z2613 113),(R Z7137 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R (R Z7733 u30 30) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z5192 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,(R Z5994 u30 30),Z2041,Z2041⟩,⟨(R u56 Z2853 56),(R (R Z7355 u16 16) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z271 u8 8),Z4308,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u56 Z1219 56),Z5319,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2269 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R Z7457 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z495,(R Z4614 u100 100),Z495,Z495⟩,⟨Z1563,(R Z5479 u100 100),Z1563,Z1563⟩,⟨(R Z2486 u128 128),Z6941,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3351,(R (R Z7629 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z904,(R Z5075 u78 78),Z904,Z904⟩,⟨(R u107 Z1827 107),Z5768,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z7193 u30 30),Z2669,Z2669⟩,⟨Z3641,(R Z7776 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,Z5219,Z1123,Z1123⟩,⟨(R u56 Z2066 56),Z6296,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2949,(R Z7384 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u23 Z320 23),Z4368,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1316,Z5375,Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z6785,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7502 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z4652,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,⟨(R u23 Z1592 23),Z5506,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2518 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,(R Z7656 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R u91 Z970 91),(R Z5097 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 Z1904 45),(R Z5790 u100 100),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3683,Z7799,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4170 u78 78),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1140,Z5274,Z1140,Z1140⟩,⟨Z2198,(R (R Z6448 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2983,(R (R Z7410 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z387 72),(R Z4553 u100 100),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1352,Z5396,Z1352,Z1352⟩,⟨(R u45 Z2333 45),(R Z6845 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,(R (R Z7563 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z724,Z4697,Z724,Z724⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,Z7683,Z3528,Z3528⟩⟩,⟨⟨Z1001,(R Z5151 u78 78),Z1001,Z1001⟩,⟨Z1964,Z5823,Z1964,Z1964⟩,⟨Z2777,(R (R Z7297 u16 16) u92 92),Z2777,Z2777⟩,⟨Z3760,Z7837,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),(R Z5175 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7328 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4254,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1170 23),Z5300,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2229 107),(R Z6594 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3033 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4583,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1436 u12 12) u27 27),Z5465,(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7602 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u76 Z822 76),(R Z5058 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1774,(R Z5754 u100 100),Z1774,Z1774⟩,⟨Z2626,(R Z7142 u30 30),Z2626,Z2626⟩,⟨Z3613,(R (R Z7738 u30 30) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R Z5199 u100 100),Z1096,Z1096⟩,⟨Z2047,Z6044,Z2047,Z2047⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4332,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1244 72),Z5324,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6722 u30 30),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3099 u128 128),Z7463,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z505,Z4626,Z505,Z505⟩,⟨(R (R Z1570 u78 78) u93 93),Z5486,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7634 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z920,(R Z5081 u78 78),Z920,Z920⟩,⟨Z1849,Z5773,Z1849,Z1849⟩,⟨(R Z2678 u100 100),(R Z7218 u30 30),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3656,(R Z7782 u30 30),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4150 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R Z5238 u100 100),Z1127,Z1127⟩,⟨(R u72 Z2090 72),(R Z6314 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2959,(R Z7390 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z333 72),Z4432,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1323,Z5380,Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4664,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u91 Z1617 91),Z5609,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2523 49),(R Z6997 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7662,Z3460,Z3460⟩⟩,⟨⟨Z989,(R Z5117 u78 78),Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z5797 u100 100),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2734,Z2734⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4180 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1145,(R Z5278 u100 100),Z1145,Z1145⟩,⟨Z2204,Z6466,Z2204,Z2204⟩,⟨Z2987,(R Z7414 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z391 72),Z4558,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1356 u92 92),Z5403,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6851 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z7570,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4701,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5632,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7055 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3543,(R Z7693 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z1005,(R Z5156 u78 78),Z1005,Z1005⟩,⟨Z1969,Z5829,Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3764,Z7843,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z5180 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2017,Z5862,Z2017,Z2017⟩,⟨(R Z2839 u87 87),(R Z7336 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z256,Z4276,Z256,Z256⟩,⟨(R u23 Z1202 23),Z5305,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6612,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u107 Z3042 107),(R Z7449 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z459,(R Z4592 u100 100),Z459,Z459⟩,⟨(R (R u29 Z1488 29) u30 30),Z5470,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R Z2457 u16 16),(R Z6928 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,(R (R Z7611 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1780 u100 100),(R Z5759 u100 100),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2637,(R (R Z7169 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3617,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z5206,Z1102,Z1102⟩,⟨Z2051,Z6094,Z2051,Z2051⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7366 u16 16) u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4350,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1283 91),(R Z5343 u100 100),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 Z2301 45),(R Z6766 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z602 76),Z4632,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u29 Z1575 29),Z5492,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2510 113),(R Z6962 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,(R Z7646 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z927,(R Z5086 u78 78),Z927,Z927⟩,⟨Z1858,Z5778,Z1858,Z1858⟩,⟨(R u49 Z2687 49),(R Z7228 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3670,(R Z7787 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4156 u78 78) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z5244,Z1132,Z1132⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6334,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u87 87),Z4450,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1338,(R Z5384 u100 100),Z1338,Z1338⟩,⟨(R u109 Z2325 109),Z6803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7528 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z676,Z4673,Z676,Z676⟩,⟨(R (R Z1646 u16 16) u30 30),Z5614,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),(R Z7004 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,Z7673,Z3465,Z3465⟩⟩,⟨⟨Z993,(R Z5121 u78 78),Z993,Z993⟩,⟨Z1943,(R Z5806 u100 100),Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R (R Z7277 u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3713,(R (R Z7822 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4188 u78 78),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1151 23),(R Z5283 u100 100),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2212 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,Z7423,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z395 72),Z4563,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1399 91),Z5411,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u109 Z2357 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7576,Z3211,Z3211⟩⟩,⟨⟨(R Z772 u75 75),Z4705,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5637,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,(R Z7086 u30 30),Z2574,Z2574⟩,⟨Z3560,(R Z7702 u30 30),Z3560,Z3560⟩⟩,⟨⟨Z1009,(R (R Z5160 u78 78) u100 100),Z1009,Z1009⟩,⟨Z1981,Z5836,Z1981,Z1981⟩,⟨Z2785,(R (R Z7311 u16 16) u30 30),Z2785,Z2785⟩,⟨Z3776,(R (R Z7850 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1022,(R Z5166 u78 78),Z1022,Z1022⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨(R u56 Z2795 56),(R Z7321 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1158 23),Z5290,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2221 43),(R Z6556 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2996,Z7430,Z2996,Z2996⟩⟩,⟨⟨(R u72 Z400 72),Z4572,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),(R Z5434 u100 100),(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R Z2381 u78 78),Z6904,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3237,(R Z7593 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z809 76),Z4725,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1731,Z5644,Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R (R Z7726 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z1078,(R Z5186 u78 78),Z1078,Z1078⟩,⟨Z2025,Z5972,Z2025,Z2025⟩,⟨(R u56 Z2847 56),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4296,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5314,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u43 Z2247 43),(R (R Z6672 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3068,(R Z7454 u30 30),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u12 12),(R Z4604 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1556,(R Z5475 u100 100),Z1556,Z1556⟩,⟨Z2483,(R Z6936 u92 92),Z2483,Z2483⟩,⟨Z3327,Z7625,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),Z5765,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2648,Z7190,Z2648,Z2648⟩,⟨Z3635,(R Z7773 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨Z2060,(R (R Z6259 u16 16) u30 30),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z7379 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z315,Z4363,Z315,Z315⟩,⟨Z1310,Z5351,Z1310,Z1310⟩,⟨(R u109 Z2313 109),Z6781,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7492 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4646,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5500,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2515 113),(R Z6973 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3420,(R Z7653 u30 30),Z3420,Z3420⟩⟩,⟨⟨Z934,(R Z5094 u78 78),Z934,Z934⟩,⟨Z1890,Z5787,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7239 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3677,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4166 u78 78),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1137,Z5270,Z1137,Z1137⟩,⟨Z2176,(R (R Z6400 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2976,Z7405,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z384 72),Z4464,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1343,Z5392,Z1343,Z1343⟩,⟨(R u45 Z2330 45),Z6824,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3191,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4686,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5623 u100 100),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2548,Z7022,Z2548,Z2548⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩,⟨⟨Z998,(R (R Z5148 u78 78) u100 100),Z998,Z998⟩,⟨Z1956,(R Z5815 u100 100),Z1956,Z1956⟩,⟨Z2768,(R Z7293 u16 16),Z2768,Z2768⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R Z5171 u78 78),Z1031,Z1031⟩,⟨Z1991,Z5850,Z1991,Z1991⟩,⟨Z2827,(R Z7325 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z231 65),Z4236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),Z5295,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2226 107),(R Z6574 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z7435 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z404 72),Z4580,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1428,Z5441,Z1428,Z1428⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3258 u128 128),(R Z7599 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z813,Z4730,Z813,Z813⟩,⟨Z1754,Z5651,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z7138 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,(R (R Z7734 u30 30) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1093 u93 93),Z5193,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2043,Z6012,Z2043,Z2043⟩,⟨(R u56 Z2856 56),(R (R Z7357 u16 16) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z272,Z4329,Z272,Z272⟩,⟨Z1238,Z5320,Z1238,Z1238⟩,⟨(R u107 Z2271 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),(R Z7458 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4616 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5480 u100 100),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),Z6942,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R (R Z7631 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z905,(R Z5078 u78 78),Z905,Z905⟩,⟨(R u107 Z1828 107),Z5769,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2675 u100 100) u120 120),Z7200,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3652,(R Z7777 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5220,Z1124,Z1124⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨Z2952,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z328 72),Z4429,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨(R u109 Z2317 109),Z6786,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),(R Z7503 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z618,Z4653,Z618,Z618⟩,⟨(R u91 Z1604 91),Z5507,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2519 113),Z6988,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,(R Z7657 u30 30),Z3455,Z3455⟩⟩,⟨⟨(R u91 Z971 91),(R Z5099 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1913,(R Z5791 u100 100),Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3684,(R (R Z7802 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4171 u78 78),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1142,Z5275,Z1142,Z1142⟩,⟨Z2201,Z6452,Z2201,Z2201⟩,⟨Z2984,Z7411,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z388 72),(R Z4554 u100 100),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1353,Z5397,Z1353,Z1353⟩,⟨(R u45 Z2334 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3203,Z7567,Z3203,Z3203⟩⟩,⟨⟨(R Z746 u16 16),Z4698,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1665,Z5629,Z1665,Z1665⟩,⟨(R u113 Z2552 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R (R Z7684 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z1002,(R Z5152 u78 78),Z1002,Z1002⟩,⟨Z1965,Z5825,Z1965,Z1965⟩,⟨Z2778,(R (R Z7298 u16 16) u30 30),Z2778,Z2778⟩,⟨Z3761,Z7838,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5176 u78 78),Z1038,Z1038⟩,⟨Z1995,Z5856,Z1995,Z1995⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7330 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z244,Z4255,Z244,Z244⟩,⟨(R u23 Z1172 23),Z5301,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2232 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R (R Z7444 u30 30) u92 92),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5466,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,(R Z7603 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z823 72),(R Z5060 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1775,(R Z5755 u100 100),Z1775,Z1775⟩,⟨Z2628,(R Z7143 u30 30),Z2628,Z2628⟩,⟨Z3614,(R (R Z7739 u30 30) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,Z5202,Z1098,Z1098⟩,⟨Z2048,Z6058,Z2048,Z2048⟩,⟨(R u56 Z2863 56),(R (R Z7362 u16 16) u30 30),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z283,(R Z4334 u100 100),Z283,Z283⟩,⟨(R (R Z1249 u87 87) u120 120),Z5325,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6724,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4628,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1571 u78 78),Z5487,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7639,Z3372,Z3372⟩⟩,⟨⟨Z922,(R Z5082 u78 78),Z922,Z922⟩,⟨Z1850,Z5774,Z1850,Z1850⟩,⟨(R (R Z2679 u100 100) u120 120),Z7223,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3658,(R Z7783 u30 30),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4151 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5239,Z1128,Z1128⟩,⟨(R (R Z2096 u100 100) u120 120),(R Z6316 u30 30),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,⟨Z2960,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u72 Z335 72),Z4444,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1327,Z5381,Z1327,Z1327⟩,⟨(R u109 Z2322 109),Z6794,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R (R Z7522 u30 30) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4666,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5610,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,Z7664,Z3462,Z3462⟩⟩,⟨⟨Z990,(R (R Z5118 u78 78) u100 100),Z990,Z990⟩,⟨(R u109 Z1930 109),(R Z5802 u100 100),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2736 56),(R Z7257 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3708,(R (R Z7816 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4182 u78 78),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1146,(R Z5279 u100 100),Z1146,Z1146⟩,⟨Z2205,Z6468,Z2205,Z2205⟩,⟨Z2988,Z7419,Z2988,Z2988⟩⟩,⟨⟨(R u72 Z392 72),Z4560,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1357 u92 92),Z5406,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2338 45),(R Z6853 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),Z7571,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z750,Z4702,Z750,Z750⟩,⟨(R (R Z1676 u92 92) u128 128),Z5633,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7063 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,(R Z7695 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z1006,(R (R Z5157 u78 78) u100 100),Z1006,Z1006⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨(R Z2782 u120 120),(R Z7307 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3765,(R (R Z7845 u64 64) u128 128),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R Z5181 u78 78),Z1042,Z1042⟩,⟨Z2018,Z5866,Z2018,Z2018⟩,⟨(R u56 Z2841 56),(R Z7338 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z264,(R Z4280 u100 100),Z264,Z264⟩,⟨(R u23 Z1203 23),Z5306,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2242,(R (R Z6628 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7450 u92 92),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z466,(R Z4596 u100 100),Z466,Z466⟩,⟨(R (R u29 Z1489 29) u30 30),Z5471,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1781 u100 100),(R Z5760 u100 100),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u56 Z2639 56),(R Z7175 u16 16),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3618,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨(R u56 Z2052 56),(R (R Z6098 u64 64) u128 128),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u49 Z2902 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R u91 Z1284 91),Z5346,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 Z2309 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7484,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z604 76),Z4640,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u29 Z1576 29),Z5494,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2511 113),Z6967,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,(R Z7647 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z930,(R Z5087 u78 78),Z930,Z930⟩,⟨Z1859,Z5780,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z7229 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3671,(R Z7788 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4158 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z5245,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6336,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2970,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z380 72),Z4451,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1339,(R Z5385 u100 100),Z1339,Z1339⟩,⟨(R u109 Z2326 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z689,Z4674,Z689,Z689⟩,⟨(R (R Z1647 u30 30) u64 64),Z5615,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7005 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,Z7674,Z3467,Z3467⟩⟩,⟨⟨Z994,(R Z5122 u78 78),Z994,Z994⟩,⟨Z1947,(R Z5808 u100 100),Z1947,Z1947⟩,⟨(R u56 Z2749 56),Z7279,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3715,(R (R Z7826 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R u23 Z1152 23),(R Z5284 u100 100),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2213 43),Z6520,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2992,(R Z7424 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z396 72),Z4564,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z1401 91),Z5415,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2358 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z773 u75 75),Z4706,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5638,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3561,(R Z7703 u30 30),Z3561,Z3561⟩⟩,⟨⟨Z1016,(R (R Z5162 u78 78) u100 100),Z1016,Z1016⟩,⟨Z1982,Z5837,Z1982,Z1982⟩,⟨(R Z2786 u120 120),(R Z7315 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3794,(R (R Z7851 u64 64) u128 128),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z5167 u78 78),Z1025,Z1025⟩,⟨Z1988,Z5844,Z1988,Z1988⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7322 u16 16) u92 92),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4233,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),Z5291,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2222 43),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2997,Z7432,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z401 72),Z4577,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z5437,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6905,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3248,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R u76 Z810 76),Z4726,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1742,Z5645,Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7119 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3586,(R (R Z7729 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5190 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2028,Z5984,Z2028,Z2028⟩,⟨(R u56 Z2850 56),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4304,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u56 Z1214 56),Z5317,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2248 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R Z7455 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4610 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1558,(R Z5476 u100 100),Z1558,Z1558⟩,⟨(R Z2484 u128 128),(R Z6937 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3328,(R (R Z7626 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z894,(R Z5072 u78 78),Z894,Z894⟩,⟨(R u43 Z1793 43),Z5766,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2652,Z7191,Z2652,Z2652⟩,⟨Z3637,(R Z7774 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3962,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u30 30),Z5216,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u56 Z2061 56),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u23 Z317 23),Z4364,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1311,(R Z5373 u100 100),Z1311,Z1311⟩,⟨(R u109 Z2314 109),(R Z6783 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z4647,(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5501,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2516 113),Z6977,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R Z7654 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z936,(R Z5095 u78 78),Z936,Z936⟩,⟨(R u45 Z1892 45),Z5788,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7244,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3680,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4168 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1138,Z5271,Z1138,Z1138⟩,⟨Z2177,(R Z6416 u30 30),Z2177,Z2177⟩,⟨Z2978,Z7406,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z385 72),Z4466,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1350,Z5394,Z1350,Z1350⟩,⟨(R u45 Z2331 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3193,Z7554,Z3193,Z3193⟩⟩,⟨⟨(R Z696 u30 30),Z4688,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1653,(R Z5624 u100 100),Z1653,Z1653⟩,⟨(R u113 Z2549 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,(R (R Z7681 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z999,(R Z5149 u78 78),Z999,Z999⟩,⟨Z1959,(R Z5816 u100 100),Z1959,Z1959⟩,⟨Z2769,(R Z7294 u16 16),Z2769,Z2769⟩,⟨Z3758,Z7834,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R Z5172 u78 78),Z1034,Z1034⟩,⟨Z1992,Z5852,Z1992,Z1992⟩,⟨Z2830,(R Z7326 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z232 65),Z4252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1164 23),Z5297,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2227 107),(R Z6582 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3028 107),Z7440,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z405 72),Z4581,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1431,Z5442,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3260 u128 128),(R Z7600 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4732,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1755,Z5652,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7140 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,(R (R Z7735 u30 30) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5195,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R u56 Z2859 56),(R (R Z7358 u16 16) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z273 u8 8),Z4330,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u72 Z1239 72),Z5321,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6712 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3078 u64 64),(R Z7459 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4620 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5483,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2496 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R (R Z7632 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z906,(R (R Z5079 u78 78) u100 100),Z906,Z906⟩,⟨(R u107 Z1830 107),Z5771,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2676 u120 120),(R (R Z7201 u64 64) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3653,(R Z7779 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R Z4140 u78 78),Z88,Z88⟩,⟨Z1125,Z5221,Z1125,Z1125⟩,⟨(R u72 Z2079 72),Z6304,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2956,(R Z7388 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R u72 Z330 72),Z4430,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1321,Z5377,Z1321,Z1321⟩,⟨(R u109 Z2319 109),Z6788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),Z7506,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4655,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1605 91),Z5508,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2521 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,(R Z7658 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z982 91),(R Z5100 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u109 Z1918 109),(R Z5795 u100 100),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z7253 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3686,Z7805,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4172 u78 78),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1143,Z5276,Z1143,Z1143⟩,⟨Z2202,(R Z6456 u92 92),Z2202,Z2202⟩,⟨Z2985,Z7412,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z389 72),(R Z4555 u100 100),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1354 u92 92),Z5401,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6849 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),(R Z7568 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4699,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1672 u92 92),Z5630,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2553 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R (R Z7686 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z1003,(R Z5154 u78 78),Z1003,Z1003⟩,⟨Z1966,Z5826,Z1966,Z1966⟩,⟨Z2779,(R Z7302 u16 16),Z2779,Z2779⟩,⟨Z3762,(R (R Z7839 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),(R Z5177 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,Z5860,Z1996,Z1996⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z247,Z4256,Z247,Z247⟩,⟨(R u23 Z1173 23),Z5302,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2233 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R Z7447 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4586,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6925 u16 16),Z2435,Z2435⟩,⟨Z3317,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1778 u100 100),(R Z5756 u100 100),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u56 Z2633 56),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3615,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z5203,Z1099,Z1099⟩,⟨Z2049,(R Z6066 u30 30),Z2049,Z2049⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7364 u16 16) u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4336 u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1254,Z5326,Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7478 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4629,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5489,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R (R Z7642 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z924,(R Z5083 u78 78),Z924,Z924⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨(R (R Z2680 u100 100) u120 120),(R (R Z7226 u64 64) u128 128),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3660,(R Z7784 u30 30),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6320,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,(R Z7393 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z341,Z4448,Z341,Z341⟩,⟨(R Z1330 u30 30),(R Z5382 u100 100),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6796 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R Z7525 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z659 109),Z4668,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z5611,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R Z7002 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R Z7666 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z991,(R Z5119 u78 78),Z991,Z991⟩,⟨(R u109 Z1931 109),(R Z5804 u100 100),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2737 56),(R Z7263 u30 30),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3710,Z7818,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4184 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1147,(R Z5280 u100 100),Z1147,Z1147⟩,⟨Z2206,Z6474,Z2206,Z2206⟩,⟨Z2989,Z7421,Z2989,Z2989⟩⟩,⟨⟨(R u72 Z393 72),Z4561,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R Z1359 u92 92),Z5409,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,Z7573,Z3209,Z3209⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨(R (R Z1677 u92 92) u128 128),Z5635,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7073 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3557,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3557,Z3557⟩⟩,⟨⟨Z1007,(R (R Z5158 u78 78) u100 100),Z1007,Z1007⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨(R Z2783 u120 120),(R Z7309 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3773,(R (R Z7847 u64 64) u128 128),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5182 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2020,Z5867,Z2020,Z2020⟩,⟨(R u56 Z2843 56),(R Z7339 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z265,Z4293,Z265,Z265⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5310,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u43 Z2243 43),(R (R Z6649 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7451 u92 92),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z476,(R Z4600 u100 100),Z476,Z476⟩,⟨(R (R u29 Z1490 29) u30 30),Z5472,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6933,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,Z7620,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5761,Z1782,Z1782⟩,⟨(R u56 Z2645 56),(R (R Z7178 u16 16) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3619,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨Z2054,(R (R Z6168 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u113 Z2921 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4360,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1305 u93 93),Z5347,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2310 45),(R Z6774 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,(R (R Z7485 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z606 76),Z4642,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u23 Z1580 23),Z5496,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2512 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,(R Z7648 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z931,(R Z5089 u78 78),Z931,Z931⟩,⟨Z1861,Z5781,Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z7234,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5246,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2971,Z7399,Z2971,Z2971⟩⟩,⟨⟨(R u72 Z381 72),Z4452,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1340,(R Z5388 u100 100),Z1340,Z1340⟩,⟨(R u109 Z2327 109),Z6806,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7531 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4675,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5616,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7675,Z3488,Z3488⟩⟩,⟨⟨Z995,(R Z5124 u78 78),Z995,Z995⟩,⟨Z1950,(R Z5809 u100 100),Z1950,Z1950⟩,⟨(R u56 Z2750 56),(R (R Z7286 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3733,(R (R Z7829 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1154 23),Z5286,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2214 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2993,(R Z7425 u30 30),Z2993,Z2993⟩⟩,⟨⟨(R u72 Z397 72),Z4566,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),Z5416,(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u109 Z2360 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R Z7579 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z775 u75 75),Z4707,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5640,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7098 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3570,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z1018,(R (R Z5163 u78 78) u100 100),Z1018,Z1018⟩,⟨Z1983,Z5838,Z1983,Z1983⟩,⟨Z2787,(R Z7316 u16 16),Z2787,Z2787⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38621 ok38621)
