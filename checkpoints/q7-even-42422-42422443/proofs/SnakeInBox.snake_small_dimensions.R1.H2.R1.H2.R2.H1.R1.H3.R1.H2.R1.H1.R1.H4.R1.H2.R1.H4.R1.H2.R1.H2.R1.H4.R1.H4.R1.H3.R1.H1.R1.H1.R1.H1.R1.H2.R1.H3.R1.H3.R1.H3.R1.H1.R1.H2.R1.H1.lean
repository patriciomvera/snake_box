import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s12142 : Store4 := (node (node (node (node (node (lf 286727) (lf 1044949476249747592) (lf 9445881518900173848766) (lf 103364026236936)) (node (lf 14429659287) (lf 8255168603) (lf 3342661) (lf 15839035540)) (node (lf 483375) (lf 1908841) (lf 1135014320159031342) (lf 129757942677608)) (node (lf 138001394393243) (lf 8121131109) (lf 9298167925027583557696) (lf 138001394393243))) (node (node (lf 10000343173) (lf 5302181903) (lf 70926889525313) (lf 990899679288393736)) (node (lf 6375596047) (lf 138553499295962) (lf 3359067) (lf 15973122158)) (node (lf 12886327464) (lf 136355079848104) (lf 1135014321366990912) (lf 114362363281476)) (node (lf 8523341855) (lf 974951) (lf 9372063005305799114848) (lf 8523341855))) (node (node (lf 1171595) (lf 1513271053890756686) (lf 1157564758855778496) (lf 129752305352718)) (node (lf 794649) (lf 140202699579551) (lf 3252619) (lf 130854501433454)) (node (lf 134702322458773) (lf 69826572574767) (lf 1144031966183538774) (lf 130855843250256)) (node (lf 565315) (lf 17114833147) (lf 2023572) (lf 565315))) (node (node (lf 10403094675) (lf 134705007206597) (lf 3424553) (lf 127552879132686)) (node (lf 15503515811) (lf 15504007331) (lf 107212585173016) (lf 13288898630)) (node (lf 8120639541) (lf 1007715) (lf 1144052856904466556) (lf 1044957174105440350)) (node (lf 12027736546106338197510) (lf 141304224522429) (lf 16577691812) (lf 12027736546106338197510)))) (node (node (node (lf 1204357) (lf 1695939) (lf 70927023841393) (lf 103364428890120)) (node (lf 1253401) (lf 16846135515) (lf 3162443) (lf 13154549828)) (node (lf 7449468943) (lf 66528037642343) (lf 107214464221236) (lf 120959433932868)) (node (lf 139101174472891) (lf 8389566549) (lf 9372062987713613070400) (lf 139101174472891))) (node (node (lf 13221666949) (lf 14027448519) (lf 70926620958785) (lf 14765064200)) (node (lf 122606218076303) (lf 69825498701911) (lf 3375461) (lf 140752253517952)) (node (lf 417827) (lf 16040960235) (lf 123158725681248) (lf 122058944790596)) (node (lf 17114341567) (lf 2023655) (lf 1117019159479058534) (lf 17114341567))) (node (node (lf 1216014783430647814) (lf 6107603027) (lf 3383707) (lf 11007016974)) (node (lf 15235063971) (lf 1843297) (lf 3473785) (lf 15973171310)) (node (lf 93696104730989123072213014) (lf 110621361578709332567638062) (lf 1144037463741677664) (lf 1071977671552778320)) (node (lf 1728707) (lf 17114816699) (lf 12617728051) (lf 1728707))) (node (node (lf 99516071190675) (lf 1098999269653364932) (lf 3375413) (lf 1044956069359321102)) (node (lf 1333122668064743462) (lf 1892455) (lf 1008913529518686238) (lf 129756332064848)) (node (lf 8120639529) (lf 2007267) (lf 109962437984296) (lf 1062977070307278942)) (node (lf 8486466157489704943750) (lf 139104127525053) (lf 135804451586116) (lf 8486466157489704943750)))) (node (node (node (lf 1335431) (lf 1925339) (lf 70927023808577) (lf 11006967816)) (node (lf 101165338640520) (lf 14698569883) (lf 3244369) (lf 1153029266679529540)) (node (lf 12819226767) (lf 62129454227497) (lf 107214866874426) (lf 14899707998)) (node (lf 138551150198964) (lf 16980582645) (lf 136352864600176) (lf 138551150198964))) (node (node (lf 4764803079) (lf 16040714439) (lf 141304358969569) (lf 129757137141768)) (node (lf 999886538786652302) (lf 105785658228184424664186958) (lf 3359079) (lf 1343642)) (node (lf 1466531) (lf 16846282987) (lf 13423370352) (lf 140750642741316)) (node (lf 17114325167) (lf 13872496543863466164280) (lf 135803645329459) (lf 17114325167))) (node (node (lf 13892837519) (lf 14698602707) (lf 3326217) (lf 12617629710)) (node (lf 92370051022980) (lf 8657838161) (lf 3391869) (lf 129757942595688)) (node (lf 1564851) (lf 1076488969238724782) (lf 126456924340326) (lf 15973711982)) (node (lf 178127595151426) (lf 1711438235534573684) (lf 14765211699) (lf 178127595151426))) (node (node (lf 954862087250813074) (lf 1098999269653250196) (lf 3424567) (lf 12617728148)) (node (lf 15637749927) (lf 131407277777095) (lf 878307491728326696) (lf 1933476)) (node (lf 16711622837) (lf 2023635) (lf 1116985074618499112) (lf 16711622837)) (node (lf 128107132035271) (lf 2089087) (lf 16577708126) (lf 128107132035271)))) (node (node (node (lf 1335443) (lf 6376005711) (lf 70926889590897) (lf 120958896635912)) (node (lf 981886983751221386) (lf 139103053766869) (lf 3473749) (lf 129756331933776)) (node (lf 1071961176664227982) (lf 136904835915945) (lf 107215269429312) (lf 122060556173406)) (node (lf 8523358271) (lf 16980549813) (lf 1117015860944175200) (lf 8523358271))) (node (node (lf 145137145552902) (lf 16040714383) (lf 141304224751809) (lf 103364026286094)) (node (lf 253977) (lf 123710025162911) (lf 3457393) (lf 1540250)) (node (lf 103916265447589) (lf 16913375466) (lf 116561319690324) (lf 130855172161606)) (node (lf 1441222253865320504) (lf 1121531563521933496) (lf 135802303610888) (lf 1441222253865320504))) (node (node (lf 1712265) (lf 186924762046546) (lf 3293455) (lf 108861181181966)) (node (lf 3154452519) (lf 1153045214564942032) (lf 3441023) (lf 14765490340)) (node (lf 1368215) (lf 62129856913489) (lf 138551552344176) (lf 15839592552)) (node (lf 116561454579844) (lf 139105067049149) (lf 12617809971) (lf 116561454579844))) (node (node (lf 2080579607) (lf 1108007568553951430) (lf 3522881) (lf 12617810068)) (node (lf 101716168319113) (lf 9076870068535266394278) (lf 1144021519011135528) (lf 15839494308)) (node (lf 16711622809) (lf 1728691) (lf 1008901981559586862) (lf 16711622809)) (node (lf 1044949476249747652) (lf 141304358887647) (lf 16577839214) (lf 1044949476249747652))))) (node (node (node (node (lf 1161964990027153414) (lf 1044949476249731208) (lf 9408965512754617893054) (lf 9933225992)) (node (lf 10671546515) (lf 1558312547588464722) (lf 3162439) (lf 1540244)) (node (lf 876591) (lf 62129454243941) (lf 878307492533633076) (lf 130857722740846)) (node (lf 1126004373065261234) (lf 8121131093) (lf 9371954901322555981888) (lf 1126004373065261234))) (node (node (lf 11074084997) (lf 7449862223) (lf 70926889394241) (lf 8560172030501967134728)) (node (lf 87421577519247) (lf 138553297944788) (lf 3162463) (lf 122060555845726)) (node (lf 1466419) (lf 1925227) (lf 1144021520621748288) (lf 8560226106682844512324)) (node (lf 12953575611) (lf 974935) (lf 126451354222692) (lf 12953575611))) (node (node (lf 1269899) (lf 15101206729) (lf 3162371) (lf 103364428939278)) (node (lf 794689) (lf 9371954918371161194702) (lf 3375481) (lf 120959433654340)) (node (lf 9002857885867424759972) (lf 69826438291503) (lf 123158389456992) (lf 999920077514719312)) (node (lf 581699) (lf 16980598971) (lf 14765162547) (lf 581699))) (node (node (lf 14161191059) (lf 121510330671253) (lf 3195179) (lf 15838855182)) (node (lf 15503581351) (lf 15772442787) (lf 1116999920173121560) (lf 129755660976198)) (node (lf 4362543145) (lf 111830139851395718072385586) (lf 1008889886931681304) (lf 1153043565162528862)) (node (lf 8486466157489772093634) (lf 139104664527069) (lf 1540147) (lf 8486466157489772093634)))) (node (node (node (lf 1335429) (lf 1925327) (lf 70927023841345) (lf 1044919785072951304)) (node (lf 84122774184073) (lf 14832853147) (lf 3195211) (lf 120959433605188)) (node (lf 11142328850567594819598) (lf 62129454243881) (lf 1135014320561684532) (lf 1044942878306795588)) (node (lf 139100906021045) (lf 8389566517) (lf 13422690404) (lf 139100906021045))) (node (node (lf 13221798021) (lf 14966989007) (lf 70926084087873) (lf 15838806024)) (node (lf 122608365592731) (lf 53332690001951) (lf 3391845) (lf 129757271457886)) (node (lf 417811) (lf 15906726115) (lf 13423370340) (lf 127556503011396)) (node (lf 12819325103) (lf 2023639) (lf 1144050653250650224) (lf 12819325103))) (node (node (lf 1216014783430770703) (lf 6107619411) (lf 3178761) (lf 120957286072334)) (node (lf 1017911383462019235) (lf 70925010329681) (lf 3539321) (lf 127558114033768)) (node (lf 1515699) (lf 110621361578709332299202606) (lf 13087146084) (lf 14899970142)) (node (lf 1859779) (lf 16846250171) (lf 114359544709171) (lf 1859779))) (node (node (lf 117110136316053) (lf 990909030104334484) (lf 3391797) (lf 1071977667123593230)) (node (lf 11342766245) (lf 61029942616135) (lf 107212987826206) (lf 1802404)) (node (lf 8120639513) (lf 2007251) (lf 1117002670025932840) (lf 1071986468585324638)) (node (lf 114912455614661) (lf 9445872513900345131196) (lf 16577511494) (lf 114912455614661)))) (node (node (node (lf 1597575) (lf 1925259) (lf 70927023743073) (lf 120957286023176)) (node (lf 837756402512576650) (lf 16846119067) (lf 3293521) (lf 129755660845126)) (node (lf 16040583343) (lf 66527500738601) (lf 1116999922454822970) (lf 15570796648)) (node (lf 138551351550132) (lf 16712114389) (lf 139651399532656) (lf 138551351550132))) (node (node (lf 4764852231) (lf 13893165199) (lf 141304358969537) (lf 1071977666720940040)) (node (lf 999903581552459926) (lf 105785658228184424664121374) (lf 3408231) (lf 14765293722)) (node (lf 1466515) (lf 16913375466) (lf 136352865214584) (lf 1071977670747471940)) (node (lf 17114325151) (lf 1153058410315284712) (lf 135805658841139) (lf 17114325151))) (node (node (lf 7600842271574514024582) (lf 14430134419) (lf 3162383) (lf 120958896685070)) (node (lf 810740302977712260) (lf 123710025212113) (lf 3416479) (lf 107764757332036)) (node (lf 1466519) (lf 1144045712696787118) (lf 1135033563021803622) (lf 17181671552)) (node (lf 116561655931074) (lf 141304224768237) (lf 122056126218291) (lf 116561655931074))) (node (node (lf 7822230218758660702340) (lf 1761367) (lf 3391803) (lf 107762475499588)) (node (lf 12416524453) (lf 128108608413863) (lf 109964250382376) (lf 15973253230)) (node (lf 12953526425) (lf 2056419) (lf 1035920280788975656) (lf 12953526425)) (node (lf 128106595147913) (lf 70927023726687) (lf 2023660) (lf 128106595147913)))) (node (node (node (lf 1597587) (lf 7449747535) (lf 70926889590881) (lf 129754989658120)) (node (lf 8043618172539877081226) (lf 139103322218709) (lf 3490133) (lf 1802388)) (node (lf 1433769) (lf 136904835670185) (lf 1035935129564659776) (lf 127558114312296)) (node (lf 4228341807) (lf 16443416757) (lf 1135030259722092640) (lf 4228341807))) (node (node (lf 145138219294726) (lf 1712209) (lf 141304224555201) (lf 882786900355088398)) (node (lf 532511) (lf 123710025097375) (lf 3482023) (lf 14765490330)) (node (lf 103916265447573) (lf 2064621) (lf 1135023667417153620) (lf 1062971571138445382)) (node (lf 17248559295) (lf 1153058410315186360) (lf 135799619305486) (lf 17248559295))) (node (node (lf 13959807112) (lf 121510330785989) (lf 3326223) (lf 114358739402766)) (node (lf 6912548903) (lf 140752589668560) (lf 3473791) (lf 936856485639094340)) (node (lf 2023575) (lf 70926084202577) (lf 139651063988336) (lf 15973843054)) (node (lf 1630279) (lf 141304224719085) (lf 114361223118928) (lf 1630279))) (node (node (lf 5838675991) (lf 1108007568553951382) (lf 3178821) (lf 108862658216006)) (node (lf 15637881001) (lf 9076843046387410583718) (lf 109964250431534) (lf 130856648999022)) (node (lf 1531963) (lf 9224480056518695862450) (lf 1008908578629353530) (lf 1531963)) (node (lf 936859236700815496) (lf 9445881521099734106334) (lf 135805659742318) (lf 936859236700815496))))) (node (node (node (node (lf 1106053) (lf 876635) (lf 2105473) (lf 120956212281352)) (node (lf 14429642899) (lf 14967087323) (lf 3227975) (lf 14765490324)) (node (lf 1342130966965370914) (lf 66527500755045) (lf 109964250480692) (lf 140753327390848)) (node (lf 1126004372998078618) (lf 8121131061) (lf 1116998268758130752) (lf 1126004372998078618))) (node (node (lf 13221568645) (lf 6375989263) (lf 70926621089889) (lf 114358336749576)) (node (lf 122606218076311) (lf 138553499295956) (lf 3318163) (lf 15839494292)) (node (lf 434227) (lf 8255299691) (lf 116561655914580) (lf 1062963874422718532)) (node (lf 12953575599) (lf 2040055) (lf 1117019159478976612) (lf 12953575599))) (node (node (lf 1171471) (lf 123159329751240) (lf 3318163) (lf 882790198889971726)) (node (lf 1335331) (lf 8265145767599913156766) (lf 3408249) (lf 1802394)) (node (lf 9002857885867424759956) (lf 110621361578709332567834702) (lf 1117015865977405536) (lf 1044956073788506192)) (node (lf 1614019) (lf 17114816747) (lf 135805256499304) (lf 1614019))) (node (node (lf 10403111059) (lf 134705007206549) (lf 3309867) (lf 130851414065166)) (node (lf 8486285992611741450374) (lf 1053968771877191842) (lf 109964250300446) (lf 13959987280)) (node (lf 8120705081) (lf 2023669) (lf 1008893185466564638) (lf 129757943136360)) (node (lf 7896134315035445444742) (lf 139104664527037) (lf 14765490227) (lf 7896134315035445444742)))) (node (node (node (lf 1597573) (lf 1794243) (lf 70927023808625) (lf 129752707956744)) (node (lf 101715094446217) (lf 16846151899) (lf 3178833) (lf 999906879348654148)) (node (lf 11745419407) (lf 66527500754985) (lf 1144021519816441908) (lf 13960183888)) (node (lf 139101174472885) (lf 7852564565) (lf 136352864600164) (lf 139101174472885))) (node (node (lf 1105927) (lf 16040730831) (lf 141304359002361) (lf 999920072682881032)) (node (lf 122606218043535) (lf 69825498701855) (lf 3424613) (lf 130857722609774)) (node (lf 1482931) (lf 16846266603) (lf 126457260564582) (lf 15839297604)) (node (lf 12819325087) (lf 2039929) (lf 135798813253640) (lf 12819325087))) (node (node (lf 10671480967) (lf 14430150867) (lf 3211529) (lf 1044925283033743374)) (node (lf 810740302977712260) (lf 6510338129) (lf 3187075) (lf 15839494298)) (node (lf 1564857) (lf 1144045712696983758) (lf 138551552344164) (lf 15571058792)) (node (lf 1613893) (lf 9372081034554964132026) (lf 1466522) (lf 1613893))) (node (node (lf 810731505810817156) (lf 1098999269653364884) (lf 3473717) (lf 1153042460416409614)) (node (lf 92919941079177) (lf 108203214782563847118798886) (lf 1116999920575774750) (lf 14899511390)) (node (lf 12953526453) (lf 2007219) (lf 1035920280117870632) (lf 12953526453)) (node (lf 128106595147973) (lf 9445872513899808129212) (lf 1802419) (lf 128106595147973)))) (node (node (node (lf 1335435) (lf 1053962173398139018) (lf 70927023743041) (lf 129753379045384)) (node (lf 981871590588432522) (lf 9224371956933029675162) (lf 3342673) (lf 13959856208)) (node (lf 16040452239) (lf 66528037642281) (lf 109964250579008) (lf 1933500)) (node (lf 1564735) (lf 16712114357) (lf 1008923971792142422) (lf 1564735))) (node (node (lf 13355835527) (lf 16040845519) (lf 141304358772929) (lf 1153042460013756424)) (node (lf 999903581552459918) (lf 105785658228184424395685918) (lf 3309935) (lf 15839035546)) (node (lf 1482805) (lf 1941738) (lf 138551888470140) (lf 14765572166)) (node (lf 1581121) (lf 9445854497302812360888) (lf 140754065293363) (lf 1581121))) (node (node (lf 1171593) (lf 8043744303020015894674) (lf 3211535) (lf 1044938477173276686)) (node (lf 98967120789636) (lf 141302345490653) (lf 3359103) (lf 108864268959814)) (node (lf 1564839) (lf 1144045712428351662) (lf 1144040762276560998) (lf 15839510622)) (node (lf 954873085387358340) (lf 139105067180253) (lf 130852219371571) (lf 954873085387358340))) (node (node (lf 954862087049461892) (lf 12618104422856248672278) (lf 3350935) (lf 14765211796)) (node (lf 11342749833) (lf 131407143526599) (lf 107213658914856) (lf 122060555976798)) (node (lf 16711688377) (lf 2056403) (lf 9150620980841263448104) (lf 16711688377)) (node (lf 128107132035269) (lf 115457138711704186634747966) (lf 15972810803) (lf 128107132035269)))) (node (node (node (lf 1597603) (lf 5436465167) (lf 70926889590849) (lf 1071960074534895624)) (node (lf 1302559) (lf 1135030266232520916) (lf 3359063) (lf 15570468968)) (node (lf 1581231) (lf 136355080093864) (lf 107215269527616) (lf 15839494332)) (node (lf 4228243487) (lf 991351) (lf 1144037459111051360) (lf 4228243487))) (node (node (lf 13490135177) (lf 184724396580942) (lf 141303956119745) (lf 9933275150)) (node (lf 794655) (lf 140202833862815) (lf 3359091) (lf 127555966550120)) (node (lf 101716973625493) (lf 1957999) (lf 1008923977362178134) (lf 14765654096)) (node (lf 17248559293) (lf 8523849851) (lf 9529876494) (lf 17248559293))) (node (node (lf 1234031381231878163) (lf 121510330785941) (lf 3391763) (lf 14765113358)) (node (lf 6912598055) (lf 6913040483) (lf 3506559) (lf 13154680900)) (node (lf 9076653869361316282518) (lf 70926084153425) (lf 1135043458626453624) (lf 17181802624)) (node (lf 12027736550504854511682) (lf 141304224653533) (lf 135803646017616) (lf 12027736550504854511682))) (node (node (lf 5838725143) (lf 1108003719927611542) (lf 3195205) (lf 1343636)) (node (lf 15637749897) (lf 9076870068535266164902) (lf 107214061568046) (lf 140752253649024)) (node (lf 1414197357364863026) (lf 2007157) (lf 1008911877164236864) (lf 1414197357364863026)) (node (lf 8560226109437932765320) (lf 9445881521099734106302) (lf 846754804398145544) (lf 8560226109437932765320))))) (node (node (node (node (lf 1138821) (lf 1486246157188972610) (lf 70927023841401) (lf 129752305303560)) (node (lf 14429708439) (lf 14832853203) (lf 3342663) (lf 130854501384302)) (node (lf 1433647) (lf 57731273498665) (lf 1008913530995081268) (lf 13154877508)) (node (lf 106115557187765) (lf 8389566565) (lf 1144019866925006912) (lf 106115557187765))) (node (node (lf 11074183301) (lf 7449731087) (lf 70926621089857) (lf 990906276358258696)) (node (lf 105014032031887) (lf 1826911) (lf 3514795) (lf 130856648867950)) (node (lf 483379) (lf 909419) (lf 117661167542358) (lf 14765555780)) (node (lf 12953575583) (lf 2089207) (lf 136347495825508) (lf 12953575583))) (node (node (lf 1216014782356905990) (lf 5839167571) (lf 3547567) (lf 1044919785475604494)) (node (lf 11208532131) (lf 9371954918371161129118) (lf 3449251) (lf 1933466)) (node (lf 9002839869819446395028) (lf 110620845065368920025317422) (lf 1135030264486920288) (lf 129757137731664)) (node (lf 1630403) (lf 17114816731) (lf 16577822868) (lf 1630403))) (node (node (lf 14161240211) (lf 134704470204565) (lf 3440943) (lf 140747018862606)) (node (lf 1384489) (lf 1603345245998456930) (lf 963877533244899358) (lf 120960239042640)) (node (lf 3825541145) (lf 2056437) (lf 109962437885992) (lf 1071984269427851368)) (node (lf 8486430125394151096454) (lf 139104664395965) (lf 135805659480174) (lf 8486430125394151096454)))) (node (node (node (lf 1204359) (lf 1925315) (lf 70927023808609) (lf 103365099978760)) (node (lf 101165338640532) (lf 14967070875) (lf 3211601) (lf 1044942875622441028)) (node (lf 16040452263) (lf 66528037642341) (lf 109964250529850) (lf 1802428)) (node (lf 138551351550138) (lf 7852433461) (lf 126457259884646) (lf 138551351550138))) (node (node (lf 1006706695) (lf 14966972615) (lf 141304359002337) (lf 1044956068956667912)) (node (lf 122608365592719) (lf 69825364418591) (lf 3457381) (lf 12617810074)) (node (lf 1532083) (lf 16040943843) (lf 13422911600) (lf 130855037943876)) (node (lf 17114325179) (lf 113643749955258445950943288) (lf 135802974158899) (lf 17114325179))) (node (node (lf 11745353871) (lf 14698586323) (lf 3227913) (lf 129753379094542)) (node (lf 98967322140834) (lf 8657838175) (lf 3219847) (lf 129757271507038)) (node (lf 1515687) (lf 1144045712696983726) (lf 139651063988324) (lf 1933532)) (node (lf 178126521409602) (lf 2072701) (lf 2023578) (lf 178126521409602))) (node (node (lf 954846693886673028) (lf 1098995421161226388) (lf 3408183) (lf 1062977064938569742)) (node (lf 128104447402149) (lf 131407277777123) (lf 1144021518340046878) (lf 15570600040)) (node (lf 12416622745) (lf 2056439) (lf 92366493745192) (lf 12416622745)) (node (lf 110514274869385) (lf 9445872510601273245884) (lf 2023644) (lf 110514274869385)))) (node (node (node (lf 1597579) (lf 5436465223) (lf 70927023611969) (lf 12617580552)) (node (lf 981886983952621706) (lf 123709890978005) (lf 3375445) (lf 120960238911568)) (node (lf 131404458745999) (lf 136904835915977) (lf 1008913531800387648) (lf 15973449838)) (node (lf 4362592303) (lf 16980549845) (lf 1035951067114553440) (lf 4362592303))) (node (node (lf 13356032135) (lf 14966972559) (lf 141304224751841) (lf 1062977064535916552)) (node (lf 999903581552427150) (lf 140202833862871) (lf 3441009) (lf 107764757250116)) (node (lf 1387172460663054386) (lf 16913375466) (lf 139651400097918) (lf 15839313990)) (node (lf 8657575993) (lf 1153058410315284664) (lf 103366106611720) (lf 8657575993))) (node (node (lf 1712271) (lf 1744981) (lf 3244303) (lf 107761669537806)) (node (lf 98967322140804) (lf 141302345474257) (lf 3383707) (lf 1540260)) (node (lf 1564823) (lf 70926084202601) (lf 136352529055856) (lf 130856782774366)) (node (lf 109964384813188) (lf 139105067180221) (lf 140747824169011) (lf 109964384813188))) (node (node (lf 954862087250813060) (lf 122609976631495) (lf 3375425) (lf 15838953620)) (node (lf 15637749925) (lf 9076870068535266394310) (lf 1135014319756378152) (lf 127558114115688)) (node (lf 16711622825) (lf 1859795) (lf 1116985074618597416) (lf 16711622825)) (node (lf 128106595131529) (lf 115457138711704186634616894) (lf 15973376110) (lf 128106595131529)))) (node (node (node (lf 7158066364012550996100) (lf 7449731143) (lf 70926889525345) (lf 107761266884616)) (node (lf 6375596055) (lf 123160135155924) (lf 3490135) (lf 1933460)) (node (lf 1581225) (lf 128108541313192) (lf 1116999922857476160) (lf 130856649195630)) (node (lf 8523341871) (lf 1040503) (lf 9298276029010826690656) (lf 8523341871))) (node (node (lf 7379454317793297612932) (lf 184725470322766) (lf 1157564759124410560) (lf 120956212330510)) (node (lf 532505) (lf 122610245099679) (lf 3506547) (lf 15839232154)) (node (lf 103915996881045) (lf 69826572574823) (lf 117660831318102) (lf 15839395920)) (node (lf 1153027620231151800) (lf 8389615675) (lf 1212467) (lf 1153027620231151800))) (node (node (lf 10134659219) (lf 117112149942421) (lf 3408169) (lf 122055320911886)) (node (lf 15503532199) (lf 15772475619) (lf 109964250251288) (lf 120959433736260)) (node (lf 3825639465) (lf 1657395039200723048) (lf 1144050657881211000) (lf 140753461313646)) (node (lf 12027664488512300269574) (lf 141304224653501) (lf 14765293619) (lf 12027664488512300269574))) (node (node (lf 10671562903) (lf 9076798001593970114710) (lf 3227973) (lf 14765293716)) (node (lf 385059) (lf 9076870067985174806694) (lf 1116999921649516590) (lf 129757271588958)) (node (lf 105016045559963) (lf 8389599349) (lf 9150593972437638709312) (lf 105016045559963)) (node (lf 1044945627757707400) (lf 9445881521099733975230) (lf 990869992474001416) (lf 1044945627757707400))))))
set_option maxRecDepth 524288 in
private def p12142 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b22b3c5670ad2162c18985908ad30c4418a858c8acf15a42b5830f0acd0ad604e82730569209e04e82c4904b00cc0f048238066077a09dc08d027601b2410c03103bd207e3c981c0903b038c17c481b851e025a1d8c005002203521c2c385076120661de83f4902f0a1411a8214902b00ac3de481384360d6411f48118062203e2668359101b1fe4253480b87e6167212ac2550fe51fae3f584c688bf03a422f82e6901300c4226848f0072030411e448584220cd222fc48508bd201e108829e900b0cb419584d184ce1342401c1fb0d061304387477f8efe112a400c7f30fff0e9418e449587ba0cea130c32d0656098412d837a88b7116c24a47fd81ae125202ec05d02911fde3fb81e08ff7128404d47f988de12423fbc3070ef91fd60b7808e8f330a3c05b419b81521e62085c19b02151e063c081d08fe71f2c19a47f180660884023434183ee0d023f7c0990fa602523f6c1090ef11fae0d680988fd3093413647e7813a131a3f2c16f02891f8e12e87ca815b02b4057815c8fc3018404c43cb842a02641e58182899b087c26647d7814e1eda24dc0610fae131a1b1c49b06c51f5e04c80a70fad1f7e12382dd04b20b9c3eec48b09311f6e11280a1008d1f661f1826505451db619480430ed91f5e25082a28fab02643e9c1ad094107be0f7802904c601bc03a807f0fa305bc04847cf805e00e23c7c1e10f1e011a3e2c3950f891f36036839b00dd1f2e196832b06f51f260f0810705d20d423e3c1c504291f160b883b688a30064068407788a20512038c077001201c2148c29106f512ce259848505cd1ece1f183d5050e1ecc1bd41ab835612823e1c1ef0681100e01581d8835f06bc1e48402897f089c08484be8f83082c19a479f849a09ea3c8c32906691e06241847a8eff1ddc023476d846a1dfa25ac4b503a10b9606482e489af0c4401d44d3818e007a268c25f06f5133e01481d8899b0bac0f044c780c20252260c02904c60762177c02f008d0b9617782e4897f00bc02444bb846600d402944af80c201ba256c3c9035e060a255c01900d9129e10b823e89470e843b642ed87361e020e7c3a105d907060e081ce83a307040e84275874609d21d7c39d075d0ec61ce83b087ef0e7c1fb43f5873e0fd20eec1c303b907860e181e083bf070c0ef44a1825e1e7a23ac4c70959116e23a845a840f133c103449f894e127a24dc4a70935122e25d84ae80bb134c02e448989a61342242c4d3095511ce26984728507135c141446f89821212221c4cd0885000e266800288bb13342514363897e0d8a141c4a10505081e245820688871224103414988de052202ec45d00b9000e22180028ef308843bc4341804a075a129c3a50f21067e0cf834081bf0ea406f408584a602123c4c3a70f111e1e021878685830e9c16043bb874a0eea17ec3a905f9025e02180968127010c04940998086026204dc043013507a60e381e883c7071c0f140538082014a1fdc3a707f50616097818488070e9c20143fd874e0ff204ac043012909560e4825487730e941dc43b5874a0ed21d9c3a5076510061d38400828b04b40a242fb87520bea2bbc3a90aed0bfe1d482fe85ef0ea417b477387521dca17cc3a905f107960e381e485cb072c17241d3838a074a0ecc1c503b1075e0e281d6819704c40654279875609e213fc3ab04fd09ee1d5827a851307141444795838a1e523dfc257053d12d623e844c851300ac13081d8850f0a2414344a5894a12d23dec1c50402075a3ddc3f306911ee611c811506a1114601380d081af11d422840cf81ae002c06747b781460572143c28706f51ed60fd831e83ab07140ea47b3839208523d8c1c50056075a3ccc0430f311ebe142829e8f5b0f1c1ff47ab86f61e8c0e582148f53004406847a784c2096c3d147a580fe16a20c1c12f03051e8e198832f06f51e8609e815c87f30fe41a9479f8786060a3cec1cb06f509f61d5827c8f37010c03087868f33018414780948f2f0eac1d382c28f2b00a413181d48edb036c3b64085810a09ea3c6c3a7035e1e321ffc3a707fd0d061de839f08120d041fa44538072114c266844a8f2711f424743b7874a0eda138c3a504e1113e260844e8ef70e943bd479182f21dea0bec12702f9135626b84d488fb133c23e4271863609c23c7c4850982115a06fc0df05f51e2e1d281770f1504de092813688f30e9c1e083fa816b04b40c6816d07320512058c0b102ae02d2223c44708f112f61d2839502e20ed2224c449097a0d8a235c4d308d51e361e483fe88c3131c23044b189ae12c23c5c391076912e625d84b8828704b40a14147825a051a24ec4d709391e261e083fc81cb031c0724787851602521f7c12f03060dbc0ae43ed87de0d9c1f6447f8752038417082f888e3160c2ce84270b41119e260847e877705d41dd410b8216052423384c708e1079e0e381e684e305dc1dd426b84d60dac138478586ce0dd413447838102024217ec0df05f91e06035826e8583021c16081b304f60dd41ff446582da06fa222c44508c9118e26784628eff0a3c10a477d806200ea3bdc391076d120e26684828ef300cc0244777899a114a13ac24704e91dd61c687708b5305cc048457781c60bfa2bac5770b520c442ba457786060c1c2bb477381be0be23b8c30305ba0b9a3b7c0fb01e205723b6c2dd05d9) (ReplayFast.packedGroup 6 0x3dc37840fd81fa16fc3bf86ea81fb1dfc37840bd85a61eba055c48504a9006602d864b00321c4c05585bf0e9902ae32a804b8efe1c0200cc0190e2a012c38740a580c2121419d87d5098d012e00886af00431e6c22881ad09420cea00cc01901fa1dfc37285bf043a03f43bf80210d66011c23d84670eee124441482d1017a012c08387cf0ea5011e03081c104ae121419d8099005b062c03a401981fa00643bf86e8803303f400c877f0df1006610e80fd004200b41aa86f1027e033442085e300321b1c3aa85f302761e6c05280aa805b03f4010848f091a11f43bb81c104ae1dfc2b486b500c21e6c2288075013a05fc0c580470fe202dc15282bb05721b8c01681f303c9195607a87008c97016c32586550c9a193e07a877e815702ac0ae464b8ca203f4327877f0c95193e07e877f0c9d191e09f86470cd2064e2ea879b07d21e940c947fd817a114e06084528c9716fc32547f78efe039c2b5421b86e209a2098c35b0435044e0d48352821f043c08940cd825a04c4066411382260572222c44501211f9e0e082570fc9174e09f85d28fcb009c09f84b28fc3215c1db83208fa71e6c22887d310a51e1e00487868f9f06f409047b7843a12342488777089e0bbc05c87ce8f530a5410a434987e60d22229c02f08a51e860c580988017006400580748f170a1441147838732033a3b9c47d10b1179614582a08bab04fc2ea405f80be1792221c1a303121282192c1cb0192007a140c3250502110a3b1c48310a91c660d484008b87009c2e145e580c202ca2efc08500ea01bc0b787828bb30bc40f44363848e0d8c41844b380ea006406a41cf85ba12cc0e7413d8ff20d52046c08d027915a6010808b00be01ba07cc0f901da057209ec13d0ad1175e04380b2822f045c25d45c380821e6c03080750146029c3d044738466170a032c07f00ca1e1a0a4c4730291175603085688ba705ec0c841238516048a228c28b0fc1002600484508b9704b409880d48b9303cc09e80ce80cf16b404c80670f95170e1d483ab006a07a22dec6bb0e32066c34245b5843e20821fcc0310fed08de11b811506520fe22d9c03109990136079804c8b6304b409781908b5b04cc0978098888b020c03f856887bf0b34168876285230184013813f00e904e61498290824701043fe879a801f111400785bc815f080c0f3404d8272033a007c0af009a121419d83350416217c029800f0b6102be2e1804d8b6602bc2f2804d0676033c1ee8848809b1f943c88057015e17943d4804d00a216cc07980eb01ce0cec19a83dd06561dcc2e48123014e028c2e8815d03d216b2057c04f0b660cec412833b07be0fa43d4879100ae013402885b30fca03cc075811f0f1616d40d980ae8b6b039c19d83df07d2048c2da85d1066a07a419582f8815f029c05785d50b96175c2e982d905a20fcc23845d18756021c0ae45b5824617442d687b68b67177c2ec45b1812a17222d7c3a90ffd16b62d685b10b6616bc2da835b06891ea63f3883f01ee121419d80cf0bca0f7419a820b1092217c3d4805290bf044425080970b912126027812102da212241fc5d90fcf1f9c2ef80f706762096067818d0241177e2df85de8fcf013c2e1c335042216fc2e884c70b851eee11187ba807f00fc25347e580aa11142de477f827e033a0f7c1ef0f2917d623c87e487a30e1c1e84225844a1dfa09dc0210275178e011883e8947088441242f584620bd21c2c16107090cbe18384a285cb0cbc172408587560212222c5e3088a16fe1f4833a888b0cd419485f5044e084419181270252042408285d1088a116402587e70b7d216e01f823e80ef01dc0674793838e085201fc79303a1004607e8023019e1e4406880c701920cec1ee885b002200fa42dc1f305fe1f1418e403f90b600fa42ec07f016d216e1298320908b008c4224841804e210242cc7bf0381215e16b824490ab085c41e485385160a8a18fc2ff063d05e60bc83b686ab08641aa47a189a61e82428c4c7035a0f2a3cec1c90f391ef601487bc909f07d40eb4355859a08f21a7c35504160d3a426c0610125134e0e3803709a51f96200878d0352063a1c0c39b00d61f920b4c381062605a41d74439871604da1dfc43902ea1dea0bec3bf02f906c60d8840087ef0ef41fb484b80861b221a4c22706910ee61ca83b89093069c0df484782e205121dcc17107711f2611087c8908b03d4068484387d20cda216c1c7039220aa077c42d0ef5039607782f301c90f9e1f3837a8ffb029c03083ca868b00c43fe84a6856700d424982b3094a08141a24349869201223d4c0050f510d2622c84a506911ff63fe803a908304fc066483f81da0d2e06380cc856708cc249848d094a117415982b1013a09cc02981e9020e0ba41a54809842e2022413c203045207fa3bfc0a10efd1fde247848d092211f4241844f0fee0742411c2211045086e10d823e8f9300cc3bb84830f920122411c4830eee00cc411804704e6209a41ec03103c120ee043827a83ab07ac0ea483987be0cea03ec07d04e920de0188038906b087c0ef4833807a0242418c24704b120be0c1809888a7114c177482d806a08cc0f2417382e606fa415c08104f920a610e823c903f0af40d984008eff00bc3bf803a85eb0bd40f44591843a012a2c6c21d047d162e40f823e8ad700bc01d4569804e)) (q (ReplayFast.packedGroup 6 0x5043fa406982de02440f8816f028a01dc034845102860e0435e816f012603d41904093876e0efc21e82a480d305bc0a2807700d2060c0b9406982de06ec0a2806900ee024402a809283e30c041dc81f08127024c35d41f1823e05bc41985668307069c42686ba807b00f42d4409383e2024a03bc16f034601dc2558142825b0c142ba85a7061e169203bc16f0346060c1b3836f07de05bc096814f00ed12ae1b3818287df031c1f7405f80be07ba1e2c49505b50b8e01984cd06b212aa078c28501e10a861e283fa81630a141ee82a081071e340d980b1016e1eb40418098852b0ddc1b9829481970074065837706e60b8c3d444d786ee0da413444b980fe0af4059430f861615c2186c1c709710c16187830d0ade0c142b9430d86260c342d1430f862a0c24187856c897308a410a43198632037a259c4b909b5116e019845a89571fe42c6449785a608ac122445b86aa116c3ed44678616129a1e5c0610fd50de602183ca8567088c159436d889e119c26b81d0869701843f5808a85c30154321420b84160cca0eac2630052075216fc1f50f290a7e3e2806c85270a2c14f426b85260b7a016c02d10a5079612681e4849f1e9c24b421b85a60a141f482a081c3038417082fa805b0184016845081f3015400c408d87261fa2045c26b00c2023410d836d0046093c035808b02ba03e41a5424f84d601843c287cd0baa09a4127882e84370d9410d436d86f20db413444a1894212ac2bf84150b4112ae209842b0b1112862138425081a160a06ac027027e035224cc75305961cf224bc1c5102d11ee01580d088a708743db8453105111361c983b687cf203442a43cd8352068c1e641e7806a08cc0f343e381ee033a0a9c02b0b9504be09785cc826708ec02d412f82a2054c097813301261e642d640cd81ea03321efc1ed03a50f661f485b08657173418f85ec81370a3c04d431f851616b215dc06f02de01d2079c7f307c60cea075c035046611cc07580f305750b7e030818101310aee05682ee843f00a40fec1ed03ad07ce3cf82a281cf0b7c17c408981ce02241f38055098218a2073c1f301ce02241f3805503fa188431788130c26123c23d861883fb015407380890c4d07ce1f3808901ce07cc02a861283e703dc01381db067a0154195863081cf022402a80e7089a1852073c3e7004e076c02a831f03fa0aec044833d01ce07cc31182eb06b2163a0f9c3e70112015410f85bf0b6e16e40f98608843f087c1ec823f091e11ec30d431f80aa0cf40ed83e701120c7c1ef844d8b7e183a1efc02701ee0cae19a832b01a2031c17f87b4863f015431542bb81120aea073c2fd08fe0342044c3e7011200a40ed805501ce13040ec81d70bda17bc12f804b1005039e073874e827b16bc3e540e7811213041f34089811204f407388110e55039e1f3813d0e5a039c14185bf0dbd039e09e872d027a0f9c02a86d303b60cf401380f7063e0cd2044c13d07ce015407380890db61c342ee85db0052076412f804a8113076c38682830f7a1c8c2d9848701ae022212ac40304be099c3f940e7827a0f9c3a384c10e49022609f802700621df401c80e7011212ac420413d827a0f9c19e844d0902125c2df86b3033620e437a85f505b20f7c12a86fc892f0c9c2408811043e070c404847d040e07040e88249071a1ad412c819b09321bfc245835505ce123416e87628903202423dc47d0fcd113609e83e7089a1b9c1f3813d089a16fc374444d80621f9c24080d70076039c3bf428381ee1dfa09ec70d10220c9c10f81c3101211f410381c103a20e341248259092e126424582e706c20b74141813d10a90c7e06888030656031c18f43e787ce1a6434b84458b7e1c321f3c05507ce1114408869c87cf0f9c33e44458c0e18142df860087cf1a7c07b8009019e0cec24280b50242013c04a86710b7e19d21ecc3590c6d0bbe08d80528577015431242b980aa1842066c023019909561ad880a844b0fa42f2421387b20f9a0f9c28b0f361f4c22887d9035a097425087cb066d07c63cc809881e303c4169847b10b1019e033869e829f03cc075815c80cf1bc403380f50efe1c52033c6f10cc61c54033813f004e18c43fb844d08fa070412b84b280cf04fc3f3877f0902039c07980d70ad618343cd84450ba9006600c80670d3904ee2df86788157085c11e4067829e04ec00c833b0f22019c33c80f70f0602aa033c335067612141f2867f01ee033c2d7818b00ce19d20a7c13b003216fc19d879107c619e4055c0f7019e02d40a28121029e02aa0c9c0cf001212143d0413b80321a7a07ec8270f2607fa078c22b05a61e2a055c14d0231012e19d83e50fe5011e10882a28033011c02580190d7a008438d40198096006402386d7004e03dc19d8335001217243c887c1090a03442d787830426083c19580c701561aec428806681570f743f0877b03e20bfc18e404b8e2a011e00c80590156012c07880fd004e04fc023848101ae1fdc30581930c5d011e02385bf0d9503f62df86f681e3012c05586470c99012e05580190c6e19bc02580e7044a15ac3b4844d08fa1b443b281c105160b4c3df40ab81fa039c07b80f101f604ec0f986110b7e15ac226844b08fa1ddc0e082570f22121419d83e50d6601842d68099098e05fc04e85d105de02ac11385fa83e703dc324413b81fa) (ReplayFast.packedGroup 6 0xe0428b851f084a147204cc09907b5042e0858413081a1512085c36d0a8503f60e281c90281039624e827481c7103421285488027072c0e3801305ed038637786f305d61b82063c4b1067e0cba00dc4831079004e107800d002e004c104801b038e038c070834c817708340e48209038e09e413e8087058d02e6155854081270c0402984050396071c2bb833d01260fd204cc2c907d500de01b80e4810709441524053879e014a037c223050101b60e581c70631014e1b880530752014c05d812506e201b415b80c7073a106429f806f0a1204dc2888099024e03f4270816b00f602e4275881f057a0cf40418045022a047c1e284f501b2042a07ec20d02e60a8c362406f818e0584037843908d613141c28301041e08340e28017038e03f402c81f8818f0dc402980c680df014c0378371018f049403680bb023a0f141e681a9079202640c2406f86e21064298406d8abe10642ad4053817605d41d281250396071c02983ab037e05440aa81a902261e743e282ff06fa14dc138806c80a701bc05d8175024a083c104805307fe09c418b87c5076e0df41b3806d03520fdc0fb406d8ab613e42aa854f0a1a057c0a24053824a14dc1d2832b060a014c02b80670349014e1d2832b060a031c05d806f00da08340098209023a016c02982bd05460b62063c1a500e70154033406f86e20e5405d817506e204940b6832b03520e94107820d039208240e3806f077620ac1db831706ce031c1fe82c506a201fc087406f817605d42268371003a003400d8073026a12f418d806f01a2051a09ac507083e1422039c135017605d41b8812502da0e940d481bf06560c14106800d00360a7403986a4817702ec1b881710a2e107c28e4171883602ec0c38503071614541ff827106020c5c27885190a36057c0b841878f8a106a0b6c55b083e152209bc16d0346061c0df4125824a0dc41f8813707a105ce0e281c905d904de20684090ab904961b8801d001a05cc03681370f8a091c285838f0776049429a424786e201b409b8389081205cc00e800d077614c4092c271062e034c09241378a76102429c412587e20824107834d06e204942ac8553067e1bca092c39f08120ef4284854b09ea1544092815f05ba09bc216853f048e1124234813684df095c006801b00e619f20b9c0bb06e21484204851c817706d41b8838701760dc42a683c300da14ec1c6853507fe09c4180831709ee154c0b1817181b609ba036c1c5001a072400d8173072611340b8806c84df0b7422f40bb86e21074137829f017602fc27140bb86e20a7c1cb8399013210741f780bb09d90a7e006801b053e05cc3e28074853f003400d829e87df06cc25c426f84de0fba1ffc1c5038e090c0fc426f84de1a6a1f7c371036a0e1a1f5c40707fd0f6e203851684df08340e281c905460e4c13743c38786156421585468787108421185428133083400d809907de02521ccc3db083a10442b0418b87320f0c0c583ea88370e1c1b84407880e10ac20a85488703106c1c08542883710ac2148556880f156c20b854287ff148c209851c856f07240e382b687a3155c2ad84070ab10db62078556834b0db41e8418d831a1192089c20f0412069408943f7823a0d421f7c2bd0f190f460e2872c80db01b4137439787a21574214854682830e5c0a043db8abe102c2ae43d783661e221e8c41d0846151215bc2b704f10f061d383c10f390f360808512878b13f427f84190a010eae107820d02ea0f340df4387870e15642ab841d0a390ea61d485450a8e10642a143a987521564212855c8753107c20d8556872b14a429a841f0a610e1e1c385210832147a1c3c427084215721c0c4270a890dc61b6875c86df085c1fc823e86db083c19a4305841e0c121b0c30103fd0d4e084859086270e1c189816909921314245848905ce0d841e8434780ae02220a2c137028a1dc217dc4210371065e0cb81b881c70d34071835281c3038417d81cb003d0c3e168835d0481099612e82650f55011e1f488430376011a06ac805099d02461eb83e50806097c04880d4860f16642cd841d0af9078e1d583a903c50a1e143825b0f461f1a016c02904c600b2182c2bf066d0b561e983db0f390afe1eb83e50f390a9615f883a8537069c05b428f851e0252113c05700cd03b625f8459094a115c01783270212089c076836d068d09b6145879b079602da134c7150e1e0cec34186b904230a2c03087ee84071c3c101870709821a0a101c7150d06080c328870f0422066c35c421184761c441aa86b9091e0a2c1e2877284071ae4341870f0f36027422941f788660ff20f8c27703d106ee10887d90fc502c616a80b0834312d42b5418983ee1ec20c1c203105905e60d1843b031206fa0b9c39302f101de15781a100ee0fdc24f84dc82df0e544234147872a05c40a34145891611b20a1c2a108f20cda0a0c29b04d103b625f845508ae11f422780ed03a102be01a8233015d03b6183856a808f011c42140c783520ffa047c37104d901ae01180ec807b01ac063803d0d4a04fc37c406b807a0634047806b0fa201641518285037a0b6a076c0ed00d1023e01e818d054a01ae0b7806b011d031e01e818d0675024e259835e812303241bd407d89321d2a034c0c701a100f601e806880ef0abc03e406980d201dc1ca81f1023e0c84377407780d2))) (q (q (ReplayFast.packedGroup 6 0xc9200bc00b04761e4406980890bfd004e00586028007000c3fe823c800700c410b81c3091e123424887770906007422787790fe202e4410803b0072036403c819d02ce040c07f82070006092c02e400f801e080c00b400f801e004c396400f8b7e003a009c0171012005c03d80210e2a005c23e81d103820e34018800f042e070c24283350ee60c8c1648207002609243ba87dd04b1008600b80230042030c00785bf00ce1f9c11d80890d59008600b8021004711f44044021801e16fc0338017042e070412b802101560b2440387b905d220f424380d700d5008603680178046005c0228067002e0114007800b0b7e006417187910c39005e00b801b801618aa00bc00f001616fc3c8861d068e17f2007c03f00de1c9c0228067008a085c007802100320fe400b877d0342112c181801a802f005c188878080df00fc0198045001618840338019101e18cc03f835d0c6a20e430c403f8e4e030c01f806f0e3a1204352406f807e01ec037801906ba19b441c865280df030c404847d0382095c03680ab06aa0b442de87e510721aa2036c21709220fe422780bb00d7030441b403f8016030c2ff803f091e11f40e082570c321f94302403f801618c4055823b01120b3416880d50c65008e005861e804300c410b81c3047e162c01f83e706de12341c683a100ee0b74241806d00de20d2005c0c30046062402a802100161d6417186628047042c010c02300d616fc06180110982002c01080f90e150086171802105c101ae061802300d60c041a0828301f21c22035c0c300aa03d4011800b019e04fc32982e30e35008e0ed80c300160cf4011805500d60cac11d80b50192037c2dd82e30b89032631d82e30d1d02d602a85bf01f20b8c31c406b80160cf406181db0046015434e82e30c7d008e02a80f500460f8c19d80d100d61e0c05a80c902420bfc08c831d029a05bc41c83b68017030c02a80ef00ce043c089872d01ea098c0058714822703d43bf871c821f03bc34f410b80aa0406033872c81df1e4407781010b7e0cec10886c0820303bc07ec7910b7e1a1a077c7910d4e1c7c32780c281d309ac26882908123100c133825f0f960242005c841027e002a071c04101c5039612d840281bf009440a40c7865a037a061c0c70186204437886eb0de60ca44218202818f031c07286f101860b8c37986ed001a1ac2072c45b018d035631a82370c59034e069866a8187085c11d80c300320354018807b0112202405d847d05a203040e081d106be00e425b844b08ea120c3ba883c81ab030c15c801881870cac36e80c30bc219fc37c80d50669038e11c81d704020a24172828703b1036e11a80da81bf0a34040405b808a016a06dc28d0662020203bc217068a036c03b40d380aa18ca063c2b90c9101b603683448187130433e40bb8062085c0558013091e123423e8483038207440ef838d0fbd02e61d083a303b9026603083cb0125009601280f50806096c130833907aa014a048c09106710036006876c812700341bc4081801a085200fc00d003d01fe19484a7091a1f043e44051801a048c028879a80f7085c42d858b094e0dbc1f3834505ba0e3424880db089e117c0b3883680df01bc1b1407790b6162c1c681ce80db085c253885b0b160f9c2468491071a0b7406d8483089e0b9c0e785b5106e12a403d80e480a7034406780c907360dea01ec00d00c200a400f401d825204ac001401788ce128a006c00d0349004e10b80ab0ff20782006c00d00ee004c1078337044d004e04082270102004c121800c802700f400e83a7041e072c00b820906561ecc15f8012807b00741d3806c803b014c1e9801d065601fa00ec0810412014c106803d01760b0c19582d502b617c400e8057053502060068077838a071c0fc8301001a03e403b405386e2014c1df809880ff0e941c8879c80ef071c0e281fa80db0cac16a40538216157c071855a807b043c2208370803b00742a480b909dd007600e84e90552139a00ec2ad055e14f2009c20f066a0fb2006c00d0a52004c06185148027004c08e84fb08860072009c5350026047427d8053037a0404256850e8027003429b85290176149c154820d04120b0c10783330ea90036298800d002614cc0498537081a0dc4036816502d6058428a84df0a0a10ec0b9803d0a6a1494040807f0a4e01dc272406d80da14cc2988537081a0dc406381b5087e03f42658447033210340dc40938a6200340098533018e024c202842f086a14d428a837f02ca0ebc26584470236065c27d40c78396071c180830901be14b2049c371084e01b608f85148027004c29b843100a603bc29a4013801a05dc0098535086e1dea009c209041e003403683f1069a14c4296833f079e0ccc3ad400d8a6213cc0068533018e14d40298405087a10c428a853702c6066404980130a5a0cfc18580db1032136423080e88127003429980c70a6a014c21e8515086214dc0cc83bd09e614c40b1840505f611dc26a819f07ea13ec19f80930a59031e00685330a6210dc1b880ef0a6e105428a8175023a05e427d801d8202143a006c4f30a62007400683ad062a0c8429581130a6a031c1b88427081a145429b81a9031a034c37740c78a62101421781690a6e004c26180c70a59044e295853108320c4a07ec3af070603f429240ef87220f040a580ee821f) (ReplayFast.packedGroup 6 0x4241a98049013a00043cd86b7020a0fa42e9400986b2008c001800501ea00744228495001203142c6848f0926123423184a50eee1a44193810906a6004c082809d0d1a05ec04d8672802b1e4401040038dd6008c11d8003004a005416d8269044a1ac200ac22f00460cec1f4867d002a1aba012c4950045000e00186e08047008c03980048047007439640218e5e0076001802109820014011801d0042009c2f58024804f007433d4023803a1cda010c07f003b1f0c002401b8516010c03080270796134c15d84af00ca0572002c269000a006c2df862a802b0a2c04c4005803600142df8202800b001400e8003002a1cec1aa848f08fa1a4c38a87e70dc500561958005003604cc00e801500420d5424787150d3e11f43f386f0804304cc00d800506561aac3b486ff039a08ec010811509761b3c03580a304ba00c2010c6ff0ed6204c247847d0fce1c4200ac4730e2a005433b868101ee01343c387d7021a00da00ac7550e2a11cc01082830046005438140238d8e0a2c3cd83cb01461dbc382804f0f9d008601a811500de0bc425d807b010e020c1a7805105820f840f9401d8d3e04cc0cd86c68037003c099800506561d3c3a8807f003600740118021091e11f4015802d0fce20e435180150d5100b6052868480571aec3f3867480471b6437a8839002a1bf2010c81306aa1d8200ec01b039a08ec057847f0dd603ac00480d1004e19d4054828e8037007411d81cd00361d4c41c870e803b1bac36280890152206c25d81ab0675004e1938012801f1e443a74005801e00143c8872c801f001400187910e6e0cac00281330f22045425d802108e6008c00e800f0d3d008e36686bf0cee11cc01a802904c6017c0f785df007e069c03182f50426063a010c47300821e443a7824f08061bc2007c263051600b424d4005800a09a439685bf0e4d0016002807f001e08ec01080030b7e1b52007c0030e6d0016099832b000a003c2608041046611cc01182610f8e0a641994023880604ea007c4c10d3d002e13b80f2800b11cc1958023007a012c007802b000a19d4342800b009a029c05187d7029e01a2007c67f000b001400786ba80971b3400ec6a50e3a007437c402388e608cc01a80410dd603ac01e874f0056031c011403d846600d40f6821f105a023404782ee8047100c23d805308fe07c200fc26305250056098835b0029004e08487ba801f00d401e80610466087c23f81e9001e028c13d825f099d003e25d8111001d002e119803508e612ec0258377103a07a41bb836b010a008a002c029046600d42398041000a01b402e8091001602cc0aa8013003e021404581e8812308cc01a8473008212ec0868013003e018c025405d80ba1214263405d814608cc01a819b007a017441681e903da11fa047c1ed105a021c0f382f308e60f7c046824d01f602b413d400b82b2021c0f482f901ce002a046c1ed07be0234190408b85f2039c14a87c680bb00a42ef825f04f500160f683df03fa087c02e80050f8207940254089867603dc0c94017827e0a4400b808b09ae04e40bf83e50321005e09f801680ff000c39a407d80061ce203dc239006a0bc425d81e9069e06cc2eb407985161e6c1e5885d0ba901be11885d880bb0d94047403b86560a2407287f2807310142ce871908f201bc01c401b80ba1c442df805d0e860174388805d080a01f416c87910eae0d6c03f83f10d46006c08f811d0af20d0c2cb86f5050611fc420401b880a15f401d801b017e094c2b1405d80ba111402e870d080a0b64167805d0f2201ec03c807f880a050c2ce407b80ba01ec1ab86e70d2e0a0c3a2407b8f221d2203cc3f30e9101de15083fb078e020200ac233006a0fcc10c82cb091a0054159845d020e0ba425d82b503d1017602e80758b7e09a202ec2cb080a1e4416c807707e60d6c2ce8075080206bc38c83fb08f206c40ab8155032a06cc2bd803906ea0dcc2cd85790aca049c037805d097609fc17f81b7013e16542cb817d074603740a4405d86020b2c1ad83f30b3a06cc2b283c7012e006402e40778f2201dc399821905960904247871f0d4e11f43f386fa80ef1e4438f835d0f221d9c35382830df50056119803506b60b2c11183f30926123415984a508ba0ba43dd81e9040a005203ac59d0e3215f200dc4a1003601d421484170b5501d600d84a10b0e103c2c2406f88020fec0a68367076900960668024808f0f64023406d82a6024201ec043007901ae23985c280bb0284322403f835a045a01dc59d0b36102c2be4039860e00e42cf84270b0100e6210841f083215fa018c27b0305008e09c8094803712842388599082215f200bc061004e0d2c03a401584e60ac2009c0150195003e19d84850ff5002e14a80808007085c0098003001e002c260874f0016003c26087910035002e00580170d5a0d1c320400b8186003c00b800b0476076c010801b8ea20d1c32e4017801e002c0618791065600ac11d81db0d4a19042e380e28027076c11d80c30016003c01180170036004c195800f0016030c11d81db0fda115c23780308037006c00586328063128c17486310f62100c100825f04ce03dc400401b8f22006a00ec0430039005e007800b018608ec0ed8017004718ac010c2890656205407280f7027a0cd200bc00b002e18c200ec061065600ac09f80e90762)) (q (ReplayFast.packedGroup 5 0x1962012c0010c91007e000863c803b0004332401b8002195a00bc0010cc1004e0008012802b000432f40118002198a007c3dd04150036000866680130cf415382cf0021000e32e8001802a016c001869b0002003400180090bda17bc36280350dd60954393400d802a18a4001c015000600ac000c045020200543a7800300020b4c34f801f0d8d0026004800f001a1a7c260874e801b002400a8003001a0074004c01500361ce442585f90d4217dc00180170eb61d4400481bb0179006e00d86a1004a133c350801b004a098c3a8401b802e005400180f10ea1005602c801b002a03d43bf8268804b003c3974003800618a431585bf0c2d000e0018755004a009c0018001005200bc39682df03aa1d6439b82eb005900be3a78003804e00a4017803300161304001403380521b741418706805f00dc0138025005e00cc01b8027092a1c9a01bc025006e0054376833d007a07ac07086e1005b0284016403d804e00a43ca86eb006f054c0138029098217bc12a40298d121a6c34f85c1007619f2013c0270d8a00a40138025006b03b43a686eb01121c3a014c74f004f009c34185bf0d3d009e1348027008e00a2013c04502b609b42e74025804a1c5c01286c9004a1d44350804500f21bca00bc027002d00ce39587290e6204241938357069100c60008075000500963c8874f0f221b1c0228791004e0cac012869e8057086c13440278f220002007c00f003b1b1401586c70b9e011c35c400f803a00ac022800f008608b4013828b0652020200ec01d0f2200a2016c22100661e3a015c7910d3d00a60228066804f08b4145831f004a009c1698796804b08b4021828b00c21e6c22883cb012602dc0c0885d02b60994012807110a60b5c0c5402785a608b402180db004b0a2c02182650525002e014884e800b002c002402380b207fa003c1eb0452078c0e981d704c20a5c003830c8043090c2c94005800a0b12000c0010e7d007600087208037000434a401780021d0200ac0010dc9004e000865a80230fcc01c4009845e0a14040400587ae0b0a001c73d0003000400280550cba0014011805500020cec1f486508003000401187910ea2004400480130002000c022802306561e4400c8015091e11f40e087e704ae179c00d86c0802b000410e80230f220c3c24a875e8027000407e80228023008c3c8800100f9002601180150003011400083010032000c00280230002004400440018002011400c80230006001407a8791108a033c23f83b90259000600180010013008c195801d000a1b0c34585e9002e1c22000c01d0e560d64004858d0046000c10e801d091e12342318777064e) (q (ReplayFast.packedGroup 3 0x22000c0030026003c002800103b6073401140058002076c0088013000e005c002801d001a0bac1ab858f05fa0bdc1b483b30acd003e001801f0982006a000c001003a00163c880108003000c19e80110002004c02c8004800f0b5c0078244800b0014195800700510016002800986020082002c01d000a005400b8229092a003416783f306ae00e400482430a5e01da002c0030022004c169828504561e5c002803b00490016009849700320d84009822b05a60a143cb8011025e02c4002833a8033004c00182d30456091400c8027002d008600c801a80130fcc0108008805308a40f58244804f07d400d40018002) (ReplayFast.packedGroup 0 0x402b80308003004c000801f0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12142 : (runProg 6 (evenMask 217) (s12142,get4 s12142 0) p12142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h114 h120 h134
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u14 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u22 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u13 := (R u16 (R u14 (R u6 Z673 6) 14) 16)
  have u10 := (R u16 (R u14 (R u6 Z682 6) 14) 16)
  have u30 := (R u16 (R u14 (R u6 Z685 6) 14) 16)
  have u46 := (R u16 (R u14 (R u6 Z686 6) 14) 16)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u22 (R u21 (R u6 Z1101 6) 21) 22)
  have u54 := (R u22 (R u21 (R u6 Z1105 6) 21) 22)
  have good : Claims4 f s12142 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z1869 u108 108),Z3262,(R (R Z6753 u10 10) u30 30)⟩,⟨(R u91 Z548 91),(R u37 Z2290 37),Z3641,(R (R (R Z7212 u10 10) u18 18) u54 54)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z2647,Z4416,(R (R Z7561 u18 18) u54 54)⟩,⟨Z1483,(R u57 Z2948 57),Z5736,Z1483⟩⟩,⟨⟨(R u65 Z63 65),(R u37 Z1971 37),Z3279,(R Z6842 u46 46)⟩,⟨(R u16 Z733 16),(R (R Z2379 u78 78) u102 102),Z3733,(R (R (R Z7276 u10 10) u44 44) u108 108)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R Z2699 u114 114) u120 120),Z4548,(R (R Z7741 u44 44) u108 108)⟩,⟨(R u27 Z1572 27),(R u57 (R u27 Z3014 27) 57),Z5851,(R u27 Z1572 27)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z2035 u8 8) u38 38),(R Z3315 u120 120),(R (R Z7050 u10 10) u54 54)⟩,⟨(R u16 (R u14 Z790 14) 16),Z2427,Z3854,(R (R Z7351 u13 13) u30 30)⟩,⟨Z1353,Z2815,Z4648,(R (R Z7801 u44 44) u108 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3132 121),(R (R (R Z6208 u10 10) u44 44) u108 108),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z437 65),Z2160,Z3510,(R (R Z7154 u44 44) u108 108)⟩,⟨(R u91 Z977 91),(R u121 Z2529 121),(R Z4108 u120 120),(R (R (R Z7532 u18 18) u44 44) u108 108)⟩,⟨(R u27 Z1398 27),(R u57 Z2923 57),Z4732,(R Z7833 u46 46)⟩,⟨(R Z1788 u36 36),Z3200,(R (R Z6380 u18 18) u46 46),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z1894 101),Z3266,(R (R Z6768 u13 13) u30 30)⟩,⟨Z565,(R u101 Z2310 101),Z3661,(R (R (R Z7250 u10 10) u44 44) u108 108)⟩,⟨(R u21 Z1164 21),Z2652,(R Z4456 u120 120),(R (R Z7691 u30 30) u46 46)⟩,⟨Z1530,(R u57 Z2952 57),Z5751,Z1530⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1985 101),Z3283,(R (R (R Z6863 u44 44) u46 46) u108 108)⟩,⟨Z765,Z2388,Z3775,(R (R Z7282 u10 10) u46 46)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u101 Z2729 101),(R Z4564 u36 36),(R (R Z7749 u44 44) u108 108)⟩,⟨(R u91 Z1586 91),(R u121 (R u91 Z3040 91) 121),(R Z5863 u120 120),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u57 Z2070 57),Z3341,(R (R (R Z7088 u18 18) u44 44) u108 108)⟩,⟨(R u65 Z866 65),Z2435,Z3862,(R (R (R Z7381 u13 13) u44 44) u108 108)⟩,⟨(R u27 Z1377 27),Z2830,Z4672,(R Z7806 u46 46)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),(R (R Z6249 u13 13) u30 30),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z488,(R Z2164 u108 108),Z3563,(R Z7159 u46 46)⟩,⟨(R (R Z1011 u18 18) u24 24),Z2594,Z4228,(R (R Z7543 u18 18) u54 54)⟩,⟨(R u27 Z1403 27),(R u121 Z2932 121),(R (R Z5378 u36 36) u120 120),(R Z7843 u54 54)⟩,⟨Z1817,Z3204,(R Z6548 u46 46),Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1901 101),Z3271,(R (R (R Z6799 u18 18) u44 44) u108 108)⟩,⟨(R (R Z616 u80 80) u108 108),(R u101 Z2320 101),Z3691,(R Z7256 u10 10)⟩,⟨(R u88 Z1182 88),Z2660,(R Z4500 u120 120),(R (R (R Z7713 u30 30) u44 44) u108 108)⟩,⟨(R (R Z1551 u78 78) u86 86),(R u121 Z2973 121),(R (R Z5783 u36 36) u120 120),(R (R Z1551 u78 78) u86 86)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1996 101),Z3296,(R (R Z6871 u46 46) u54 54)⟩,⟨(R Z772 u80 80),Z2403,Z3784,(R (R (R (R Z7313 u13 13) u18 18) u44 44) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u101 Z2740 101),(R (R Z4576 u36 36) u120 120),(R (R Z7753 u44 44) u108 108)⟩,⟨(R u91 Z1597 91),(R Z3076 u44 44),Z5922,(R u91 Z1597 91)⟩⟩,⟨⟨(R u72 Z335 72),(R u121 Z2102 121),Z3359,(R (R (R Z7121 u30 30) u44 44) u108 108)⟩,⟨(R (R Z932 u86 86) u114 114),(R u16 Z2455 16),Z3874,(R (R Z7392 u13 13) u54 54)⟩,⟨(R u91 Z1383 91),(R Z2855 u120 120),(R Z4696 u120 120),(R (R (R Z7821 u44 44) u46 46) u108 108)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z3180 u30 30) u54 54),(R (R Z6269 u13 13) u46 46),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩⟩,⟨⟨(R Z508 u78 78),(R Z2169 u108 108),Z3575,(R (R (R Z7177 u10 10) u13 13) u30 30)⟩,⟨(R u88 Z1022 88),Z2626,Z4272,(R (R (R (R Z7549 u18 18) u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1424 91),(R u121 Z2937 121),(R Z5405 u114 114),(R u91 Z1424 91)⟩,⟨Z1850,Z3211,(R (R Z6636 u44 44) u108 108),Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1960 37),Z3275,(R (R Z6833 u30 30) u46 46)⟩,⟨(R Z669 u78 78),Z2361,Z3712,(R (R Z7269 u10 10) u54 54)⟩,⟨(R Z1200 u85 85),Z2682,(R Z4532 u114 114),(R (R Z7718 u30 30) u46 46)⟩,⟨(R u27 Z1560 27),(R u121 Z2979 121),(R Z5847 u120 120),(R u27 Z1560 27)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R u101 Z2000 101),Z3303,(R (R Z7042 u10 10) u30 30)⟩,⟨(R u16 (R u14 Z778 14) 16),Z2415,Z3829,(R (R (R (R Z7346 u13 13) u30 30) u44 44) u108 108)⟩,⟨Z1344,(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z4608 u120 120),(R (R Z7780 u44 44) u108 108)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z3102 u108 108),(R Z5988 u30 30),(R (R Z1628 u24 24) u30 30)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R (R Z2140 u10 10) u44 44) u46 46),Z3388,(R (R Z7138 u44 44) u108 108)⟩,⟨(R u27 Z941 27),(R Z2485 u80 80),Z3883,(R (R (R Z7516 u18 18) u30 30) u46 46)⟩,⟨(R u91 Z1390 91),Z2865,(R Z4716 u120 120),(R (R (R Z7827 u44 44) u54 54) u108 108)⟩,⟨(R (R Z1763 u102 102) u114 114),Z3194,(R (R Z6357 u18 18) u30 30),(R (R Z1763 u102 102) u114 114)⟩⟩,⟨⟨(R u27 Z518 27),(R Z2217 u108 108),Z3619,(R (R (R Z7204 u10 10) u18 18) u30 30)⟩,⟨Z1029,Z2642,Z4312,(R (R (R Z7554 u18 18) u46 46) u54 54)⟩,⟨(R u91 Z1430 91),(R u121 Z2944 121),(R Z5568 u120 120),(R u91 Z1430 91)⟩,⟨(R Z1865 u108 108),Z3245,(R (R Z6648 u44 44) u108 108),(R Z1865 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1870 u108 108),Z3263,(R (R (R Z6757 u10 10) u44 44) u108 108)⟩,⟨(R u91 Z550 91),(R (R Z2299 u13 13) u46 46),Z3642,(R (R (R (R Z7241 u10 10) u30 30) u44 44) u108 108)⟩,⟨(R u22 (R u21 Z1046 21) 22),Z2648,Z4428,(R (R Z7564 u18 18) u54 54)⟩,⟨(R Z1495 u85 85),(R u57 Z2949 57),Z5737,(R Z1495 u85 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 Z1972 37),Z3280,Z6844⟩,⟨Z761,(R (R Z2380 u78 78) u102 102),Z3750,(R (R Z7278 u10 10) u46 46)⟩,⟨Z1254,Z2700,Z4552,Z7744⟩,⟨(R u91 Z1580 91),(R u57 (R u27 Z3015 27) 57),(R (R Z5853 u114 114) u120 120),(R u91 Z1580 91)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u72 Z2055 72),Z3317,(R (R Z7057 u13 13) u30 30)⟩,⟨(R u16 (R u14 Z793 14) 16),Z2429,Z3858,(R (R Z7356 u13 13) u46 46)⟩,⟨Z1355,Z2824,(R Z4660 u120 120),(R Z7803 u46 46)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),(R (R Z6209 u10 10) u46 46),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z2161,Z3519,(R (R (R Z7155 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z980 91),(R u121 Z2532 121),Z4112,(R (R Z7536 u18 18) u54 54)⟩,⟨(R u27 Z1399 27),(R u57 Z2929 57),(R Z5038 u120 120),(R Z7836 u46 46)⟩,⟨Z1812,Z3201,(R (R (R Z6505 u30 30) u44 44) u108 108),Z1812⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1896 101),Z3268,(R Z6775 u13 13)⟩,⟨Z593,(R u101 Z2311 101),Z3663,(R (R Z7251 u10 10) u46 46)⟩,⟨(R Z1173 u24 24),Z2654,Z4464,(R Z7693 u30 30)⟩,⟨Z1533,(R u57 Z2953 57),(R (R (R Z5775 u36 36) u114 114) u120 120),Z1533⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1986 101),Z3284,(R (R (R Z6866 u44 44) u54 54) u108 108)⟩,⟨Z766,Z2389,Z3776,(R (R Z7284 u10 10) u54 54)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u101 Z2732 101),(R (R Z4568 u36 36) u114 114),(R (R Z7750 u44 44) u108 108)⟩,⟨(R u91 Z1590 91),(R u121 (R u91 Z3041 91) 121),(R Z5870 u120 120),(R u91 Z1590 91)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u57 Z2076 57),Z3351,(R (R Z7089 u18 18) u46 46)⟩,⟨(R Z878 u85 85),Z2443,Z3864,(R (R Z7384 u13 13) u46 46)⟩,⟨(R u91 Z1378 91),Z2831,(R (R Z4680 u114 114) u120 120),(R (R (R Z7818 u44 44) u46 46) u108 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z3149 121),(R Z6261 u13 13),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z501,(R Z2165 u108 108),Z3564,(R Z7161 u46 46)⟩,⟨(R u88 Z1016 88),Z2600,(R Z4240 u120 120),(R (R (R (R Z7546 u18 18) u44 44) u46 46) u108 108)⟩,⟨(R u27 Z1404 27),(R u121 Z2933 121),(R Z5379 u36 36),(R Z7846 u54 54)⟩,⟨Z1845,Z3206,(R (R Z6576 u44 44) u108 108),Z1845⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1903 101),Z3272,(R (R Z6800 u18 18) u46 46)⟩,⟨(R Z665 u78 78),(R u101 Z2322 101),Z3694,(R (R Z7262 u10 10) u54 54)⟩,⟨(R u88 Z1183 88),Z2662,Z4504,(R (R (R Z7714 u30 30) u44 44) u108 108)⟩,⟨(R (R Z1552 u78 78) u86 86),(R u121 Z2975 121),(R (R Z5785 u36 36) u120 120),(R (R Z1552 u78 78) u86 86)⟩⟩,⟨⟨(R u1 Z101 1),(R u101 Z1997 101),Z3297,(R Z6872 u46 46)⟩,⟨(R Z773 u80 80),Z2406,Z3786,(R (R (R Z7314 u13 13) u18 18) u46 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z4580 u36 36),(R Z7757 u46 46)⟩,⟨(R u91 Z1598 91),(R Z3099 u108 108),Z5946,(R u91 Z1598 91)⟩⟩,⟨⟨Z352,(R u121 Z2106 121),Z3382,(R (R Z7122 u30 30) u46 46)⟩,⟨(R Z933 u114 114),Z2463,Z3875,(R (R Z7512 u18 18) u30 30)⟩,⟨(R u91 Z1385 91),(R Z2856 u120 120),Z4704,(R (R (R Z7822 u44 44) u46 46) u108 108)⟩,⟨(R (R Z1759 u102 102) u114 114),Z3186,(R Z6273 u13 13),(R (R Z1759 u102 102) u114 114)⟩⟩,⟨⟨Z509,Z2170,Z3591,(R (R Z7178 u10 10) u13 13)⟩,⟨(R u88 Z1026 88),Z2630,(R Z4276 u36 36),(R (R (R Z7550 u18 18) u44 44) u108 108)⟩,⟨(R u91 Z1426 91),(R u121 Z2939 121),(R Z5408 u120 120),(R u91 Z1426 91)⟩,⟨Z1854,Z3219,(R (R (R Z6644 u44 44) u54 54) u108 108),Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1961 37),Z3276,(R (R Z6836 u30 30) u54 54)⟩,⟨Z670,Z2367,Z3713,(R (R (R (R Z7272 u10 10) u44 44) u46 46) u108 108)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z2693,Z4536,(R (R Z7719 u30 30) u46 46)⟩,⟨(R u27 Z1564 27),(R u121 Z2982 121),(R Z5848 u120 120),(R u27 Z1564 27)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z2011,Z3306,(R Z7043 u10 10)⟩,⟨(R u16 (R u14 Z780 14) 16),Z2417,Z3830,(R (R (R Z7347 u13 13) u30 30) u46 46)⟩,⟨Z1345,(R (R (R (R Z2805 u86 86) u102 102) u114 114) u120 120),Z4616,(R Z7788 u54 54)⟩,⟨(R u88 Z1641 88),(R Z3103 u108 108),(R Z6104 u10 10),(R u88 Z1641 88)⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z2148,Z3390,(R (R Z7145 u44 44) u108 108)⟩,⟨(R u27 Z945 27),(R (R Z2486 u80 80) u108 108),Z3884,(R Z7523 u18 18)⟩,⟨(R u91 Z1392 91),Z2867,(R Z4720 u120 120),(R (R (R Z7830 u44 44) u54 54) u108 108)⟩,⟨Z1765,Z3195,(R Z6370 u18 18),Z1765⟩⟩,⟨⟨(R u27 Z522 27),(R Z2219 u108 108),Z3632,(R (R Z7206 u10 10) u18 18)⟩,⟨(R u88 Z1033 88),Z2644,(R Z4384 u36 36),(R (R Z7555 u18 18) u46 46)⟩,⟨Z1447,(R u121 Z2945 121),(R Z5689 u120 120),Z1447⟩,⟨(R Z1866 u108 108),Z3258,(R Z6668 u46 46),(R Z1866 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1885 37),Z3264,(R (R Z6758 u10 10) u46 46)⟩,⟨(R u91 Z554 91),(R u101 Z2304 101),Z3645,(R (R (R Z7242 u10 10) u30 30) u46 46)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z2649,(R Z4432 u36 36),(R (R Z7565 u18 18) u54 54)⟩,⟨(R Z1499 u85 85),(R u57 Z2950 57),(R Z5747 u120 120),(R Z1499 u85 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 Z1973 37),Z3281,(R (R Z6856 u44 44) u108 108)⟩,⟨Z763,(R (R Z2381 u78 78) u102 102),Z3756,(R (R (R Z7280 u10 10) u46 46) u54 54)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u37 Z2714 37),(R Z4556 u36 36),(R Z7745 u54 54)⟩,⟨(R u91 Z1584 91),(R u121 (R u91 Z3029 91) 121),(R Z5854 u114 114),(R u91 Z1584 91)⟩⟩,⟨⟨Z300,(R (R Z2058 u102 102) u120 120),Z3326,(R Z7058 u13 13)⟩,⟨Z830,Z2430,Z3859,(R (R (R (R Z7377 u13 13) u44 44) u46 46) u108 108)⟩,⟨Z1356,Z2827,Z4664,(R Z7804 u46 46)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z3142 121),(R Z6220 u10 10),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z2162,Z3524,(R (R Z7156 u44 44) u108 108)⟩,⟨Z985,(R Z2537 u114 114),(R Z4216 u36 36),(R (R (R Z7539 u18 18) u44 44) u108 108)⟩,⟨(R u27 Z1401 27),(R u121 Z2930 121),(R Z5294 u120 120),(R (R Z7837 u46 46) u54 54)⟩,⟨Z1813,Z3202,(R (R Z6509 u30 30) u46 46),Z1813⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1898 101),Z3269,(R (R Z6776 u13 13) u54 54)⟩,⟨Z605,(R u101 Z2316 101),Z3689,(R Z7252 u10 10)⟩,⟨(R u88 Z1180 88),Z2656,Z4468,(R (R (R Z7705 u30 30) u44 44) u108 108)⟩,⟨Z1539,(R u57 Z2954 57),(R (R Z5776 u36 36) u114 114),Z1539⟩⟩,⟨⟨Z88,(R u101 Z1987 101),Z3291,(R Z6869 u46 46)⟩,⟨Z768,Z2392,Z3778,(R (R Z7290 u10 10) u54 54)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u101 Z2734 101),(R Z4572 u36 36),(R (R (R Z7751 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1591 91),Z3052,Z5874,(R u91 Z1591 91)⟩⟩,⟨⟨(R u72 Z331 72),(R u121 Z2093 121),Z3352,(R Z7091 u18 18)⟩,⟨(R Z930 u86 86),(R u16 Z2444 16),Z3866,(R (R (R Z7385 u13 13) u46 46) u54 54)⟩,⟨(R u91 Z1379 91),(R Z2853 u120 120),(R Z4688 u114 114),(R (R (R Z7819 u44 44) u46 46) u108 108)⟩,⟨Z1712,Z3155,(R (R (R Z6266 u13 13) u44 44) u108 108),Z1712⟩⟩,⟨⟨(R Z506 u78 78),(R Z2166 u108 108),Z3568,(R Z7162 u46 46)⟩,⟨Z1018,Z2616,Z4244,(R (R (R Z7547 u18 18) u44 44) u108 108)⟩,⟨(R u91 Z1421 91),(R u121 Z2934 121),(R Z5403 u114 114),(R u91 Z1421 91)⟩,⟨Z1847,Z3208,(R (R (R Z6630 u44 44) u46 46) u108 108),Z1847⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u101 Z1904 101) u102 102),Z3273,(R (R Z6803 u18 18) u54 54)⟩,⟨(R Z666 u78 78),Z2325,Z3696,(R (R (R Z7265 u10 10) u44 44) u108 108)⟩,⟨(R u88 Z1184 88),Z2665,(R Z4516 u36 36),(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108)⟩,⟨Z1553,(R u121 Z2976 121),(R Z5819 u120 120),Z1553⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1998 101),Z3300,(R Z6873 u46 46)⟩,⟨(R Z774 u80 80),Z2407,Z3824,(R (R (R Z7317 u13 13) u18 18) u54 54)⟩,⟨Z1307,(R (R (R (R Z2802 u86 86) u102 102) u114 114) u120 120),(R Z4584 u36 36),(R (R (R Z7776 u44 44) u46 46) u108 108)⟩,⟨Z1606,Z3100,Z5950,Z1606⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z2112,Z3384,(R Z7124 u30 30)⟩,⟨(R (R Z934 u86 86) u114 114),Z2464,Z3880,(R (R Z7513 u18 18) u30 30)⟩,⟨(R u91 Z1387 91),(R Z2857 u120 120),Z4708,(R (R (R Z7824 u44 44) u54 54) u108 108)⟩,⟨(R Z1760 u102 102),Z3192,(R Z6285 u13 13),(R Z1760 u102 102)⟩⟩,⟨⟨(R Z510 u78 78),(R Z2193 u44 44),Z3613,(R (R (R Z7182 u10 10) u13 13) u46 46)⟩,⟨(R u88 Z1027 88),Z2632,(R Z4300 u120 120),(R (R Z7552 u18 18) u46 46)⟩,⟨(R u91 Z1427 91),(R u121 Z2940 121),Z5409,(R u91 Z1427 91)⟩,⟨Z1856,Z3233,(R (R Z6645 u44 44) u108 108),Z1856⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 Z1962 37),Z3277,(R Z6837 u30 30)⟩,⟨Z724,(R Z2376 u102 102),Z3716,(R (R (R Z7274 u10 10) u44 44) u108 108)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z2695 u114 114) u120 120),(R Z4540 u120 120),(R (R (R Z7720 u30 30) u46 46) u54 54)⟩,⟨(R u27 Z1570 27),(R u57 (R u27 Z3003 27) 57),(R Z5849 u120 120),(R u27 Z1570 27)⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R Z2033 u8 8) u36 36) u38 38),Z3309,(R (R (R Z7046 u10 10) u44 44) u108 108)⟩,⟨(R u16 (R u14 Z781 14) 16),Z2418,Z3833,(R (R Z7349 u13 13) u30 30)⟩,⟨Z1347,Z2806,Z4624,(R (R (R Z7797 u44 44) u46 46) u108 108)⟩,⟨(R u88 Z1647 88),(R u57 Z3106 57),(R (R Z6141 u44 44) u108 108),(R u88 Z1647 88)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),Z2150,Z3403,(R (R (R Z7152 u44 44) u46 46) u108 108)⟩,⟨(R u27 Z954 27),(R u57 Z2490 57),Z3885,(R (R (R Z7524 u18 18) u44 44) u108 108)⟩,⟨(R u91 Z1393 91),Z2876,Z4724,(R (R (R Z7831 u44 44) u54 54) u108 108)⟩,⟨(R Z1786 u36 36),Z3198,(R Z6372 u18 18),(R Z1786 u36 36)⟩⟩,⟨⟨(R u27 Z531 27),(R Z2220 u108 108),Z3633,(R (R (R (R Z7208 u10 10) u18 18) u44 44) u108 108)⟩,⟨(R u88 Z1034 88),Z2645,(R Z4408 u120 120),(R (R Z7556 u18 18) u46 46)⟩,⟨(R (R Z1470 u13 13) u30 30),Z2946,(R Z5734 u120 120),(R (R Z1470 u13 13) u30 30)⟩,⟨Z1867,Z3259,(R Z6737 u30 30),Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3265,(R (R Z6761 u10 10) u54 54)⟩,⟨(R u91 Z557 91),(R u101 Z2307 101),Z3651,(R (R Z7246 u10 10) u30 30)⟩,⟨Z1148,Z2651,Z4444,(R (R (R Z7690 u30 30) u44 44) u108 108)⟩,⟨Z1527,(R u57 Z2951 57),(R Z5749 u120 120),Z1527⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1974 37),Z3282,(R Z6857 u46 46)⟩,⟨Z764,Z2382,Z3763,(R (R Z7281 u10 10) u46 46)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u37 (R u21 Z2716 21) 37),(R Z4560 u36 36),(R (R (R Z7748 u44 44) u46 46) u108 108)⟩,⟨(R u91 Z1585 91),(R u121 (R u91 Z3038 91) 121),(R (R Z5857 u114 114) u120 120),(R u91 Z1585 91)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u57 Z2067 57),Z3339,(R Z7064 u13 13)⟩,⟨(R u65 Z859 65),Z2432,Z3861,(R (R (R (R Z7380 u13 13) u44 44) u54 54) u108 108)⟩,⟨Z1357,Z2829,Z4668,(R (R Z7805 u46 46) u54 54)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z3143 121),(R (R Z6224 u10 10) u54 54),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z2163,Z3539,(R (R Z7157 u44 44) u108 108)⟩,⟨Z989,(R (R Z2563 u18 18) u54 54),Z4224,(R (R Z7540 u18 18) u46 46)⟩,⟨(R u27 Z1402 27),(R u121 Z2931 121),(R (R Z5376 u36 36) u114 114),(R Z7838 u46 46)⟩,⟨Z1814,Z3203,(R Z6528 u30 30),Z1814⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1899 101),Z3270,(R (R Z6795 u18 18) u30 30)⟩,⟨(R (R Z614 u80 80) u108 108),(R u101 Z2317 101),Z3690,(R Z7253 u10 10)⟩,⟨(R u88 Z1181 88),Z2658,(R Z4476 u36 36),(R (R (R (R Z7712 u30 30) u44 44) u46 46) u108 108)⟩,⟨(R (R Z1550 u78 78) u86 86),(R u57 Z2956 57),(R (R Z5779 u36 36) u120 120),(R (R Z1550 u78 78) u86 86)⟩⟩,⟨⟨(R u1 Z89 1),(R u101 Z1995 101),Z3293,(R Z6870 u46 46)⟩,⟨Z770,Z2401,Z3780,(R (R (R Z7309 u13 13) u18 18) u30 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u101 Z2738 101),(R (R Z4574 u36 36) u120 120),(R (R Z7752 u44 44) u108 108)⟩,⟨(R u91 Z1592 91),Z3074,Z5918,(R u91 Z1592 91)⟩⟩,⟨⟨(R u72 Z334 72),(R u121 Z2096 121),Z3353,(R (R Z7092 u18 18) u54 54)⟩,⟨(R (R Z931 u86 86) u114 114),(R u16 Z2445 16),Z3868,(R (R Z7389 u13 13) u54 54)⟩,⟨(R u91 Z1380 91),(R Z2854 u120 120),(R Z4692 u114 114),(R (R (R (R Z7820 u44 44) u46 46) u54 54) u108 108)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z3158,(R (R (R Z6268 u13 13) u44 44) u108 108),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩⟩,⟨⟨(R Z507 u78 78),(R Z2167 u108 108),Z3574,(R Z7167 u54 54)⟩,⟨Z1019,Z2621,Z4252,(R (R (R Z7548 u18 18) u44 44) u108 108)⟩,⟨(R u91 Z1423 91),(R u121 Z2935 121),(R (R Z5404 u114 114) u120 120),(R u91 Z1423 91)⟩,⟨Z1848,Z3210,(R (R (R Z6632 u44 44) u46 46) u108 108),Z1848⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u37 Z1959 37),Z3274,(R (R (R Z6832 u30 30) u44 44) u108 108)⟩,⟨(R Z668 u78 78),Z2356,Z3707,(R (R Z7266 u10 10) u46 46)⟩,⟨Z1194,Z2681,Z4528,(R (R (R Z7716 u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1558 27),(R u121 Z2978 121),(R Z5843 u120 120),(R u27 Z1558 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1999 101),Z3302,(R Z6878 u54 54)⟩,⟨(R Z775 u80 80),Z2414,Z3828,(R (R Z7343 u13 13) u30 30)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4588 u36 36),(R (R (R Z7779 u44 44) u54 54) u108 108)⟩,⟨(R u16 Z1625 16),(R Z3101 u108 108),(R Z5986 u30 30),(R u16 Z1625 16)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z2117,Z3385,(R (R Z7130 u44 44) u108 108)⟩,⟨(R (R Z935 u86 86) u114 114),Z2475,Z3881,(R (R (R (R Z7515 u18 18) u30 30) u44 44) u108 108)⟩,⟨(R u91 Z1388 91),Z2864,(R Z4712 u120 120),(R (R Z7825 u44 44) u108 108)⟩,⟨(R (R Z1761 u102 102) u114 114),Z3193,(R Z6289 u13 13),(R (R Z1761 u102 102) u114 114)⟩⟩,⟨⟨(R Z511 u78 78),Z2207,Z3614,(R (R (R Z7185 u10 10) u13 13) u54 54)⟩,⟨(R u88 Z1028 88),Z2641,Z4308,(R (R Z7553 u18 18) u46 46)⟩,⟨(R u91 Z1429 91),(R u121 Z2942 121),(R Z5412 u120 120),(R u91 Z1429 91)⟩,⟨Z1860,Z3234,(R (R Z6646 u44 44) u108 108),Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u37 Z1970 37),Z3278,(R (R Z6841 u44 44) u108 108)⟩,⟨(R u16 Z731 16),(R (R Z2377 u78 78) u102 102),Z3722,(R (R (R (R Z7275 u10 10) u44 44) u54 54) u108 108)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z2696 u114 114) u120 120),Z4544,(R (R Z7721 u30 30) u46 46)⟩,⟨(R u27 Z1571 27),(R u57 (R u27 Z3012 27) 57),Z5850,(R u27 Z1571 27)⟩⟩,⟨⟨Z191,(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z3312 u120 120),(R (R Z7047 u10 10) u46 46)⟩,⟨(R u16 (R u14 Z789 14) 16),Z2421,Z3840,(R (R (R Z7350 u13 13) u30 30) u54 54)⟩,⟨Z1350,Z2811,(R Z4636 u120 120),(R (R (R Z7800 u44 44) u54 54) u108 108)⟩,⟨(R Z1655 u80 80),(R u57 Z3112 57),(R (R (R Z6205 u10 10) u44 44) u108 108),(R Z1655 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z2152,Z3509,(R (R Z7153 u44 44) u108 108)⟩,⟨(R u91 Z971 91),(R u121 Z2525 121),(R Z4084 u36 36),(R (R Z7525 u18 18) u46 46)⟩,⟨(R u27 Z1396 27),(R (R Z2881 u24 24) u54 54),Z4728,(R (R Z7832 u44 44) u108 108)⟩,⟨(R Z1787 u36 36),Z3199,(R (R Z6377 u18 18) u46 46),(R Z1787 u36 36)⟩⟩,⟨⟨(R u91 Z544 91),Z2222,Z3635,(R (R (R Z7209 u10 10) u18 18) u46 46)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z2646,Z4412,(R (R Z7558 u18 18) u54 54)⟩,⟨Z1476,(R u57 Z2947 57),Z5735,Z1476⟩,⟨(R Z1868 u108 108),Z3260,(R Z6742 u46 46),(R Z1868 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12142 ok12142)
